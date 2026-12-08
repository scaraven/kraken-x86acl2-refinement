import Lockstep3.Core
import HwVec.Emit
import KrakenRefinement.Programs3a20.Start

/-!
# leanVM 3a2085219b's programs on `verifyHost`: lockstep3 and hardware vectors

The host is `Programs3a20.verifyHost`: xmss_verify and its five callees at the layout of the ELF
leanVM's own recipe links, default hints. Two kinds of start state (`X3_START`):
* `witness`: one of `Programs3a20.starts`, the states of the composed witnesses (`startMem`: 32 KiB
  of stack, the GOT slots, an 8 KiB zero argument buffer, `.rodata`; return address `0x2014b0`);
* `small` (default): the same registers, GOT slots, `.rodata` and return address, but only
  `0x1800` stack bytes below rsp (leanVM's `verify_correct` asks for 5456) and a `0x700`-byte zero
  argument buffer holding pk, msg and sig back to back (`buf`, `buf + 0x20`, `buf + 0x40`); for
  the other functions a pointer to `buf2` becomes `buf + 0x400`.
  lockstep3's per-step cost grows with the tracked memory `L` (about 1.2 s per step with
  `witness`'s 41,192 bytes), so long runs use this one.
`L` is the domain of the start state's data memory. Run from the repository root after
`lake build Lockstep3 HwVec`:

  X3_FN=xmss_verify X3_MAXSTEPS=n [X3_START=small|witness] [HW_VEC_OUT=v.jsonl [HW_STRIDE=k]] \
    [X3_OUT=rows.jsonl] timeout 7200 lake env lean test/hw/RunXmss3a20.lean

Without `HW_VEC_OUT` it runs lockstep3's three-way check under the trivial, all-ones and random
choice sources (or the comma-separated `X3_CHOICES`) and writes one row per source; with it, it
runs the trivial source only and writes a hardware vector at every `HW_STRIDE`-th step
(`test/hw/HwVec/Emit.lean`). A run ends at the
return address, after `X3_MAXSTEPS` Kraken steps, or at one of lockstep3's stop conditions.
-/

open Lean KrakenRefinement KrakenRefinement.Check KrakenRefinement.Programs3a20 Lockstep3

namespace X3

def fnStart : List (String × MachineState) :=
  [("memcpy", startMemcpy), ("memset", startMemset), ("xmss_verify", startXmssVerify),
   ("keccak_f", startKeccakF), ("update", startUpdate), ("finalize", startFinalize)]

def range (a n : Nat) : List (BitVec 64) := (List.range n).map fun i => BitVec.ofNat 64 (a + i)

/-- The addresses of `startMem`: stack, GOT slots, argument buffer, `.rodata`. -/
def witnessL : List (BitVec 64) :=
  range 0x7FFF_0000_0000 0x8000 ++ range 0x207808 16 ++ range 0x1000_0000 0x2000 ++
    range 0x200190 216

def putBytes (m : DataMem) (a : Nat) (bs : List UInt8) : DataMem :=
  (bs.zip (List.range bs.length)).foldl (fun m (b, i) => m.insert (BitVec.ofNat 64 (a + i)) b) m

def smallStackLo : Nat := 0x7FFF_0000_7000 - 0x1800

/-- `small`: stack `[rsp - 0x1800, rsp + 8)`, zero but for the return address at rsp. -/
def smallMem : DataMem :=
  let m := putBytes ∅ smallStackLo (List.replicate 0x1800 0 ++ retBytes)
  let m := putBytes m 0x207808 gotBytes
  let m := putBytes m 0x1000_0000 (List.replicate 0x700 0)
  putBytes m 0x200190 Programs.rodataBytes

def smallL : List (BitVec 64) :=
  range smallStackLo 0x1808 ++ range 0x207808 16 ++ range 0x1000_0000 0x700 ++ range 0x200190 216

/-- A pointer to `buf2` (`0x1000_1000`, outside the small buffer) moved to `buf + 0x400`. -/
def moveBuf2 (v : UInt64) : UInt64 := if v = 0x1000_1000 then 0x1000_0400 else v

/-- `small` start states: `startState`'s registers, with pk/msg/sig back to back for xmss_verify
and `buf2` moved to `buf + 0x400` for the others. -/
def smallStart (s : MachineState) (xmss : Bool) : MachineState :=
  let r := s.data.regs
  let regs := if xmss then { r with rsi := 0x1000_0020, rdx := 0x1000_0040 }
    else { r with rdi := moveBuf2 r.rdi, rsi := moveBuf2 r.rsi, rdx := moveBuf2 r.rdx }
  ⟨{ s.data with regs, dmem := smallMem }, s.pc⟩

def go [Host] (fn : String) (s0 : MachineState) (L : List (BitVec 64)) (start : String)
    (maxSteps : Nat) : IO Unit := do
  let hintF : Nat → Enc.Hint := fun _ => {}
  let cl := Check.codeList Enc.enc hintF
  let enc := Check.encodableB Enc.enc hintF
  let stopPcs := [0x2014b0]
  let rows ← IO.FS.Handle.mk ((← IO.getEnv "X3_OUT").getD s!"x3.{fn}.jsonl") .write
  let hv ← IO.getEnv "HW_VEC_OUT"
  let oc : Opts × List String ← match hv with
    | none => pure (({ maxSteps, stopPcs } : Opts), ["trivial", "ones", "random"])
    | some vf => do
      let stride := ((← IO.getEnv "HW_STRIDE").getD "1").toNat!
      let h ← IO.FS.Handle.mk vf .write
      let tags ← IO.mkRef (Json.mkObj [("suite", toJson "xmss3a20"), ("spec", toJson fn),
        ("start", toJson start)])
      let cx : HwVec.Ctx :=
        { out := h, info := tags, step := ← IO.mkRef 0, stride, count := ← IO.mkRef 0 }
      pure (({ maxSteps, stopPcs, blockEval := false, onStep := some (HwVec.hook cx) } : Opts),
        ["trivial"])
  let (opts, choices) := oc
  let choices := match ← IO.getEnv "X3_CHOICES" with
    | some c => c.splitOn ","
    | none => choices
  for ch in choices do
    let t0 ← IO.monoMsNow
    let j ← runChoice ch 0x3a20 fun c => lockstep fn hintF cl L s0 c opts
    let t1 ← IO.monoMsNow
    rows.putStrLn (Json.mkObj [("spec", fn), ("layout", "verifyHost"), ("start", start),
      ("choice", ch),
      ("encodable", enc), ("code_bytes", cl.length), ("ms", t1 - t0), ("result", j)]).compress
    IO.eprintln s!"{fn} {ch}: {j.getObjValD "stop"} ({t1 - t0} ms)"

def main : IO Unit := do
  let fn := (← IO.getEnv "X3_FN").getD "xmss_verify"
  let some s0 := fnStart.lookup fn | throw (IO.userError s!"unknown X3_FN {fn}")
  let maxSteps := ((← IO.getEnv "X3_MAXSTEPS").getD "2000").toNat!
  match (← IO.getEnv "X3_START").getD "small" with
  | "witness" => @go verifyHost fn s0 witnessL "witness" maxSteps
  | "small" => @go verifyHost fn (smallStart s0 (fn == "xmss_verify")) smallL "small" maxSteps
  | o => throw (IO.userError s!"unknown X3_START {o}")

end X3

#eval X3.main
