import Lockstep3.Core
import KrakenRefinement.Manual.Step
import KrakenRefinement.Model.Regs

/-!
Round 4 stage S: the model and the manual semantics under four values of CR4/XCR0.

For every byte string of `forms` (VEX forms the model executes, the legacy SSE forms the model
executes, and 33 byte strings covering all 26 cells with manual semantics, both opcodes where a
cell has two) and `HW_PER` random start states (default 200; `startState` of
`test/hw/u2/EmitU2.lean`), it builds the start state with `buildσ` (the
pinned `userState`, so `ctrs` is `userInitVal .ctrs`) and runs one `xstep` (model) and one
`xstepM` (model, else manual semantics) step with `ctrs` replaced by

* `pin`:  CR4 = 0x40620 (OSXSAVE = 1), XCR0 = 0x2E7 (the pinned state, unchanged);
* `r3`:   CR4 = 0x620 (OSXSAVE = 0), XCR0 = 0 (the round-3 pin);
* `noz`:  CR4 = 0x40620, XCR0 = 0x7 (x87, SSE, AVX; no opmask/ZMM state);
* `noy`:  CR4 = 0x40620, XCR0 = 0x3 (x87, SSE; no AVX state).

Output, one line per case and variant:

  name \t case \t variant \t model-outcome \t xstepM-outcome

where an outcome is `none` or a digest (FNV-1a 64) of zmm0-31, the 16 general registers, rip and
rflags after the step. `check.py` compares the variants. Run from the repository root:

  HW_PER=200 timeout 3600 lake env lean test/hw/r4-S/PinCheck.lean > WORK/pin.tsv
-/

open KrakenRefinement KrakenRefinement.Manual Lockstep3
open Sail Sail.ConcurrencyInterfaceV1 Out

def pc0 : Nat := 0x401000

def next (s : UInt64) : UInt64 × UInt64 := let s := s + 0x9e3779b97f4a7c15; (mix s, s)

def mmOf (k : Nat) : RegMm :=
  #[RegMm.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13,
    .mm14, .mm15, .mm16, .mm17, .mm18, .mm19, .mm20, .mm21, .mm22, .mm23, .mm24, .mm25, .mm26,
    .mm27, .mm28, .mm29, .mm30, .mm31].getD k .mm0

def gprOf (k : Nat) : Reg64 := Model.regOfIdx (BitVec.ofNat 4 k)

def setGpr (r : Reg64s) (k : Nat) (v : UInt64) : Reg64s :=
  match gprOf k with
  | .rax => { r with rax := v } | .rcx => { r with rcx := v } | .rdx => { r with rdx := v }
  | .rbx => { r with rbx := v } | .rsp => { r with rsp := v } | .rbp => { r with rbp := v }
  | .rsi => { r with rsi := v } | .rdi => { r with rdi := v } | .r8 => { r with r8 := v }
  | .r9 => { r with r9 := v } | .r10 => { r with r10 := v } | .r11 => { r with r11 := v }
  | .r12 => { r with r12 := v } | .r13 => { r with r13 := v } | .r14 => { r with r14 := v }
  | .r15 => { r with r15 := v }

/-- The start state of `test/hw/u2/EmitU2.lean`. -/
def startState (seed : UInt64) : MachineData := Id.run do
  let mut s := seed
  let mut z : RegZmms := {}
  for k in List.range 32 do
    let (sel, s1) := next s
    s := s1
    let mut v : Nat := 0
    for j in List.range 8 do
      let (w, s2) := next s
      s := s2
      let w : UInt64 := match sel % 8 with
        | 0 => 0 | 1 => 0xffffffffffffffff | 2 => w ||| 0x8080808080808080
        | 3 => w &&& 0x0f0f0f0f0f0f0f0f | _ => w
      v := v + w.toNat * 2 ^ (64 * j)
    z := z.set512 (mmOf k) (BitVec.ofNat 512 v)
  let mut r : Reg64s := {}
  for k in List.range 16 do
    let (sel, s1) := next s
    let (x, s2) := next s1
    s := s2
    r := setGpr r k (match sel % 4 with
      | 0 => x &&& 0xffffffff | 1 => x ||| 0x80000000 | _ => x)
  return { regs := r, zmms := z }

def fnv (h : UInt64) (bytes : List UInt8) : UInt64 :=
  bytes.foldl (fun h b => (h ^^^ b.toUInt64) * 0x100000001b3) h

def le (v : Nat) (n : Nat) : List UInt8 := (List.range n).map fun j => (v / 2 ^ (8 * j)).toUInt8

def hexN (v : Nat) (digits : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 v)
  String.ofList (List.replicate (digits - s.length) '0') ++ s

/-- Digest of the tracked registers of a state. -/
def digest [SailChoice] (τ : XState) : String := Id.run do
  let Z : Vector (BitVec 512) 32 := (τ.regs.get? .zmms).getD (Vector.replicate 32 0)
  let mut h : UInt64 := 0xcbf29ce484222325
  for k in List.range 32 do h := fnv h (le (Z.toList.getD k 0).toNat 64)
  for k in List.range 16 do h := fnv h (le ((xgpr τ (gprOf k)).getD 0).toNat 8)
  h := fnv h (le ((xrip τ).getD 0) 8)
  h := fnv h (le ((xflags τ).getD 0).toNat 4)
  return hexN h.toNat 16

def outcome [SailChoice] : Option XState → String
  | none => "none"
  | some τ => digest τ

/-- The `ctrs` variants (CR0 is the pinned 0x80050033 in all of them). -/
def variants : List (String × BitVec 64 × BitVec 64) :=
  [("pin", 0x4_0620, 0x2E7), ("r3", 0x620, 0), ("noz", 0x4_0620, 0x7), ("noy", 0x4_0620, 0x3)]

def withCtrs [SailChoice] (σ : XState) (cr4 xcr0 : BitVec 64) : XState :=
  let c : Vector (BitVec 64) 17 := ((Vector.replicate 17 0).set 0 0x8005_0033).set 4 cr4
  { σ with regs := σ.regs.insert .ctrs (c.set 16 xcr0) }

/-- name, bytes, class (`model-vex`, `model-vex-gpr`, `model-legacy`, `manual-legacy`,
`manual-vex`, `manual-evex`). For the manual classes the name is `cell` or `cell/variant`: the
part before `/` names one of the 26 cells of `S_D` (EXTEND-3, U2 table: operation x width), and
the variants are the second opcode of a cell (`vmovq` xmm <- xmm: D6 and 7E; the EVEX moves: the
7F store-form encoding). `check.py` counts the cells. -/
def forms : List (String × List UInt8 × String) :=
  [ -- VEX vector forms the model executes (S_vex/S_C: moves, vpaddd, vzeroupper)
    ("vmovdqu-x", [0xc5, 0xfa, 0x6f, 0xc1], "model-vex"),
    ("vmovdqu-y", [0xc5, 0xfe, 0x6f, 0xc1], "model-vex"),
    ("vmovdqa-y", [0xc5, 0xfd, 0x6f, 0xd3], "model-vex"),
    ("vmovups-x", [0xc5, 0xf8, 0x10, 0xc1], "model-vex"),
    ("vmovdqu-st-y", [0xc5, 0xfe, 0x7f, 0xc8], "model-vex"),
    ("vpaddd-x", [0xc5, 0xf1, 0xfe, 0xc2], "model-vex"),
    ("vpaddd-y", [0xc5, 0xf5, 0xfe, 0xc2], "model-vex"),
    ("vzeroupper", [0xc5, 0xf8, 0x77], "model-vex"),
    -- VEX GPR forms the model executes (BMI1/BMI2, SDM exception Type 13: no OSXSAVE/XCR0 #UD)
    ("mulx", [0xc4, 0xe2, 0xf3, 0xf6, 0xc2], "model-vex-gpr"),
    ("shlx", [0xc4, 0xe2, 0xf1, 0xf7, 0xc2], "model-vex-gpr"),
    ("shrx", [0xc4, 0xe2, 0xf3, 0xf7, 0xc2], "model-vex-gpr"),
    ("rorx", [0xc4, 0xe3, 0xfb, 0xf0, 0xc1, 0x05], "model-vex-gpr"),
    ("andn", [0xc4, 0xe2, 0xf0, 0xf2, 0xc2], "model-vex-gpr"),
    -- legacy SSE forms the model executes
    ("movdqu", [0xf3, 0x0f, 0x6f, 0xc1], "model-legacy"),
    ("paddd", [0x66, 0x0f, 0xfe, 0xc1], "model-legacy"),
    ("pshufd", [0x66, 0x0f, 0x70, 0xc1, 0x1b], "model-legacy"),
    -- the 26 manual cells (bytes of test/u2/Guards.lean and test/genc/u2/check.out, where the
    -- encoder, GNU as and LLVM MC agree; some immediates changed)
    ("pshufb", [0x66, 0x41, 0x0f, 0x38, 0x00, 0xc7], "manual-legacy"),
    ("palignr", [0x66, 0x0f, 0x3a, 0x0f, 0xd2, 0xff], "manual-legacy"),
    ("pblendw", [0x66, 0x0f, 0x3a, 0x0e, 0xc1, 0x5a], "manual-legacy"),
    ("sha256rnds2", [0x41, 0x0f, 0x38, 0xcb, 0xe1], "manual-legacy"),
    ("sha256msg1", [0x0f, 0x38, 0xcc, 0xc1], "manual-legacy"),
    ("sha256msg2", [0x0f, 0x38, 0xcd, 0xc1], "manual-legacy"),
    ("vmovd-in", [0xc5, 0xf9, 0x6e, 0xc0], "manual-vex"),
    ("vmovq-in", [0xc4, 0x61, 0xf9, 0x6e, 0xdc], "manual-vex"),
    ("vmovd-out", [0xc4, 0xc1, 0x79, 0x7e, 0xce], "manual-vex"),
    ("vmovq-out", [0xc4, 0xe1, 0xf9, 0x7e, 0xc0], "manual-vex"),
    ("vmovq-xx/d6", [0xc5, 0x79, 0xd6, 0xf8], "manual-vex"),
    ("vmovq-xx/7e", [0xc5, 0xfa, 0x7e, 0xc1], "manual-vex"),
    ("vpsrld-x", [0xc5, 0xf1, 0x72, 0xd2, 0x03], "manual-vex"),
    ("vpsrld-y", [0xc5, 0xa5, 0x72, 0xd4, 0x1f], "manual-vex"),
    ("vmovdqu32-x", [0x62, 0xf1, 0x7e, 0x08, 0x6f, 0xc1], "manual-evex"),
    ("vmovdqu32-x/st", [0x62, 0x61, 0x7e, 0x08, 0x7f, 0xf8], "manual-evex"),
    ("vmovdqu32-y", [0x62, 0x91, 0x7e, 0x28, 0x6f, 0xc7], "manual-evex"),
    ("vmovdqu32-y/st", [0x62, 0x61, 0x7e, 0x28, 0x7f, 0xf8], "manual-evex"),
    ("vmovdqu32-z", [0x62, 0xf1, 0x7e, 0x48, 0x6f, 0xc1], "manual-evex"),
    ("vmovdqu32-z/st", [0x62, 0x61, 0x7e, 0x48, 0x7f, 0xf8], "manual-evex"),
    ("vmovdqa32-x", [0x62, 0x91, 0x7d, 0x08, 0x6f, 0xc7], "manual-evex"),
    ("vmovdqa32-x/st", [0x62, 0x61, 0x7d, 0x08, 0x7f, 0xf8], "manual-evex"),
    ("vmovdqa32-y", [0x62, 0x91, 0x7d, 0x28, 0x6f, 0xc7], "manual-evex"),
    ("vmovdqa32-y/st", [0x62, 0x61, 0x7d, 0x28, 0x7f, 0xf8], "manual-evex"),
    ("vmovdqa32-z", [0x62, 0x01, 0x7d, 0x48, 0x6f, 0xff], "manual-evex"),
    ("vmovdqa32-z/st", [0x62, 0x61, 0x7d, 0x48, 0x7f, 0xf8], "manual-evex"),
    ("vprord-x", [0x62, 0x91, 0x7d, 0x08, 0x72, 0xc7, 0x05], "manual-evex"),
    ("vprord-y", [0x62, 0x91, 0x7d, 0x28, 0x72, 0xc7, 0x0d], "manual-evex"),
    ("vprord-z", [0x62, 0xf1, 0x75, 0x48, 0x72, 0xc2, 0x07], "manual-evex"),
    ("vpsrld-z", [0x62, 0xf1, 0x75, 0x48, 0x72, 0xd2, 0x07], "manual-evex"),
    ("vpternlogd-x", [0x62, 0xd3, 0x25, 0x00, 0x25, 0xe7, 0x1f], "manual-evex"),
    ("vpternlogd-y", [0x62, 0xd3, 0x05, 0x20, 0x25, 0xc3, 0x96], "manual-evex"),
    ("vpternlogd-z", [0x62, 0xd3, 0x05, 0x40, 0x25, 0xc3, 0xe8], "manual-evex") ]

def main' : IO Unit := do
  let per := ((← IO.getEnv "HW_PER").bind String.toNat?).getD 200
  runChoice "trivial" (mix 7) fun c => do
  let mut s : UInt64 := 0x5_5eed
  for j in List.range per do
    let (seed, s') := next s
    s := s'
    let d := startState seed
    let st : MachineState := ⟨d, Int64.ofNat pc0⟩
    for (name, bs, cls) in forms do
      let cl := (List.range bs.length).map fun k => (BitVec.ofNat 64 (pc0 + k), bs.getD k 0)
      let σ := buildσ cl [] st c
      for (v, cr4, xcr0) in variants do
        let τ := withCtrs σ cr4 xcr0
        IO.println s!"{name}\t{cls}\t{j}\t{v}\t{outcome (xstep τ)}\t{outcome (xstepM τ)}"

#eval main'
