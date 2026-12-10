import Lockstep3.Core
import KrakenRefinement.Manual.Step
import KrakenRefinement.Model.Regs
import KrakenRefinement.Encoder.Vex

/-!
Stage U2, comparison (c): hardware cases for the operations with hand-written semantics.

For every form (operation and width) this program draws `HW_PER` cases (default 1000): random
registers, an immediate (the first 256 cases of an immediate form take every immediate 0..255
in turn), and a hint (`swap` every third case, which selects the `7f` opcode of
`vmovdqu32`/`vmovdqa32` and the other `vmovq xmm, xmm` opcode; `vex3` every fifth). The bytes are
`Enc.encodeAtX`'s. The start state is a function of the case seed (`startState`, the same
generator as `u2_hw.c`): zmm0-31 and the 16 general registers, with structured values (zero, all
ones, every byte ≥ 0x80, every byte ≤ 0x0f) one time in two.

For each case it runs
* Kraken: one `Instr.interp` step at `pc0`;
* the model with manual semantics: one `xstepM` step on `buildσ` of the same state (and records
  whether the model alone, `xstep`, fails, as every intercepted instruction must);
and prints one line

  name \t seed \t bytes \t dst-kind \t dst-index \t Kraken dst value \t Kraken state hash \t
  manual \t model

`Kraken state hash` is FNV-1a 64 over zmm0..31 (64 bytes each, byte 0 first) then the general
registers in encoding order (8 bytes each), as `u2_hw.c` computes it for the CPU; `manual` is `ok`
when `xstepM` reached exactly Kraken's registers (all 32 zmm, all 16 general registers), kept
rflags and set rip to the next instruction, and otherwise says what differs; `model` is
`model-fails` when `xstep` gives `none`. `check_u2.py` compares with the CPU. Run from the
repository root:

  HW_PER=1000 timeout 3600 lake env lean test/hw/u2/EmitU2.lean > WORK/cases.tsv
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open KrakenRefinement KrakenRefinement.Manual Lockstep3
open Sail Sail.ConcurrencyInterfaceV1 Out

def pc0 : Nat := 0x401000

/-! ## The start state (the same generator as `u2_hw.c`) -/

/-- splitmix64. -/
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

/-- zmm k: `sel := next % 8`, then eight words (word 0 = bits 63:0); sel 0: zero, 1: all ones,
2: every byte ORed with 0x80, 3: every byte ANDed with 0x0f, else the words. GPR k:
`sel := next % 4`, `x := next`; sel 0: low 32 bits of x, 1: x OR 0x80000000, else x. -/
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

/-! ## Hash and output -/

def fnv (h : UInt64) (bytes : List UInt8) : UInt64 :=
  bytes.foldl (fun h b => (h ^^^ b.toUInt64) * 0x100000001b3) h

def le (v : Nat) (n : Nat) : List UInt8 := (List.range n).map fun j => (v / 2 ^ (8 * j)).toUInt8

def hashRegs (Z : Nat → BitVec 512) (G : Nat → BitVec 64) : UInt64 :=
  let h := (List.range 32).foldl (fun h k => fnv h (le (Z k).toNat 64)) 0xcbf29ce484222325
  (List.range 16).foldl (fun h k => fnv h (le (G k).toNat 8)) h

def hexN (v : Nat) (digits : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 v)
  String.ofList (List.replicate (digits - s.length) '0') ++ s

def hexBytes (bs : List UInt8) : String := String.join (bs.map fun b => hexN b.toNat 2)

/-! ## Running a case -/

partial def drive : Effects → Except String MachineState
  | .done s => .ok s
  | .require_read_access _ k => drive (k ())
  | .require_write_access _ k => drive (k ())
  | .require_exec_access _ k => drive (k ())
  | .unimplemented m => .error s!"Kraken: unimplemented {m}"
  | _ => .error "Kraken: undefined value, fault or non-memory access"

def kraken (i : Instr) (d : MachineData) (len : Nat) : Except String MachineData :=
  letI : Labels := ⟨fun _ => some 0, fun _ => some 0⟩
  let p : Std.Rco Int64 := ⟨Int64.ofNat pc0, Int64.ofNat (pc0 + len)⟩
  (·.data) <$> drive (i.interp d p (fun d' => Effects.done ⟨d', Int64.ofNat (pc0 + len)⟩)
    (fun pc d' => Effects.done ⟨d', pc⟩))

inductive HDst where
  | zmm (k : Nat)
  | gpr (k : Nat)

def runCase [SailChoice] (c : SailChoice.src.α) (name : String) (seed : UInt64) (i : Instr)
    (h : Enc.HintX) (dst : HDst) : IO Unit := do
  let some bs := Enc.encodeAtX ⟨fun _ => some 0, fun _ => some 0⟩ (Int64.ofNat pc0) h i
    | IO.println s!"{name}\tNOENC"
  let d := startState seed
  match kraken i d bs.length with
  | .error e => IO.println s!"{name}\tKRAKEN\t{e}"
  | .ok d' =>
    let KZ (k : Nat) := d'.zmms.get512 (mmOf k)
    let KG (k : Nat) := d'.regs.get64 (gprOf k)
    let s : MachineState := ⟨d, Int64.ofNat pc0⟩
    let cl := (List.range bs.length).map fun j => (BitVec.ofNat 64 (pc0 + j), bs.getD j 0)
    let σ := buildσ cl [] s c
    let model := if (xstep σ).isNone then "model-fails" else "MODEL-RUNS"
    let manual := match xstepM σ with
      | none => "NONE"
      | some τ => Id.run do
        let some (Z : Vector (BitVec 512) 32) := τ.regs.get? .zmms | return "NOZMM"
        let mut bad : List String := []
        for k in List.range 32 do
          if Z.toList.getD k 0 != KZ k then bad := bad ++ [s!"zmm{k}"]
        for k in List.range 16 do
          if xgpr τ (gprOf k) != some (KG k) then bad := bad ++ [s!"gpr{k}"]
        if xrip τ != some (pc0 + bs.length) then bad := bad ++ ["rip"]
        if xflags τ != xflags σ then bad := bad ++ ["rflags"]
        return if bad.isEmpty then "ok" else "DIFF:" ++ ",".intercalate bad
    let (kind, idx, val) := match dst with
      | .zmm k => ("z", k, hexN (KZ k).toNat 128)
      | .gpr k => ("g", k, hexN (KG k).toNat 16)
    IO.println s!"{name}\t{hexN seed.toNat 16}\t{hexBytes bs}\t{kind}\t{idx}\t{val}\t\
      {hexN (hashRegs KZ KG).toNat 16}\t{manual}\t{model}"

/-! ## The forms -/

def u2main : IO Unit := do
  let per := ((← IO.getEnv "HW_PER").bind String.toNat?).getD 1000
  runChoice "trivial" (mix 7) fun c => do
  let mut s : UInt64 := 0x0002_5eed
  for j in List.range per do
    let mut r : Array Nat := #[]
    for _ in List.range 8 do
      let (x, s') := next s
      s := s'
      r := r.push x.toNat
    let (seed, s') := next s
    s := s'
    let imm : Int64 := Int64.ofNat (if j < 256 then j else r[7]! % 256)
    let ci : ConstExpr := .int64 imm
    let h : Enc.HintX := ({ swap := j % 3 == 1 : Enc.Hint }, { vex3 := j % 5 == 2 : Enc.VexHint })
    let a16 := mmOf (r[0]! % 16)
    let b16 := mmOf (r[1]! % 16)
    let a := mmOf (r[2]! % 32)
    let b := mmOf (r[3]! % 32)
    let cc := mmOf (r[4]! % 32)
    let g := r[5]! % 16
    let x (m : RegMm) : AvxRegOrMem .W128 := .avx (.xmm m)
    let A := r[0]! % 16
    let nm (f : String) := s!"{f}-{j}"
    let leg (op : AvxOperation .W128) : Instr := .avx .W64 .W128 op
    runCase c (nm "pshufb") seed (leg (.pshufb (x a16) (x b16))) h (.zmm A)
    runCase c (nm "palignr") seed (leg (.palignr (x a16) (x b16) ci)) h (.zmm A)
    runCase c (nm "pblendw") seed (leg (.pblendw (x a16) (x b16) ci)) h (.zmm A)
    runCase c (nm "sha256rnds2") seed (leg (.sha256rnds2 (x a16) (x b16))) h (.zmm A)
    runCase c (nm "sha256msg1") seed (leg (.sha256msg1 (x a16) (x b16))) h (.zmm A)
    runCase c (nm "sha256msg2") seed (leg (.sha256msg2 (x a16) (x b16))) h (.zmm A)
    runCase c (nm "vmovd-in") seed (leg (.vmovIn .W32 (.xmm a16) (.reg (.low (gprOf g) .W32))))
      h (.zmm A)
    runCase c (nm "vmovq-in") seed (leg (.vmovIn .W64 (.xmm a16) (.reg (.low (gprOf g) .W64))))
      h (.zmm A)
    runCase c (nm "vmovd-out") seed
      (leg (.vmovOut .W32 (.reg (.low (gprOf g) .W32)) (.xmm a16))) h (.gpr g)
    runCase c (nm "vmovq-out") seed
      (leg (.vmovOut .W64 (.reg (.low (gprOf g) .W64)) (.xmm a16))) h (.gpr g)
    runCase c (nm "vmovq-xx") seed (leg (.vmovq (.xmm a16) (.xmm b16))) h (.zmm A)
    runCase c (nm "vpsrld-x") seed (leg (.vpsrld (x a16) (x b16) ci)) h (.zmm A)
    runCase c (nm "vpsrld-y") seed (.avx .W64 .W256 (.vpsrld (.avx (.ymm a16)) (.avx (.ymm b16)) ci))
      h (.zmm A)
    let A32 := r[2]! % 32
    runCase c (nm "vpsrld-z") seed (.avx .W64 .W512 (.vpsrld (.avx (.zmm a)) (.avx (.zmm b)) ci))
      h (.zmm A32)
    for (w, wn) in [(AvxWidth.W128, "x"), (.W256, "y"), (.W512, "z")] do
      let mk (m : RegMm) : AvxRegOrMem w := .avx (match w with
        | .W128 => .xmm m | .W256 => .ymm m | .W512 => .zmm m)
      runCase c (nm s!"vmovdqu32-{wn}") seed (.avx .W64 w (.vmovdqu32 (mk a) (mk b))) h (.zmm A32)
      runCase c (nm s!"vmovdqa32-{wn}") seed (.avx .W64 w (.vmovdqa32 (mk a) (mk b))) h (.zmm A32)
      runCase c (nm s!"vprord-{wn}") seed (.avx .W64 w (.vprord (mk a) (mk b) ci)) h (.zmm A32)
      runCase c (nm s!"vpternlogd-{wn}") seed (.avx .W64 w (.vpternlogd (mk a) (mk b) (mk cc) ci))
        h (.zmm A32)

#eval u2main
