import Lockstep3.Core
import KrakenRefinement.Manual.Step
import KrakenRefinement.Model.Regs

/-!
Stage U2, comparison (b): the hand-written Lean semantics (`KrakenRefinement/Manual/`) against
the independent Python transcription of the SDM (`ref.py`, written by a separate agent that never
saw the Lean). For every intercepted operation this program draws `HW_N` random cases (default
10,000) plus edge cases, builds the instruction bytes of the case, starts the model state from
random general and vector registers (`buildσ`, as the hardware harness does), runs the manual
step `manualStep` (decode, faults, handler) and prints one line per case:

  name \t ref-function \t ref-arguments (hex, comma-separated) \t Lean result (hex) \t side

`side` is `ok` when the step also kept every other register (all other zmm and general
registers, rflags) and set `rip` to the address after the instruction. `cmp.py` evaluates the
reference on the arguments and compares. Run from the repository root:

  HW_N=1000 HW_SEED=k timeout 3600 lake env lean test/u2/ref/RefCmp.lean > WORKDIR/cases-k.tsv

(`#eval` keeps the whole output in memory, so long runs are split into seeds `HW_SEED`; the
recorded run is `run.sh`: seeds 1..10 of 1,000 cases, 10,000 per operation.)
-/

open KrakenRefinement KrakenRefinement.Manual Lockstep3
open Sail Sail.ConcurrencyInterfaceV1 Out

def pc0 : Nat := 0x401000

/-! ## Randomness -/

structure G where
  s : UInt64

def G.next (g : G) : UInt64 × G := let s := g.s + 0x9e3779b97f4a7c15; (mix s, ⟨s⟩)

def G.bits (g : G) (n : Nat) : Nat × G := Id.run do
  let mut g := g
  let mut acc := 0
  for _ in List.range ((n + 63) / 64) do
    let (x, g') := g.next
    g := g'
    acc := acc * 2 ^ 64 + x.toNat
  return (acc % 2 ^ n, g)

def G.below (g : G) (k : Nat) : Nat × G := let (x, g) := g.next; (x.toNat % k, g)

/-- A random 512-bit register: uniform, or with structure (zero, all ones, bytes with the top
bit set, repeated small bytes) one time in four, so that edge values occur. -/
def G.zmm (g : G) : BitVec 512 × G := Id.run do
  let (sel, g) := g.below 8
  let (x, g) := g.bits 512
  let v : Nat := match sel with
    | 0 => 0
    | 1 => 2 ^ 512 - 1
    | 2 => x ||| (List.range 64).foldl (fun a j => a + 0x80 * 2 ^ (8 * j)) 0
    | 3 => (List.range 64).foldl (fun a j => a + (x / 2 ^ (8 * j) % 16) * 2 ^ (8 * j)) 0
    | _ => x
  return (BitVec.ofNat 512 v, g)

/-! ## State -/

def mmOf (k : Nat) : RegMm :=
  #[RegMm.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13,
    .mm14, .mm15, .mm16, .mm17, .mm18, .mm19, .mm20, .mm21, .mm22, .mm23, .mm24, .mm25, .mm26,
    .mm27, .mm28, .mm29, .mm30, .mm31].getD k .mm0

/-- Model GPR number `k` (x86 encoding order). -/
def gprOf (k : Nat) : Reg64 := Model.regOfIdx (BitVec.ofNat 4 k)

def randState (g : G) : MachineState × G := Id.run do
  let mut g := g
  let mut z : RegZmms := {}
  for k in List.range 32 do
    let (v, g') := g.zmm
    g := g'
    z := z.set512 (mmOf k) v
  let mut r : Reg64s := {}
  for k in List.range 16 do
    let (sel, g') := g.below 4
    let (x, g'') := g'.bits 64
    g := g''
    let v : UInt64 := match sel with
      | 0 => (x % 2 ^ 32).toUInt64 | 1 => (x ||| 0x80000000).toUInt64 | _ => x.toUInt64
    r := match gprOf k with
      | .rax => { r with rax := v } | .rcx => { r with rcx := v } | .rdx => { r with rdx := v }
      | .rbx => { r with rbx := v } | .rsp => { r with rsp := v } | .rbp => { r with rbp := v }
      | .rsi => { r with rsi := v } | .rdi => { r with rdi := v } | .r8 => { r with r8 := v }
      | .r9 => { r with r9 := v } | .r10 => { r with r10 := v } | .r11 => { r with r11 := v }
      | .r12 => { r with r12 := v } | .r13 => { r with r13 := v } | .r14 => { r with r14 := v }
      | .r15 => { r with r15 := v }
  let s : MachineState := ⟨{ regs := r, zmms := z }, Int64.ofNat pc0⟩
  return (s, g)

/-! ## Encodings -/

def bit (b : Bool) : Nat := if b then 1 else 0
def modrm (reg rm : Nat) : Nat := 0xC0 + (reg % 8) * 8 + rm % 8

/-- Legacy: `[66] [REX] 0F esc opc modrm [ib]`; `rexX` forces a REX byte (with X = 1 when 2). -/
def legacy (p66 : Bool) (esc opc reg rm : Nat) (imm : Option Nat) (rexX : Nat) : List Nat :=
  let R := reg / 8 % 2
  let B := rm / 8 % 2
  let rex := if R + B > 0 || rexX > 0 then [0x40 + 4 * R + 2 * (rexX / 2) + B] else []
  (if p66 then [0x66] else []) ++ rex ++ [0x0F, esc, opc, modrm reg rm] ++ imm.toList

/-- VEX (map 0F): `C5` when allowed and `three` is false, else `C4`. -/
def vex (three : Bool) (W L : Bool) (pp opc reg rm vvvv : Nat) (imm : Option Nat) : List Nat :=
  let R := reg / 8 % 2
  let B := rm / 8 % 2
  let lpp := 4 * bit L + pp
  let vv := (15 - vvvv % 16) * 8
  if !three && B = 0 && !W then [0xC5, (1 - R) * 0x80 + vv + lpp, opc, modrm reg rm] ++ imm.toList
  else [0xC4, (1 - R) * 0x80 + 0x40 + (1 - B) * 0x20 + 1, 0x80 * bit W + vv + lpp, opc,
    modrm reg rm] ++ imm.toList

/-- EVEX, no masking: `62 P0 P1 P2 opc modrm [ib]`. -/
def evex (mm pp LL opc reg rm vvvv : Nat) (imm : Option Nat) : List Nat :=
  let P0 := (1 - reg / 8 % 2) * 0x80 + (1 - rm / 16 % 2) * 0x40 + (1 - rm / 8 % 2) * 0x20 +
    (1 - reg / 16 % 2) * 0x10 + mm
  let P1 := (15 - vvvv % 16) * 8 + 4 + pp
  let P2 := LL * 0x20 + (1 - vvvv / 16 % 2) * 8
  [0x62, P0, P1, P2, opc, modrm reg rm] ++ imm.toList

/-! ## Running a case -/

def hexN (v : Nat) (bits : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 v)
  "0x" ++ String.ofList (List.replicate (bits / 4 - s.length) '0') ++ s

def zget (s : MachineState) (k : Nat) : BitVec 512 := s.data.zmms.get512 (mmOf k)
def gget (s : MachineState) (k : Nat) : BitVec 64 := s.data.regs.get64 (gprOf k)

/-- Where the result lands. -/
inductive RDst where
  | zmm (k : Nat)
  | gpr (k : Nat) (bits : Nat)

/-- Run `bytes` on `s`; the result at `dst` and whether everything else was kept. -/
def runCase [SailChoice] (c : SailChoice.src.α) (s : MachineState) (bytes : List Nat) (dst : RDst) :
    Except String (Nat × Bool) := do
  let cl := (List.range bytes.length).map fun j =>
    (BitVec.ofNat 64 (pc0 + j), (bytes.getD j 0).toUInt8)
  let σ := buildσ cl [] s c
  let some τ := manualStep σ | .error "manualStep: none"
  let some (Z : Vector (BitVec 512) 32) := τ.regs.get? .zmms | .error "no zmms"
  let mut side := xrip τ == some (pc0 + bytes.length) && xflags τ == xflags σ
  let mut res := 0
  for k in List.range 32 do
    let v := Z.toList.getD k 0
    match dst with
    | .zmm d => if k = d then res := v.toNat else side := side && v == zget s k
    | .gpr _ _ => side := side && v == zget s k
  for k in List.range 16 do
    let v := xgpr τ (gprOf k)
    match dst with
    | .gpr d nb =>
      if k = d then
        match v with
        | some v =>
          res := v.toNat % 2 ^ nb
          -- a 32-bit destination is zero-extended to 64 bits
          side := side && v.toNat / 2 ^ nb == 0
        | none => side := false
      else side := side && v == some (gget s k)
    | .zmm _ => side := side && v == some (gget s k)
  return (res, side)

def lowN (v : BitVec 512) (bits : Nat) : Nat := v.toNat % 2 ^ bits

/-- One case: `ref` and its arguments from the start state. -/
def emit [SailChoice] (c : SailChoice.src.α) (name ref : String) (s : MachineState)
    (bytes : List Nat) (dst : RDst) (args : List (Nat × Nat)) (resBits : Nat) : IO Unit := do
  match runCase c s bytes dst with
  | .error e => IO.println s!"{name}\tERROR\t{e}\t-\t-"
  | .ok (r, side) =>
    let a := ",".intercalate (args.map fun (v, b) => hexN v b)
    IO.println s!"{name}\t{ref}\t{a}\t{hexN r resBits}\t{if side then "ok" else "SIDE"}"

def immEdges : List Nat := [0, 1, 4, 8, 15, 16, 17, 24, 31, 32, 33, 63, 64, 127, 128, 255]

def u2main : IO Unit := do
  let n := ((← IO.getEnv "HW_N").bind String.toNat?).getD 10000
  runChoice "trivial" (mix 7) fun c => do
  let seed := ((← IO.getEnv "HW_SEED").bind String.toNat?).getD 2
  let mut g : G := ⟨0x5eed_0000 + seed.toUInt64⟩
  for i in List.range n do
    -- one random state, registers and immediate per case, shared by every operation
    let (s, g1) := randState g
    let (reg16, g2) := g1.below 16
    let (rm16, g3) := g2.below 16
    let (v16, g4) := g3.below 16
    let (reg32, g5) := g4.below 32
    let (rm32, g6) := g5.below 32
    let (v32, g7) := g6.below 32
    let (immR, g8) := g7.below 256
    let (rexX, g9) := g8.below 3
    let (three, g10) := g9.below 2
    g := g10
    let imm := if i < 256 then i else if i < 512 then immEdges.getD (i % 16) 0 else immR
    let Z := zget s
    let G := gget s
    -- legacy SSE (registers 0-15)
    emit c s!"pshufb-{i}" "pshufb" s (legacy true 0x38 0x00 reg16 rm16 none rexX) (.zmm reg16)
      [(Z reg16 |>.toNat, 512), (lowN (Z rm16) 128, 128)] 512
    emit c s!"palignr-{i}" "palignr" s (legacy true 0x3A 0x0F reg16 rm16 (some imm) rexX)
      (.zmm reg16) [(Z reg16 |>.toNat, 512), (lowN (Z rm16) 128, 128), (imm, 8)] 512
    emit c s!"pblendw-{i}" "pblendw" s (legacy true 0x3A 0x0E reg16 rm16 (some imm) rexX)
      (.zmm reg16) [(Z reg16 |>.toNat, 512), (lowN (Z rm16) 128, 128), (imm, 8)] 512
    emit c s!"sha256rnds2-{i}" "sha256rnds2" s (legacy false 0x38 0xCB reg16 rm16 none rexX)
      (.zmm reg16) [(Z reg16 |>.toNat, 512), (lowN (Z rm16) 128, 128), (lowN (Z 0) 128, 128)] 512
    emit c s!"sha256msg1-{i}" "sha256msg1" s (legacy false 0x38 0xCC reg16 rm16 none rexX)
      (.zmm reg16) [(Z reg16 |>.toNat, 512), (lowN (Z rm16) 128, 128)] 512
    emit c s!"sha256msg2-{i}" "sha256msg2" s (legacy false 0x38 0xCD reg16 rm16 none rexX)
      (.zmm reg16) [(Z reg16 |>.toNat, 512), (lowN (Z rm16) 128, 128)] 512
    -- VEX (registers 0-15)
    let t := three == 1
    emit c s!"vmovd_to_xmm-{i}" "vmovd_to_xmm" s (vex t false false 1 0x6E reg16 rm16 0 none)
      (.zmm reg16) [((G rm16).toNat % 2 ^ 32, 32)] 512
    emit c s!"vmovq_to_xmm-{i}" "vmovq_to_xmm" s (vex t true false 1 0x6E reg16 rm16 0 none)
      (.zmm reg16) [((G rm16).toNat, 64)] 512
    emit c s!"vmovd_from_xmm-{i}" "vmovd_from_xmm" s (vex t false false 1 0x7E reg16 rm16 0 none)
      (.gpr rm16 32) [(Z reg16 |>.toNat, 512)] 32
    emit c s!"vmovq_from_xmm-{i}" "vmovq_from_xmm" s (vex t true false 1 0x7E reg16 rm16 0 none)
      (.gpr rm16 64) [(Z reg16 |>.toNat, 512)] 64
    emit c s!"vmovq_f3_7e-{i}" "vmovq_f3_7e" s (vex t false false 2 0x7E reg16 rm16 0 none)
      (.zmm reg16) [(Z rm16 |>.toNat, 512)] 512
    emit c s!"vmovq_66_d6_reg-{i}" "vmovq_66_d6_reg" s (vex t false false 1 0xD6 reg16 rm16 0 none)
      (.zmm rm16) [(Z reg16 |>.toNat, 512)] 512
    emit c s!"vpsrld_imm128-{i}" "vpsrld_imm128" s (vex t false false 1 0x72 2 rm16 v16 (some imm))
      (.zmm v16) [(lowN (Z rm16) 128, 128), (imm, 8)] 512
    emit c s!"vpsrld_imm256-{i}" "vpsrld_imm256" s (vex t false true 1 0x72 2 rm16 v16 (some imm))
      (.zmm v16) [(lowN (Z rm16) 256, 256), (imm, 8)] 512
    -- EVEX (registers 0-31)
    emit c s!"evex_vpsrld_imm512-{i}" "evex_vpsrld_imm512" s (evex 1 1 2 0x72 2 rm32 v32 (some imm))
      (.zmm v32) [(lowN (Z rm32) 512, 512), (imm, 8)] 512
    for (LL, vl) in [(0, 128), (1, 256), (2, 512)] do
      emit c s!"vmovdqu32_{vl}-{i}" s!"vmovdqu32_{vl}" s (evex 1 2 LL 0x6F reg32 rm32 0 none)
        (.zmm reg32) [(lowN (Z rm32) vl, vl)] 512
      emit c s!"vmovdqu32_{vl}st-{i}" s!"vmovdqu32_{vl}" s (evex 1 2 LL 0x7F reg32 rm32 0 none)
        (.zmm rm32) [(lowN (Z reg32) vl, vl)] 512
      emit c s!"vmovdqa32_{vl}-{i}" s!"vmovdqa32_{vl}" s (evex 1 1 LL 0x6F reg32 rm32 0 none)
        (.zmm reg32) [(lowN (Z rm32) vl, vl)] 512
      emit c s!"vmovdqa32_{vl}st-{i}" s!"vmovdqa32_{vl}" s (evex 1 1 LL 0x7F reg32 rm32 0 none)
        (.zmm rm32) [(lowN (Z reg32) vl, vl)] 512
      emit c s!"vprord{vl}-{i}" s!"vprord{vl}" s (evex 1 1 LL 0x72 0 rm32 v32 (some imm))
        (.zmm v32) [(lowN (Z rm32) vl, vl), (imm, 8)] 512
      emit c s!"vpternlogd{vl}-{i}" s!"vpternlogd{vl}" s (evex 3 1 LL 0x25 reg32 rm32 v32 (some imm))
        (.zmm reg32) [(lowN (Z reg32) vl, vl), (lowN (Z v32) vl, vl), (lowN (Z rm32) vl, vl),
          (imm, 8)] 512

#eval u2main
