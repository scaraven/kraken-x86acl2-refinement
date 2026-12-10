/-!
# Stage U2: the byte patterns the manual semantics intercepts

`decodeM b` reads the instruction bytes `b 0, b 1, …` (in 64-bit mode) and returns the decoded
instruction exactly when they form one of the patterns below, every field the SDM reserves at
its valid value; otherwise `none`, and the step is the model's (`Manual/Step.lean`). Only
register operands are intercepted: ModRM.mod = 11 in every pattern.

Legacy SSE (opcode tables of the SDM pages `pshufb`, `palignr`, `pblendw`, `sha256*`); the REX
byte is optional and, when present, is one byte `0100 0RXB` (REX.W = 0), directly before `0F`;
no other prefix:
* `66 [REX] 0F 38 00 /r`        `PSHUFB xmm1, xmm2`
* `66 [REX] 0F 3A 0F /r ib`     `PALIGNR xmm1, xmm2, imm8`
* `66 [REX] 0F 3A 0E /r ib`     `PBLENDW xmm1, xmm2, imm8`
* `NP [REX] 0F 38 CB /r`        `SHA256RNDS2 xmm1, xmm2, <XMM0>`
* `NP [REX] 0F 38 CC /r`        `SHA256MSG1 xmm1, xmm2`
* `NP [REX] 0F 38 CD /r`        `SHA256MSG2 xmm1, xmm2`

VEX (`C5 [R̄ v̄v̄v̄v̄ L pp]` or `C4 [R̄ X̄ B̄ m-mmmm] [W v̄v̄v̄v̄ L pp]`, map `0F` only, the
three-byte form with X̄ = 1; nothing before `C4`/`C5`):
* `VEX.128.66.0F.W0 6E /r`  `VMOVD xmm1, r32`; `.W1`: `VMOVQ xmm1, r64` (VEX.vvvv = 1111b)
* `VEX.128.66.0F.W0 7E /r`  `VMOVD r32, xmm1`; `.W1`: `VMOVQ r64, xmm1` (VEX.vvvv = 1111b)
* `VEX.128.F3.0F.W0 7E /r`  `VMOVQ xmm1, xmm2` (VEX.vvvv = 1111b; the page says WIG, only W0 is
  intercepted, and the two-byte `C5` form has W = 0)
* `VEX.128.66.0F.W0 72 /2 ib`, `VEX.256.66.0F.W0 72 /2 ib`  `VPSRLD xmm1/ymm1, xmm2/ymm2, imm8`
  (VEX.vvvv is the destination, ModRM.r/m the source; WIG on the page, W0 intercepted)

EVEX (`62 P0 P1 P2`, SDM Vol. 2 §2.7.1: P0 = `R̄ X̄ B̄ R̄' 0 0 m m`, P1 = `W v̄v̄v̄v̄ 1 p p`,
P2 = `z L'L b V̄' a a a`; nothing before `62`). Required: P0[3:2] = 00, P1[2] = 1, z = 0,
b = 0, aaa = 000 (no masking, no broadcast or rounding: Kraken has none), L'L ≠ 11:
* `EVEX.{128,256,512}.F3.0F.W0 6F /r`, `7F /r`  `VMOVDQU32` load / store form (vvvv = 1111b,
  V̄' = 1)
* `EVEX.{128,256,512}.66.0F.W0 6F /r`, `7F /r`  `VMOVDQA32` load / store form (vvvv = 1111b,
  V̄' = 1)
* `EVEX.{128,256,512}.66.0F.W0 72 /0 ib`  `VPRORD` (V̄':vvvv is the destination)
* `EVEX.512.66.0F.W0 72 /2 ib`  `VPSRLD zmm1, zmm2, imm8` (V̄':vvvv is the destination)
* `EVEX.{128,256,512}.66.0F3A.W0 25 /r ib`  `VPTERNLOGD` (V̄':vvvv is the first source)

Register numbers: ModRM.reg is extended by REX.R / VEX.R̄ / EVEX.R̄ and R̄' (bit 4); ModRM.r/m
by REX.B / VEX.B̄ / EVEX.B̄ and, for a vector register, EVEX.X̄ (bit 4, §2.7.2).
-/

namespace KrakenRefinement.Manual

/-- The operations of stage U2. -/
inductive MOp where
  | pshufb | palignr | pblendw | sha256rnds2 | sha256msg1 | sha256msg2
  /-- `VMOVD xmm1, r32` (`w64 = false`) or `VMOVQ xmm1, r64`. -/
  | vmovToXmm (w64 : Bool)
  /-- `VMOVD r32, xmm1` (`w64 = false`) or `VMOVQ r64, xmm1`. -/
  | vmovFromXmm (w64 : Bool)
  /-- `VMOVQ xmm1, xmm2` (`VEX.128.F3.0F 7E`, or `VEX.128.66.0F D6` with the operands
  exchanged). -/
  | vmovqXmm
  | vpsrld
  /-- `VMOVDQU32`; `store`: the `7F` form (destination ModRM.r/m). -/
  | vmovdqu32 (store : Bool)
  /-- `VMOVDQA32`; `store`: the `7F` form (destination ModRM.r/m). -/
  | vmovdqa32 (store : Bool)
  | vprord | vpternlogd
  deriving DecidableEq, Repr

/-- The encoding family. -/
inductive MEnc where
  | legacy | vex | evex
  deriving DecidableEq, Repr

/-- A decoded intercepted instruction. -/
structure MDec where
  op : MOp
  enc : MEnc
  /-- Number of dwords of the vector length: 4 (128 bits), 8 (256) or 16 (512). -/
  KL : Nat
  /-- ModRM.reg, extended. -/
  reg : BitVec 5
  /-- ModRM.r/m, extended (a register: mod = 11). -/
  rm : BitVec 5
  /-- VEX/EVEX `vvvv` (with EVEX.V̄'), un-inverted; 0 for legacy. -/
  vvvv : BitVec 5
  imm : BitVec 8
  /-- Instruction length in bytes. -/
  len : Nat
  deriving DecidableEq, Repr

/-- ModRM fields. -/
def modOf (m : BitVec 8) : BitVec 2 := m.extractLsb' 6 2
def regOf (m : BitVec 8) : BitVec 3 := m.extractLsb' 3 3
def rmOf (m : BitVec 8) : BitVec 3 := m.extractLsb' 0 3

/-- A 5-bit register number from its bit 4, bit 3 and low three bits. -/
def regNum (b4 b3 : Bool) (low : BitVec 3) : BitVec 5 :=
  BitVec.ofBool b4 ++ BitVec.ofBool b3 ++ low

/-- Legacy SSE: at `p`, an optional REX (`0x40..0x47`) and `0F esc op modrm [ib]`. `np`: no
`66` prefix was seen (the SHA opcodes); otherwise `66` was byte 0. -/
def decodeLegacy (b : Nat → Option (BitVec 8)) (np : Bool) (p : Nat) : Option MDec := do
  let r ← b p
  let (rex, q) : BitVec 8 × Nat :=
    if r.extractLsb' 3 5 = 0b01000#5 then (r, p + 1) else (0#8, p)
  guard ((← b q) = 0x0F)
  let esc ← b (q + 1)
  let opc ← b (q + 2)
  let m ← b (q + 3)
  guard (modOf m = 3)
  let reg := regNum false (rex.getLsbD 2) (regOf m)
  let rm := regNum false (rex.getLsbD 0) (rmOf m)
  let mk (op : MOp) (imm : BitVec 8) (len : Nat) : MDec :=
    { op, enc := .legacy, KL := 4, reg, rm, vvvv := 0, imm, len }
  match np, esc, opc with
  | false, 0x38, 0x00 => some (mk .pshufb 0 (q + 4))
  | false, 0x3A, 0x0F => do some (mk .palignr (← b (q + 4)) (q + 5))
  | false, 0x3A, 0x0E => do some (mk .pblendw (← b (q + 4)) (q + 5))
  | true, 0x38, 0xCB => some (mk .sha256rnds2 0 (q + 4))
  | true, 0x38, 0xCC => some (mk .sha256msg1 0 (q + 4))
  | true, 0x38, 0xCD => some (mk .sha256msg2 0 (q + 4))
  | _, _, _ => none

/-- VEX, after the prefix: the fields (R, B as register-number bits, i.e. un-inverted), the
opcode at `p`, ModRM at `p + 1`. -/
def decodeVexBody (b : Nat → Option (BitVec 8)) (R B W L : Bool) (vRaw : BitVec 4)
    (pp : BitVec 2) (p : Nat) : Option MDec := do
  let opc ← b p
  let m ← b (p + 1)
  guard (modOf m = 3)
  let reg := regNum false R (regOf m)
  let rm := regNum false B (rmOf m)
  let vvvv : BitVec 5 := 0#1 ++ ~~~vRaw
  let mk (op : MOp) (KL : Nat) (imm : BitVec 8) (len : Nat) : MDec :=
    { op, enc := .vex, KL, reg, rm, vvvv, imm, len }
  match opc, pp with
  | 0x6E, 1 => if !L && vRaw = 0xF then some (mk (.vmovToXmm W) 4 0 (p + 2)) else none
  | 0x7E, 1 => if !L && vRaw = 0xF then some (mk (.vmovFromXmm W) 4 0 (p + 2)) else none
  | 0x7E, 2 => if !L && !W && vRaw = 0xF then some (mk .vmovqXmm 4 0 (p + 2)) else none
  -- VMOVQ xmm1/m64, xmm2 (VEX.128.66.0F.WIG D6 /r, operand encoding MR): the destination is
  -- ModRM.r/m, the source ModRM.reg; recorded with the two fields exchanged, so that `reg` is the
  -- destination as for `7E`
  | 0xD6, 1 =>
    if !L && !W && vRaw = 0xF then some { mk .vmovqXmm 4 0 (p + 2) with reg := rm, rm := reg }
    else none
  | 0x72, 1 =>
    if !W && regOf m = 2 then do some (mk .vpsrld (if L then 8 else 4) (← b (p + 2)) (p + 3))
    else none
  | _, _ => none

/-- VEX: `C5` (two bytes) or `C4` (three bytes, map `0F`, X̄ = 1) at byte 0. -/
def decodeVex (b : Nat → Option (BitVec 8)) : Option MDec := do
  let b0 ← b 0
  let b1 ← b 1
  if b0 = 0xC5 then
    decodeVexBody b (!b1.getLsbD 7) false false (b1.getLsbD 2) (b1.extractLsb' 3 4)
      (b1.extractLsb' 0 2) 2
  else if b0 = 0xC4 then do
    let b2 ← b 2
    guard (b1.extractLsb' 0 5 = 1 && b1.getLsbD 6)
    decodeVexBody b (!b1.getLsbD 7) (!b1.getLsbD 5) (b2.getLsbD 7) (b2.getLsbD 2)
      (b2.extractLsb' 3 4) (b2.extractLsb' 0 2) 3
  else none

/-- EVEX: `62 P0 P1 P2 opcode modrm [ib]` at byte 0. -/
def decodeEvex (b : Nat → Option (BitVec 8)) : Option MDec := do
  guard ((← b 0) = 0x62)
  let P0 ← b 1
  let P1 ← b 2
  let P2 ← b 3
  let opc ← b 4
  let m ← b 5
  guard (modOf m = 3)
  -- P0[3:2] = 00, P1[2] = 1, z = 0, b = 0, aaa = 000, L'L ≠ 11
  guard (P0.extractLsb' 2 2 = 0 && P1.getLsbD 2 && !P2.getLsbD 7 && !P2.getLsbD 4 &&
    P2.extractLsb' 0 3 = 0 && P2.extractLsb' 5 2 != 3)
  let mm := P0.extractLsb' 0 2
  let W := P1.getLsbD 7
  let vRaw := P1.extractLsb' 3 4
  let pp := P1.extractLsb' 0 2
  let LL := P2.extractLsb' 5 2
  let vHi := !P2.getLsbD 3
  let reg := regNum (!P0.getLsbD 4) (!P0.getLsbD 7) (regOf m)
  let rm := regNum (!P0.getLsbD 6) (!P0.getLsbD 5) (rmOf m)
  let vvvv := BitVec.ofBool vHi ++ ~~~vRaw
  let KL := 4 * 2 ^ LL.toNat
  let noV := vRaw = 0xF && !vHi
  let mk (op : MOp) (imm : BitVec 8) (len : Nat) : MDec :=
    { op, enc := .evex, KL, reg, rm, vvvv, imm, len }
  guard (!W)
  match mm, pp, opc with
  | 1, 2, 0x6F => if noV then some (mk (.vmovdqu32 false) 0 6) else none
  | 1, 2, 0x7F => if noV then some (mk (.vmovdqu32 true) 0 6) else none
  | 1, 1, 0x6F => if noV then some (mk (.vmovdqa32 false) 0 6) else none
  | 1, 1, 0x7F => if noV then some (mk (.vmovdqa32 true) 0 6) else none
  | 1, 1, 0x72 =>
    if regOf m = 0 then do some (mk .vprord (← b 6) 7)
    else if regOf m = 2 && LL = 2 then do some (mk .vpsrld (← b 6) 7)
    else none
  | 3, 1, 0x25 => do some (mk .vpternlogd (← b 6) 7)
  | _, _, _ => none

/-- The intercepted patterns (module docstring). -/
def decodeM (b : Nat → Option (BitVec 8)) : Option MDec := do
  let b0 ← b 0
  if b0 = 0x66 then decodeLegacy b false 1
  else if b0 = 0xC4 || b0 = 0xC5 then decodeVex b
  else if b0 = 0x62 then decodeEvex b
  else decodeLegacy b true 0

end KrakenRefinement.Manual
