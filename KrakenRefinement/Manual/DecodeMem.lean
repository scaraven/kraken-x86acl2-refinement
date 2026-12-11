import KrakenRefinement.Manual.Decode

/-!
# Stage P3: the memory-operand byte patterns the manual semantics intercepts

`decodeMemM b` reads the instruction bytes `b 0, b 1, …` (in 64-bit mode) of a memory form
(ModRM.mod ≠ 11) of a stage-U2 operation and returns the prefix, opcode, ModRM and SIB fields;
the register forms (mod = 11) are `decodeM`'s (`Manual/Decode.lean`), so the two never both
match. The displacement and the immediate are not read here: `execMemM` (`Manual/ExecMem.lean`)
reads them as the model's own handlers do, the displacement through the model's
`x86_effective_addr` (which returns its length), the immediate after it.

Legacy SSE (the opcode tables of the SDM pages `pshufb`, `palignr`, `pblendw`, `sha256*`, the
`xmm2/m128` operand); REX optional, `0100 0RXB` (REX.W = 0), directly before `0F`; no other
prefix; no `67` (address size 64 only):
* `66 [REX] 0F 38 00 /r`        `PSHUFB xmm1, m128`
* `66 [REX] 0F 3A 0F /r ib`     `PALIGNR xmm1, m128, imm8`
* `66 [REX] 0F 3A 0E /r ib`     `PBLENDW xmm1, m128, imm8`
* `NP [REX] 0F 38 CB /r`        `SHA256RNDS2 xmm1, m128, <XMM0>`
* `NP [REX] 0F 38 CC /r`        `SHA256MSG1 xmm1, m128`
* `NP [REX] 0F 38 CD /r`        `SHA256MSG2 xmm1, m128`

VEX (`C5` or `C4` with map `0F`; VEX.X̄ may now be 0: it extends the SIB index), VEX.L = 0,
VEX.vvvv = 1111b (pages `MOVD/MOVQ`, `MOVQ`):
* `VEX.128.66.0F.W0 6E /r`  `VMOVD xmm1, m32`; `.W1`: `VMOVQ xmm1, m64`
* `VEX.128.F3.0F.W0 7E /r`  `VMOVQ xmm1, m64` (WIG on the page; W0 intercepted)
* `VEX.128.66.0F.W0 7E /r`  `VMOVD m32, xmm1`; `.W1`: `VMOVQ m64, xmm1`
* `VEX.128.66.0F.W0 D6 /r`  `VMOVQ m64, xmm1` (WIG on the page; W0 intercepted)

EVEX (stage P3, pass 2; `62 P0 P1 P2`, SDM Vol. 2A §2.7.1, the fields as in `decodeEvex`),
map `0F`, W0, vvvv = 1111b, V̄' = 1, z = 0, b = 0 (no broadcast), aaa = 000 (no masking),
L'L ≠ 11 (pages `MOVDQU,VMOVDQU8/16/32/64` and `MOVDQA,VMOVDQA32/64`):
* `EVEX.{128,256,512}.F3.0F.W0 6F /r`  `VMOVDQU32 xmm1/ymm1/zmm1, m128/m256/m512`
* `EVEX.{128,256,512}.F3.0F.W0 7F /r`  `VMOVDQU32 m128/m256/m512, xmm1/ymm1/zmm1`
* `EVEX.{128,256,512}.66.0F.W0 6F /r`  `VMOVDQA32 xmm1/ymm1/zmm1, m128/m256/m512`
* `EVEX.{128,256,512}.66.0F.W0 7F /r`  `VMOVDQA32 m128/m256/m512, xmm1/ymm1/zmm1`
ModRM.mod = 01 is not intercepted: EVEX scales its 8-bit displacement by the access size
(`disp8*N`, §2.7.5; N is the vector length in bytes for these forms), which the model's
`x86_effective_addr` does not do; the encoder never emits it (`Enc.evexMemForms`). The register
number of ModRM.reg is extended by EVEX.R̄ and R̄' (0-31); EVEX.X̄ and B̄ extend the index and
base (the REX-layout byte below).

EVEX with an immediate (stage P3, pass 3; pages `VPRORD/VPRORVD/VPRORQ/VPRORVQ`,
`PSRLW/PSRLD/PSRLQ`, `VPTERNLOGD/VPTERNLOGQ`), the same fields except: pp `66`, W0, the register
`V̄'vvvv` read (`vvvv`), one immediate byte after the displacement:
* `EVEX.{128,256,512}.66.0F.W0 72 /0 ib`   `VPRORD xmm1/ymm1/zmm1 (vvvv), m128/m256/m512, imm8`
* `EVEX.{128,256,512}.66.0F.W0 72 /2 ib`   `VPSRLD xmm1/ymm1/zmm1 (vvvv), m128/m256/m512, imm8`
* `EVEX.{128,256,512}.66.0F3A.W0 25 /r ib` `VPTERNLOGD xmm1 (reg), xmm2 (vvvv), m128/m256/m512,
  imm8`
This decoder is tried only where `decodeEvexMem` finds no move. On the `/0` and `/2` forms it
requires EVEX.R̄ = R̄' = 1 (the encoder's bytes); other values are not intercepted, since no
hardware vector covers them (unlike `decodeEvex` for the register forms, which ignores them).

`rex` is the byte `x86_effective_addr` reads its base and index extension bits from: the REX
byte (0 without one) for legacy SSE, `0100 0RXB` built from VEX.R̄X̄B̄ for VEX and from
EVEX.R̄X̄B̄ for EVEX.
-/

namespace KrakenRefinement.Manual

/-- A decoded intercepted memory form, up to ModRM and SIB. -/
structure MemDec where
  op : MOp
  enc : MEnc
  /-- Number of dwords of the vector length: 4 (128 bits), 8 (256) or 16 (512, EVEX only). -/
  KL : Nat
  /-- ModRM.reg, extended: the register operand. -/
  reg : BitVec 5
  /-- The REX-layout byte of the base and index extensions (module docstring). -/
  rex : BitVec 8
  modrm : BitVec 8
  /-- The SIB byte, 0 when ModRM.r/m ≠ 100b. -/
  sib : BitVec 8
  /-- Offset of the first byte after ModRM and SIB (the displacement, if any). -/
  M : Nat
  /-- Number of immediate bytes after the displacement (0 or 1). -/
  immLen : Nat
  /-- Stage P3, pass 3: the register in `EVEX.V̄'vvvv` (inverted back), 0 for the other forms. -/
  vvvv : BitVec 5 := 0
  deriving DecidableEq, Repr

/-- The register-form record with the same operation, encoding and width: what `faultM` reads. -/
def MemDec.mdec (m : MemDec) : MDec :=
  { op := m.op, enc := m.enc, KL := m.KL, reg := m.reg, rm := 0, vvvv := 0, imm := 0, len := 0 }

/-- The REX-layout byte `0100 0RXB`. -/
def rexOf (r x b : Bool) : BitVec 8 :=
  BitVec.ofNat 8 (0x40 + (if r then 4 else 0) + (if x then 2 else 0) + (if b then 1 else 0))

/-- Legacy SSE memory form: at `p`, an optional REX (`0x40..0x47`) and `0F esc op modrm [sib]`
with mod ≠ 11. `np`: no `66` was seen (the SHA opcodes); otherwise `66` was byte 0. -/
def decodeLegacyMem (b : Nat → Option (BitVec 8)) (np : Bool) (p : Nat) : Option MemDec := do
  let r ← b p
  let (rex, q) : BitVec 8 × Nat :=
    if r.extractLsb' 3 5 = 0b01000#5 then (r, p + 1) else (0#8, p)
  guard ((← b q) = 0x0F)
  let esc ← b (q + 1)
  let opc ← b (q + 2)
  let m ← b (q + 3)
  guard (modOf m != 3)
  let sib ← if rmOf m = 4 then b (q + 4) else pure 0#8
  let M := q + 4 + (if rmOf m = 4 then 1 else 0)
  let reg := regNum false (rex.getLsbD 2) (regOf m)
  let mk (op : MOp) (immLen : Nat) : MemDec :=
    { op, enc := .legacy, KL := 4, reg, rex, modrm := m, sib, M, immLen }
  match np, esc, opc with
  | false, 0x38, 0x00 => some (mk .pshufb 0)
  | false, 0x3A, 0x0F => some (mk .palignr 1)
  | false, 0x3A, 0x0E => some (mk .pblendw 1)
  | true, 0x38, 0xCB => some (mk .sha256rnds2 0)
  | true, 0x38, 0xCC => some (mk .sha256msg1 0)
  | true, 0x38, 0xCD => some (mk .sha256msg2 0)
  | _, _, _ => none

/-- VEX memory form, after the prefix: the opcode at `p`, ModRM at `p + 1` (mod ≠ 11). -/
def decodeVexMemBody (b : Nat → Option (BitVec 8)) (rex : BitVec 8) (R W L : Bool)
    (vRaw : BitVec 4) (pp : BitVec 2) (p : Nat) : Option MemDec := do
  let opc ← b p
  let m ← b (p + 1)
  guard (modOf m != 3)
  guard (!L && vRaw = 0xF)
  let sib ← if rmOf m = 4 then b (p + 2) else pure 0#8
  let M := p + 2 + (if rmOf m = 4 then 1 else 0)
  let reg := regNum false R (regOf m)
  let mk (op : MOp) : MemDec := { op, enc := .vex, KL := 4, reg, rex, modrm := m, sib, M, immLen := 0 }
  match opc, pp with
  | 0x6E, 1 => some (mk (.vmovToXmm W))
  | 0x7E, 1 => some (mk (.vmovFromXmm W))
  | 0x7E, 2 => if !W then some (mk (.vmovToXmm true)) else none
  | 0xD6, 1 => if !W then some (mk (.vmovFromXmm true)) else none
  | _, _ => none

/-- VEX memory form: `C5` (two bytes) or `C4` (three bytes, map `0F`) at byte 0. -/
def decodeVexMem (b : Nat → Option (BitVec 8)) : Option MemDec := do
  let b0 ← b 0
  let b1 ← b 1
  if b0 = 0xC5 then
    let R := !b1.getLsbD 7
    decodeVexMemBody b (rexOf R false false) R false (b1.getLsbD 2) (b1.extractLsb' 3 4)
      (b1.extractLsb' 0 2) 2
  else if b0 = 0xC4 then do
    let b2 ← b 2
    guard (b1.extractLsb' 0 5 = 1)
    let R := !b1.getLsbD 7
    decodeVexMemBody b (rexOf R (!b1.getLsbD 6) (!b1.getLsbD 5)) R (b2.getLsbD 7) (b2.getLsbD 2)
      (b2.extractLsb' 3 4) (b2.extractLsb' 0 2) 3
  else none

/-- EVEX memory form (stage P3, pass 2): `62 P0 P1 P2 opcode modrm [sib]` at byte 0, mod = 00 or
10 (module docstring). -/
def decodeEvexMem (b : Nat → Option (BitVec 8)) : Option MemDec := do
  guard ((← b 0) = 0x62)
  let P0 ← b 1
  let P1 ← b 2
  let P2 ← b 3
  let opc ← b 4
  let m ← b 5
  guard (modOf m != 3 && modOf m != 1)
  -- P0[3:2] = 00, map 0F, P1[2] = 1, z = 0, b = 0, aaa = 000, L'L ≠ 11
  guard (P0.extractLsb' 2 2 = 0 && P0.extractLsb' 0 2 = 1 && P1.getLsbD 2 && !P2.getLsbD 7 &&
    !P2.getLsbD 4 && P2.extractLsb' 0 3 = 0 && P2.extractLsb' 5 2 != 3)
  -- W0, vvvv = 1111b, V̄' = 1
  guard (!P1.getLsbD 7 && P1.extractLsb' 3 4 = 0xF && P2.getLsbD 3)
  let sib ← if rmOf m = 4 then b 6 else pure 0#8
  let M := 6 + (if rmOf m = 4 then 1 else 0)
  let reg := regNum (!P0.getLsbD 4) (!P0.getLsbD 7) (regOf m)
  let rex := rexOf (!P0.getLsbD 7) (!P0.getLsbD 6) (!P0.getLsbD 5)
  let KL := 4 * 2 ^ (P2.extractLsb' 5 2).toNat
  let mk (op : MOp) : MemDec :=
    { op, enc := .evex, KL, reg, rex, modrm := m, sib, M, immLen := 0 }
  match P1.extractLsb' 0 2, opc with
  | 2, 0x6F => some (mk (.vmovdqu32 false))
  | 2, 0x7F => some (mk (.vmovdqu32 true))
  | 1, 0x6F => some (mk (.vmovdqa32 false))
  | 1, 0x7F => some (mk (.vmovdqa32 true))
  | _, _ => none

/-- EVEX memory form with an immediate (stage P3, pass 3): `62 P0 P1 P2 opcode modrm [sib]` at
byte 0, mod = 00 or 10, pp `66`, W0, the register `V̄'vvvv` free (module docstring). -/
def decodeEvexMemI (b : Nat → Option (BitVec 8)) : Option MemDec := do
  guard ((← b 0) = 0x62)
  let P0 ← b 1
  let P1 ← b 2
  let P2 ← b 3
  let opc ← b 4
  let m ← b 5
  guard (modOf m != 3 && modOf m != 1)
  -- P0[3:2] = 00, P1[2] = 1, z = 0, b = 0, aaa = 000, L'L ≠ 11, W0, pp = 66
  guard (P0.extractLsb' 2 2 = 0 && P1.getLsbD 2 && !P2.getLsbD 7 && !P2.getLsbD 4 &&
    P2.extractLsb' 0 3 = 0 && P2.extractLsb' 5 2 != 3 && !P1.getLsbD 7 && P1.extractLsb' 0 2 = 1)
  let sib ← if rmOf m = 4 then b 6 else pure 0#8
  let M := 6 + (if rmOf m = 4 then 1 else 0)
  let reg := regNum (!P0.getLsbD 4) (!P0.getLsbD 7) (regOf m)
  let rex := rexOf (!P0.getLsbD 7) (!P0.getLsbD 6) (!P0.getLsbD 5)
  let KL := 4 * 2 ^ (P2.extractLsb' 5 2).toNat
  let vvvv := BitVec.ofBool (!P2.getLsbD 3) ++ ~~~(P1.extractLsb' 3 4)
  let mk (op : MOp) : MemDec :=
    { op, enc := .evex, KL, reg, rex, modrm := m, sib, M, immLen := 1, vvvv }
  match P0.extractLsb' 0 2, opc with
  | 1, 0x72 =>
    if !(P0.getLsbD 7 && P0.getLsbD 4) then none
    else if regOf m = 0 then some (mk .vprord)
    else if regOf m = 2 then some (mk .vpsrld)
    else none
  | 3, 0x25 => some (mk .vpternlogd)
  | _, _ => none

/-- The intercepted memory patterns (module docstring). -/
def decodeMemM (b : Nat → Option (BitVec 8)) : Option MemDec := do
  let b0 ← b 0
  if b0 = 0x66 then decodeLegacyMem b false 1
  else if b0 = 0xC4 || b0 = 0xC5 then decodeVexMem b
  else if b0 = 0x62 then
    match decodeEvexMem b with
    | some m => some m
    | none => decodeEvexMemI b
  else decodeLegacyMem b true 0

end KrakenRefinement.Manual
