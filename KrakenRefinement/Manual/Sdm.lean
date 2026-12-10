/-!
# Stage U2: the Operation sections of the Intel SDM, transcribed (Category A)

The x86isa model (`vendor/x86isa`) has no semantics for `pshufb`, `palignr`, `pblendw`,
`sha256rnds2`, `sha256msg1`, `sha256msg2`, the VEX `vmovd`/`vmovq` forms, `vpsrld` by an
immediate, or any EVEX instruction (`vmovdqu32`, `vmovdqa32`, `vprord`, `vpternlogd`): its
decoder ends in `x86_model_error` for them. This file transcribes the data part of each
instruction's **Operation** section from the Intel 64 and IA-32 Architectures Software
Developer's Manual, Volume 2, as reproduced at https://www.felixcloutier.com/x86/ (the December
2023 revision of the SDM; pages `pshufb`, `palignr`, `pblendw`, `sha256rnds2`, `sha256msg1`,
`sha256msg2`, `movd:movq`, `movq`, `psrlw:psrld:psrlq`, `movdqu:vmovdqu8:vmovdqu16:vmovdqu32:
vmovdqu64`, `movdqa:vmovdqa32:vmovdqa64`, `vprord:vprorvd:vprorq:vprorvq`,
`vpternlogd:vpternlogq`). Each definition quotes its pseudocode and follows it statement by
statement. The moves (`vmovd`, `vmovq`, `vmovdqu32`, `vmovdqa32`), whose Operation is a copy and
a zero-extension, are written out in `Manual/Exec.lean` next to their pseudocode.

The SHA pages use `Σ0`, `Σ1`, `σ0`, `σ1`, `Ch` and `Maj` without defining them; they are the
functions of FIPS 180-4 §4.1.2 (4.4)-(4.7), transcribed below.

Notation. `x[hi:lo]` is `x.extractLsb' lo (hi - lo + 1)`; `x[b]` is `x.getLsbD b`. A `FOR`
loop that writes element `j` of the destination for `j = 0 .. KL - 1` is `ofLanesM w KL f`,
whose lane `j` (bits `w*j + w - 1 .. w*j`) is `f j`. Only the forms without masking are
transcribed (`k1[j] OR *no writemask*` is always true): the intercepted EVEX patterns require
`EVEX.aaa = 000` (`Manual/Decode.lean`).
-/

namespace KrakenRefinement.Manual

/-! ## Lanes -/

/-- The vector of `k` lanes of `w` bits whose lane `i` (bits `w*i + w - 1 .. w*i`) is `f i`. -/
def ofLanesM (w : Nat) : (k : Nat) → (Nat → BitVec w) → BitVec (w * k)
  | 0, _ => (0#0).cast (by simp)
  | k + 1, f => ((f k) ++ ofLanesM w k f).cast (by rw [Nat.mul_succ, Nat.add_comm])

/-- Lane `i` of `w` bits of `x`: `x[w*i + w - 1 : w*i]`. -/
abbrev laneM {n : Nat} (w i : Nat) (x : BitVec n) : BitVec w := x.extractLsb' (w * i) w

/-! ## PSHUFB (legacy SSE, 128-bit operands) -/

/-- SDM `PSHUFB`, Operation, "PSHUFB (with 128 bit operands)":
```
TEMP := DEST
for i = 0 to 15 {
    if (SRC[(i * 8)+7] = 1 ) then
            DEST[(i*8)+7..(i*8)+0] := 0;
        else
            index[3..0] := SRC[(i*8)+3 .. (i*8)+0];
            DEST[(i*8)+7..(i*8)+0] := TEMP[(index*8+7)..(index*8+0)];
    endif
}
```
Description: "128-bit Legacy SSE version: ... Bits (MAXVL-1:128) of the corresponding YMM
destination register remain unchanged" (`Manual/Exec.lean`). -/
def pshufb128 (DEST SRC : BitVec 128) : BitVec 128 :=
  let TEMP := DEST
  ofLanesM 8 16 fun i =>
    if SRC.getLsbD (i * 8 + 7) then 0#8
    else
      let index : BitVec 4 := SRC.extractLsb' (i * 8) 4
      TEMP.extractLsb' (index.toNat * 8) 8

/-! ## PALIGNR (legacy SSE, 128-bit operands) -/

/-- SDM `PALIGNR`, Operation, "PALIGNR (With 128-bit Operands)":
```
temp1[255:0] := ((DEST[127:0] << 128) OR SRC[127:0])>>(imm8*8);
DEST[127:0] := temp1[127:0]
DEST[MAXVL-1:128] (Unmodified)
```
`<<` and `>>` are logical shifts of the 256-bit `temp1` (a shift by 256 or more bits gives 0). -/
def palignr128 (DEST SRC : BitVec 128) (imm8 : BitVec 8) : BitVec 128 :=
  let temp1 : BitVec 256 :=
    ((DEST.zeroExtend 256 <<< 128) ||| SRC.zeroExtend 256) >>> (imm8.toNat * 8)
  temp1.extractLsb' 0 128

/-! ## PBLENDW (legacy SSE, 128-bit) -/

/-- SDM `PBLENDW`, Operation, "PBLENDW (128-bit Legacy SSE Version)", eight statements of the
form (k = 0 .. 7)
```
IF (imm8[k] = 1) THEN DEST[16k+15:16k] := SRC[16k+15:16k]
ELSE DEST[16k+15:16k] := DEST[16k+15:16k]
```
(written out for k = 0 .. 7 on the page: `IF (imm8[0] = 1) THEN DEST[15:0] := SRC[15:0] ELSE
DEST[15:0] := DEST[15:0]`, ..., `IF (imm8[7] = 1) THEN DEST[127:112] := SRC[127:112] ELSE
DEST[127:112] := DEST[127:112]`). -/
def pblendw128 (DEST SRC : BitVec 128) (imm8 : BitVec 8) : BitVec 128 :=
  ofLanesM 16 8 fun k => if imm8.getLsbD k then laneM 16 k SRC else laneM 16 k DEST

/-! ## SHA-256 functions (FIPS 180-4 §4.1.2) -/

/-- FIPS 180-4 (4.2): `Ch(x, y, z) = (x ∧ y) ⊕ (¬x ∧ z)`. -/
def Ch (x y z : BitVec 32) : BitVec 32 := (x &&& y) ^^^ (~~~x &&& z)

/-- FIPS 180-4 (4.3): `Maj(x, y, z) = (x ∧ y) ⊕ (x ∧ z) ⊕ (y ∧ z)`. -/
def Maj (x y z : BitVec 32) : BitVec 32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- FIPS 180-4 (4.4): `Σ0(x) = ROTR^2(x) ⊕ ROTR^13(x) ⊕ ROTR^22(x)`. -/
def Sigma0 (x : BitVec 32) : BitVec 32 := x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22

/-- FIPS 180-4 (4.5): `Σ1(x) = ROTR^6(x) ⊕ ROTR^11(x) ⊕ ROTR^25(x)`. -/
def Sigma1 (x : BitVec 32) : BitVec 32 := x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25

/-- FIPS 180-4 (4.6): `σ0(x) = ROTR^7(x) ⊕ ROTR^18(x) ⊕ SHR^3(x)`. -/
def sigma0 (x : BitVec 32) : BitVec 32 := x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ x >>> 3

/-- FIPS 180-4 (4.7): `σ1(x) = ROTR^17(x) ⊕ ROTR^19(x) ⊕ SHR^10(x)`. -/
def sigma1 (x : BitVec 32) : BitVec 32 := x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ x >>> 10

/-! ## SHA256RNDS2 -/

/-- The eight working variables `A_i .. H_i` of `SHA256RNDS2`. -/
structure ShaVars where
  (A B C D E F G H : BitVec 32)

/-- The body of `SHA256RNDS2`'s `FOR i = 0 to 1` loop, for one `i`:
```
A_(i +1) := Ch (E_i, F_i, G_i) +Σ1( E_i) +WKi+ H_i + Maj(A_i , B_i, C_i) +Σ0( A_i);
B_(i +1) := A_i;
C_(i +1) := B_i ;
D_(i +1) := C_i;
E_(i +1) := Ch (E_i, F_i, G_i) +Σ1( E_i) +WKi+ H_i + D_i;
F_(i +1) := E_i ;
G_(i +1) := F_i;
H_(i +1) := G_i;
```
The `+` are 32-bit additions. -/
def ShaVars.step (v : ShaVars) (WK : BitVec 32) : ShaVars where
  A := Ch v.E v.F v.G + Sigma1 v.E + WK + v.H + Maj v.A v.B v.C + Sigma0 v.A
  B := v.A
  C := v.B
  D := v.C
  E := Ch v.E v.F v.G + Sigma1 v.E + WK + v.H + v.D
  F := v.E
  G := v.F
  H := v.G

/-- SDM `SHA256RNDS2`, Operation (`SRC1` is xmm1 = ModRM.reg, `SRC2` is xmm2 = ModRM.r/m, the
third operand is the implicit `XMM0`):
```
A_0 := SRC2[127:96];
B_0 := SRC2[95:64];
C_0 := SRC1[127:96];
D_0 := SRC1[95:64];
E_0 := SRC2[63:32];
F_0 := SRC2[31:0];
G_0 := SRC1[63:32];
H_0 := SRC1[31:0];
WK0 := XMM0[31: 0];
WK1 := XMM0[63: 32];
FOR i = 0 to 1
    (ShaVars.step)
ENDFOR
DEST[127:96] := A_2;
DEST[95:64] := B_2;
DEST[63:32] := E_2;
DEST[31:0] := F_2;
```
-/
def sha256rnds2 (SRC1 SRC2 XMM0 : BitVec 128) : BitVec 128 :=
  let v0 : ShaVars :=
    { A := SRC2.extractLsb' 96 32, B := SRC2.extractLsb' 64 32
      C := SRC1.extractLsb' 96 32, D := SRC1.extractLsb' 64 32
      E := SRC2.extractLsb' 32 32, F := SRC2.extractLsb' 0 32
      G := SRC1.extractLsb' 32 32, H := SRC1.extractLsb' 0 32 }
  let WK0 := XMM0.extractLsb' 0 32
  let WK1 := XMM0.extractLsb' 32 32
  let v1 := v0.step WK0
  let v2 := v1.step WK1
  v2.A ++ v2.B ++ v2.E ++ v2.F

/-! ## SHA256MSG1, SHA256MSG2 -/

/-- SDM `SHA256MSG1`, Operation (`SRC1` = xmm1 = ModRM.reg, `SRC2` = xmm2 = ModRM.r/m):
```
W4 := SRC2[31: 0] ;
W3 := SRC1[127:96] ;
W2 := SRC1[95:64] ;
W1 := SRC1[63: 32] ;
W0 := SRC1[31: 0] ;
DEST[127:96] := W3 + σ0( W4);
DEST[95:64] := W2 + σ0( W3);
DEST[63:32] := W1 + σ0( W2);
DEST[31:0] := W0 + σ0( W1);
```
-/
def sha256msg1 (SRC1 SRC2 : BitVec 128) : BitVec 128 :=
  let W4 := SRC2.extractLsb' 0 32
  let W3 := SRC1.extractLsb' 96 32
  let W2 := SRC1.extractLsb' 64 32
  let W1 := SRC1.extractLsb' 32 32
  let W0 := SRC1.extractLsb' 0 32
  (W3 + sigma0 W4) ++ (W2 + sigma0 W3) ++ (W1 + sigma0 W2) ++ (W0 + sigma0 W1)

/-- SDM `SHA256MSG2`, Operation (`SRC1` = xmm1 = ModRM.reg, `SRC2` = xmm2 = ModRM.r/m):
```
W14 := SRC2[95:64] ;
W15 := SRC2[127:96] ;
W16 := SRC1[31: 0] + σ1( W14) ;
W17 := SRC1[63: 32] + σ1( W15) ;
W18 := SRC1[95: 64] + σ1( W16) ;
W19 := SRC1[127: 96] + σ1( W17) ;
DEST[127:96] := W19 ;
DEST[95:64] := W18 ;
DEST[63:32] := W17 ;
DEST[31:0] := W16;
```
-/
def sha256msg2 (SRC1 SRC2 : BitVec 128) : BitVec 128 :=
  let W14 := SRC2.extractLsb' 64 32
  let W15 := SRC2.extractLsb' 96 32
  let W16 := SRC1.extractLsb' 0 32 + sigma1 W14
  let W17 := SRC1.extractLsb' 32 32 + sigma1 W15
  let W18 := SRC1.extractLsb' 64 32 + sigma1 W16
  let W19 := SRC1.extractLsb' 96 32 + sigma1 W17
  W19 ++ W18 ++ W17 ++ W16

/-! ## VPSRLD by an immediate -/

/-- SDM `PSRLW/PSRLD/PSRLQ`, Operation, helper `LOGICAL_RIGHT_SHIFT_DWORDS1(SRC, COUNT_SRC)`:
```
COUNT := COUNT_SRC[63:0];
IF (COUNT > 31)
THEN
    DEST[31:0] := 0
ELSE
    DEST[31:0] := ZeroExtend(SRC[31:0] >> COUNT);
FI;
```
`COUNT_SRC` is the immediate, zero-extended (`imm8`). -/
def logicalRightShiftDwords1 (SRC : BitVec 32) (imm8 : BitVec 8) : BitVec 32 :=
  let COUNT := imm8.toNat
  if COUNT > 31 then 0#32 else SRC >>> COUNT

/-- The VEX forms by an immediate, "VPSRLD (xmm, imm8) - VEX.128 Encoding" and "VPSRLD (ymm,
imm8) - VEX.256 Encoding":
```
DEST[127:0] := LOGICAL_RIGHT_SHIFT_DWORDS(SRC1, imm8)       (VEX.128)
DEST[MAXVL-1:128] := 0
DEST[255:0] := LOGICAL_RIGHT_SHIFT_DWORDS_256b(SRC1, imm8)  (VEX.256)
DEST[MAXVL-1:256] := 0;
```
with `LOGICAL_RIGHT_SHIFT_DWORDS(SRC, COUNT_SRC)`:
```
COUNT := COUNT_SRC[63:0];
IF (COUNT > 31)
THEN
    DEST[127:0] := 00000000000000000000000000000000H
ELSE
    DEST[31:0] := ZeroExtend(SRC[31:0] >> COUNT);
    (* Repeat shift operation for 2nd through 3rd words *)
    DEST[127:96] := ZeroExtend(SRC[127:96] >> COUNT);
FI;
```
(the `_256b` helper is the same over eight dwords, `DEST[255:0] := 0` when `COUNT > 31`). The
comment "2nd through 3rd words" is read as every dword in between (the Description: "the
(V)PSRLD instruction shifts each of the doublewords"). The EVEX form, "VPSRLD (EVEX Versions,
imm8)", without masking and with a register source:
```
(KL, VL) = (4, 128), (8, 256), (16, 512)
FOR j := 0 TO KL-1
    i := j * 32
    DEST[i+31:i] := LOGICAL_RIGHT_SHIFT_DWORDS1(SRC1[i+31:i], imm8)
ENDFOR
DEST[MAXVL-1:VL] := 0
```
All three are the EVEX loop below (`KL` dwords): the VEX helpers' whole-vector test
`COUNT > 31` gives the same result as the per-dword test of `LOGICAL_RIGHT_SHIFT_DWORDS1`, since
`COUNT` is the same for every dword. The zeroing above `VL` is in `Manual/Exec.lean`. -/
def psrldImm (KL : Nat) (SRC1 : BitVec (32 * KL)) (imm8 : BitVec 8) : BitVec (32 * KL) :=
  ofLanesM 32 KL fun j => logicalRightShiftDwords1 (laneM 32 j SRC1) imm8

/-! ## VPRORD by an immediate -/

/-- SDM `VPRORD/VPRORVD/VPRORQ/VPRORVQ`, Operation, helper `RIGHT_ROTATE_DWORDS(SRC,
COUNT_SRC)`:
```
COUNT := COUNT_SRC modulo 32;
DEST[31:0] := (SRC >> COUNT) | (SRC << (32 - COUNT));
```
The shifts are of the 32-bit `SRC` (at `COUNT = 0`, `SRC << 32` is 0). -/
def rightRotateDwords (SRC : BitVec 32) (COUNT_SRC : BitVec 8) : BitVec 32 :=
  let COUNT := COUNT_SRC.toNat % 32
  (SRC >>> COUNT) ||| (SRC <<< (32 - COUNT))

/-- "VPRORD (EVEX encoded versions)", without masking and with a register source:
```
(KL, VL) = (4, 128), (8, 256), (16, 512)
FOR j := 0 TO KL-1
    i := j * 32
    DEST[i+31:i] := RIGHT_ROTATE_DWORDS(SRC1[i+31:i], imm8)
ENDFOR
DEST[MAXVL-1:VL] := 0
```
-/
def prordImm (KL : Nat) (SRC1 : BitVec (32 * KL)) (imm8 : BitVec 8) : BitVec (32 * KL) :=
  ofLanesM 32 KL fun j => rightRotateDwords (laneM 32 j SRC1) imm8

/-! ## VPTERNLOGD -/

/-- SDM `VPTERNLOGD/VPTERNLOGQ`, Operation, "VPTERNLOGD (EVEX encoded versions)", without
masking and with a register `SRC2` (operand 1 = DEST = ModRM.reg, operand 2 = SRC1 =
EVEX.vvvv, operand 3 = SRC2 = ModRM.r/m):
```
(KL, VL) = (4, 128), (8, 256), (16, 512)
FOR j := 0 TO KL-1
    i := j * 32
        FOR k := 0 TO 31
            DEST[j][k] := imm[(DEST[i+k] << 2) + (SRC1[ i+k ] << 1) + SRC2[ i+k ]]
DEST[MAXVL-1:VL] := 0
```
`DEST[j][k]` is bit `k` of dword `j`, i.e. `DEST[i+k]`; every bit reads the destination's
value before the instruction. -/
def pternlogd (KL : Nat) (DEST SRC1 SRC2 : BitVec (32 * KL)) (imm : BitVec 8) :
    BitVec (32 * KL) :=
  ofLanesM 32 KL fun j =>
    let i := j * 32
    ofLanesM 1 32 fun k =>
      BitVec.ofBool (imm.getLsbD
        ((DEST.getLsbD (i + k)).toNat * 4 + (SRC1.getLsbD (i + k)).toNat * 2 +
          (SRC2.getLsbD (i + k)).toNat))

end KrakenRefinement.Manual
