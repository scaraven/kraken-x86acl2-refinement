import KrakenRefinement.Manual.Decode

/-!
Stage U2: guard tests of the intercepted patterns (`Manual/Decode.lean`), checked by `decide`.
Each positive row is the encoder's bytes for one form (`test/genc/u2/check.out`); each negative
row is a byte pattern the SDM gives a fault or another meaning, which must not be intercepted
(it falls through to the model, whose step fails as the CPU faults). Run:
`timeout 600 lake env lean test/u2/Guards.lean` (silent on success).
-/

open KrakenRefinement.Manual

/-- The bytes `l` as the decoder's byte function. -/
def bytesOf (l : List Nat) (j : Nat) : Option (BitVec 8) := (l[j]?).map (BitVec.ofNat 8)

def dec (l : List Nat) : Option MDec := decodeM (bytesOf l)

/-! ## Positive rows -/

-- pshufb %xmm15, %xmm0: 66 41 0f 38 00 c7
example : dec [0x66, 0x41, 0x0f, 0x38, 0x00, 0xc7] = some
    { op := .pshufb, enc := .legacy, KL := 4, reg := 0, rm := 15, vvvv := 0, imm := 0,
      len := 6 } := by decide
-- palignr $255, %xmm2, %xmm2: 66 0f 3a 0f d2 ff
example : dec [0x66, 0x0f, 0x3a, 0x0f, 0xd2, 0xff] = some
    { op := .palignr, enc := .legacy, KL := 4, reg := 2, rm := 2, vvvv := 0, imm := 0xff,
      len := 6 } := by decide
-- sha256rnds2 %xmm0, %xmm9, %xmm4: 41 0f 38 cb e1
example : dec [0x41, 0x0f, 0x38, 0xcb, 0xe1] = some
    { op := .sha256rnds2, enc := .legacy, KL := 4, reg := 4, rm := 9, vvvv := 0, imm := 0,
      len := 5 } := by decide
-- vmovq %rsp, %xmm11: c4 61 f9 6e dc
example : dec [0xc4, 0x61, 0xf9, 0x6e, 0xdc] = some
    { op := .vmovToXmm true, enc := .vex, KL := 4, reg := 11, rm := 4, vvvv := 0, imm := 0,
      len := 5 } := by decide
-- vmovd %xmm1, %r14d: c4 c1 79 7e ce
example : dec [0xc4, 0xc1, 0x79, 0x7e, 0xce] = some
    { op := .vmovFromXmm false, enc := .vex, KL := 4, reg := 1, rm := 14, vvvv := 0, imm := 0,
      len := 5 } := by decide
-- vmovq %xmm15, %xmm0 (66 0f d6 form): c5 79 d6 f8; destination xmm0 recorded in `reg`
example : dec [0xc5, 0x79, 0xd6, 0xf8] = some
    { op := .vmovqXmm, enc := .vex, KL := 4, reg := 0, rm := 15, vvvv := 0, imm := 0,
      len := 4 } := by decide
-- vpsrld $31, %ymm4, %ymm11: c5 a5 72 d4 1f
example : dec [0xc5, 0xa5, 0x72, 0xd4, 0x1f] = some
    { op := .vpsrld, enc := .vex, KL := 8, reg := 2, rm := 4, vvvv := 11, imm := 31,
      len := 5 } := by decide
-- vpternlogd $31, %xmm15, %xmm27, %xmm4: 62 d3 25 00 25 e7 1f
example : dec [0x62, 0xd3, 0x25, 0x00, 0x25, 0xe7, 0x1f] = some
    { op := .vpternlogd, enc := .evex, KL := 4, reg := 4, rm := 15, vvvv := 27, imm := 31,
      len := 7 } := by decide
-- vmovdqa32 %zmm31, %zmm31: 62 01 7d 48 6f ff
example : dec [0x62, 0x01, 0x7d, 0x48, 0x6f, 0xff] = some
    { op := .vmovdqa32 false, enc := .evex, KL := 16, reg := 31, rm := 31, vvvv := 0, imm := 0,
      len := 6 } := by decide

/-! ## Negative rows: not intercepted -/

-- memory operand (mod = 01): pshufb 8(%rdi), %xmm1
example : dec [0x66, 0x0f, 0x38, 0x00, 0x4f, 0x08] = none := by decide
-- LOCK prefix before pshufb (#UD)
example : dec [0xf0, 0x66, 0x0f, 0x38, 0x00, 0xc1] = none := by decide
-- pshufb without 66 is the MMX form
example : dec [0x0f, 0x38, 0x00, 0xc1] = none := by decide
-- REX before 66 (the 66 is then not a mandatory prefix of this opcode)
example : dec [0x41, 0x66, 0x0f, 0x38, 0x00, 0xc1] = none := by decide
-- vmovd with VEX.L = 1 (#UD): c5 fd 6e c0
example : dec [0xc5, 0xfd, 0x6e, 0xc0] = none := by decide
-- vmovd with VEX.vvvv ≠ 1111b (#UD): c5 f1 6e c0
example : dec [0xc5, 0xf1, 0x6e, 0xc0] = none := by decide
-- EVEX with a writemask (aaa = 001): vmovdqu32 %zmm1, %zmm0{%k1}
example : dec [0x62, 0xf1, 0x7e, 0x49, 0x6f, 0xc1] = none := by decide
-- EVEX zeroing (z = 1)
example : dec [0x62, 0xf1, 0x7e, 0xc9, 0x6f, 0xc1] = none := by decide
-- EVEX.b = 1 (broadcast/rounding control) on vprord
example : dec [0x62, 0xf1, 0x75, 0x58, 0x72, 0xc2, 0x01] = none := by decide
-- EVEX L'L = 11 (reserved)
example : dec [0x62, 0xf1, 0x7e, 0x68, 0x6f, 0xc1] = none := by decide
-- EVEX.W = 1 (vmovdqu64)
example : dec [0x62, 0xf1, 0xfe, 0x48, 0x6f, 0xc1] = none := by decide
-- EVEX P0 bit 3 set (reserved, #UD)
example : dec [0x62, 0xf9, 0x7e, 0x48, 0x6f, 0xc1] = none := by decide
-- EVEX P1 bit 2 clear (reserved, #UD)
example : dec [0x62, 0xf1, 0x7a, 0x48, 0x6f, 0xc1] = none := by decide
-- vmovdqu32 with EVEX.vvvv ≠ 1111b (#UD)
example : dec [0x62, 0xf1, 0x76, 0x48, 0x6f, 0xc1] = none := by decide
-- vpsrld EVEX.128 (not intercepted: Kraken's encoder uses VEX for xmm0-15)
example : dec [0x62, 0xf1, 0x75, 0x08, 0x72, 0xd1, 0x03] = none := by decide
-- truncated instruction
example : dec [0x62, 0xf1, 0x7e, 0x48, 0x6f] = none := by decide
