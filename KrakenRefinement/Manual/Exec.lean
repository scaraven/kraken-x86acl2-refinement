import Out.Step
import KrakenRefinement.Manual.Sdm
import KrakenRefinement.Manual.Decode

/-!
# Stage U2: the manual handlers, on the model's state

`execM pc d` executes the decoded instruction `d` (`Manual/Decode.lean`), which starts at `pc`,
in the model's monad `SailM`, reading and writing the model's registers as the model's own
handlers do: `ctrs` for the fault checks, `zmms` for the vector registers, `rgfi`/`write_rgfi`
for the general registers and `rip`. It touches nothing else (no memory: every intercepted
form has register operands only).

**Faults** (a fault is a `sailThrow`, as in the model, so the step returns `none`). For a
register operand the SDM's exception classes reduce to #UD and #NM:
* legacy SSE, SDM Vol. 2 Table 2-21 ("Type 4 Class Exception Conditions", the class every legacy
  page of this stage cites): #UD if CR0.EM = 1, if CR4.OSFXSR = 0, if the CPUID feature flag is 0
  (or a LOCK prefix, which no intercepted pattern has); #NM if CR0.TS = 1;
* VEX and EVEX: #NM if CR0.TS = 1; #UD if the CPUID feature flag is 0; #UD if CR4.OSXSAVE
  (bit 18 of `ctrs[4]`) = 0; #UD if XCR0 (`ctrs[16]`: ACL2 x86isa's `*XCR0*` = 16,
  `portcullis/sharp-dot-defuns.lisp`) does not enable the state the instruction needs
  (`xcr0Need`). VEX: the Type 4/5/7 tables of SDM Vol. 2A §2.5 (§2.5.4, §2.5.5, §2.5.7: Tables
  2-21, 2-22, 2-24) list "#UD If XCR0[2:1] ≠ '11b'. If CR4.OSXSAVE[bit 18]=0." (so the VEX mask
  is bits 2:1, 0x06; Table 2-39's "xxxxx111b" for VEX also names bit 0, which is architecturally
  always 1, so the two agree on every reachable XCR0); EVEX: the E1/E4/E9NF tables of §2.8 list
  "#UD If CR4.OSXSAVE[bit 18]=0. If ... State requirement, Table 2-39 not met", and Table 2-39 of
  §2.7.11.1 ("OS XSAVE Enabling Requirements of Instruction Categories", SDM rev. 093) requires
  XCR0[7:0] = 111xx111b for EVEX at every vector length. The reserved-field and prefix #UD cases
  are never intercepted (`Manual/Decode.lean`). Under the pinned state (`userInitVal`: CR4.OSXSAVE
  = 1, XCR0 = 0x2E7) none of these fires (`faultM_user`, `Manual/Sim/Common.lean`); with
  CR4.OSXSAVE = 0 every VEX/EVEX form faults (`faultM_osxsave0`). This closes issue I-131.
The CPUID test uses the model's `feature_flags_fn`, which is 1 for every feature (the model's
assumption that the processor has every feature, DESIGN §3.8).

**Writes of the vector registers.** Legacy SSE replaces bits 127:0 and keeps bits 511:128
("Bits (MAXVL-1:128) of the corresponding YMM destination register remain unchanged" on each
legacy page); VEX and EVEX clear every bit above the operation's width (`DEST[MAXVL-1:VL] := 0`
on each page; MAXVL = 512 on this processor).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Manual

/-- Zmm register `r` of the model's register file. -/
def zmmAt (Z : Vector (BitVec 512) 32) (r : BitVec 5) : BitVec 512 := Z[r.toNat]'r.isLt

/-- Write a legacy SSE result: bits 127:0 replaced, bits 511:128 kept. -/
def setLegacy (Z : Vector (BitVec 512) 32) (r : BitVec 5) (v : BitVec 128) :
    Vector (BitVec 512) 32 :=
  Z.set r.toNat ((zmmAt Z r).extractLsb' 128 384 ++ v) r.isLt

/-- Write a VEX/EVEX result of `n ≤ 512` bits: bits 511:n cleared. -/
def setZero {n : Nat} (Z : Vector (BitVec 512) 32) (r : BitVec 5) (v : BitVec n) :
    Vector (BitVec 512) 32 :=
  Z.set r.toNat (v.setWidth 512) r.isLt

/-- The CPUID feature flags the SDM's opcode tables list for `d` (column "CPUID Feature Flag"),
in the model's spelling. -/
def features (d : MDec) : List String :=
  match d.op with
  | .pshufb | .palignr => [":SSSE3"]
  | .pblendw => [":SSE4.1"]
  | .sha256rnds2 | .sha256msg1 | .sha256msg2 => [":SHA"]
  | .vmovToXmm _ | .vmovFromXmm _ | .vmovqXmm => [":AVX"]
  | .vpsrld =>
    if d.enc = .evex then (if d.KL = 16 then [":AVX512F"] else [":AVX512VL", ":AVX512F"])
    else if d.KL = 8 then [":AVX2"] else [":AVX"]
  | .vmovdqu32 _ | .vmovdqa32 _ | .vprord | .vpternlogd =>
    if d.KL = 16 then [":AVX512F"] else [":AVX512VL", ":AVX512F"]

/-- The XCR0 bits the SDM requires set for `d` (module docstring): none for legacy SSE, bits 2:1
(SSE, AVX) for VEX, bits 7:5 and 2:0 (x87, SSE, AVX, opmask, ZMM_Hi256, Hi16_ZMM) for EVEX. -/
def xcr0Need (d : MDec) : BitVec 64 :=
  match d.enc with
  | .legacy => 0
  | .vex => 0x06
  | .evex => 0xE7

/-- The faults of an intercepted register-operand instruction (module docstring). -/
def faultM (d : MDec) (cr0 cr4 xcr0 : BitVec 64) : Bool :=
  -- #NM: CR0.TS (bit 3)
  cr0.getLsbD 3 ||
  -- #UD (legacy SSE only): CR0.EM (bit 2) = 1 or CR4.OSFXSR (bit 9) = 0
  (d.enc = .legacy && (cr0.getLsbD 2 || !cr4.getLsbD 9)) ||
  -- #UD (VEX/EVEX only): CR4.OSXSAVE (bit 18) = 0 or XCR0 lacks a required state component
  (d.enc != .legacy && (!cr4.getLsbD 18 || xcr0 &&& xcr0Need d != xcr0Need d)) ||
  -- #UD: CPUID feature flag 0
  feature_flags_fn (features d) == 0

/-- The data operation of `d` on the vector register file `Z` (general registers are handled
in `execM`). `KL` is 4, 8 or 16 for VEX/EVEX (`decodeM`). -/
def vecResult (d : MDec) (Z : Vector (BitVec 512) 32) : Vector (BitVec 512) 32 :=
  let low128 (r : BitVec 5) : BitVec 128 := (zmmAt Z r).extractLsb' 0 128
  let lowKL (r : BitVec 5) : BitVec (32 * d.KL) := (zmmAt Z r).extractLsb' 0 (32 * d.KL)
  match d.op with
  -- PSHUFB xmm1, xmm2: DEST = xmm1 (reg), SRC = xmm2 (r/m)
  | .pshufb => setLegacy Z d.reg (pshufb128 (low128 d.reg) (low128 d.rm))
  -- PALIGNR xmm1, xmm2, imm8: DEST = xmm1, SRC = xmm2
  | .palignr => setLegacy Z d.reg (palignr128 (low128 d.reg) (low128 d.rm) d.imm)
  -- PBLENDW xmm1, xmm2, imm8: DEST = xmm1, SRC = xmm2
  | .pblendw => setLegacy Z d.reg (pblendw128 (low128 d.reg) (low128 d.rm) d.imm)
  -- SHA256RNDS2 xmm1, xmm2, <XMM0>: SRC1 = xmm1, SRC2 = xmm2
  | .sha256rnds2 => setLegacy Z d.reg (sha256rnds2 (low128 d.reg) (low128 d.rm) (low128 0))
  -- SHA256MSG1/2 xmm1, xmm2: SRC1 = xmm1, SRC2 = xmm2
  | .sha256msg1 => setLegacy Z d.reg (sha256msg1 (low128 d.reg) (low128 d.rm))
  | .sha256msg2 => setLegacy Z d.reg (sha256msg2 (low128 d.reg) (low128 d.rm))
  -- VMOVQ (VEX.128.F3.0F 7E) With XMM Register Source and Destination:
  --   DEST[63:0] := SRC[63:0]; DEST[MAXVL-1:64] := 0
  -- VMOVQ (VEX.128.66.0F D6) With XMM Register Source and Destination:
  --   DEST[63:0] := SRC[63:0]; DEST[MAXVL-1:64] := 0
  -- (for D6 `decodeM` stores the destination ModRM.r/m in `reg`, the source ModRM.reg in `rm`)
  | .vmovqXmm => setZero Z d.reg ((zmmAt Z d.rm).extractLsb' 0 64)
  -- VPSRLD xmm1/ymm1/zmm1 (vvvv), xmm2/ymm2/zmm2 (r/m), imm8 (`psrldImm`); DEST[MAXVL-1:VL] := 0
  | .vpsrld => setZero Z d.vvvv (psrldImm d.KL (lowKL d.rm) d.imm)
  -- VMOVDQU32/VMOVDQA32 (EVEX Encoded Versions, Register-Copy Form), no writemask:
  --   FOR j := 0 TO KL-1: i := j * 32; DEST[i+31:i] := SRC[i+31:i]; DEST[MAXVL-1:VL] := 0
  --   6F: DEST = ModRM.reg, SRC = ModRM.r/m; 7F: DEST = ModRM.r/m, SRC = ModRM.reg
  | .vmovdqu32 false | .vmovdqa32 false => setZero Z d.reg (lowKL d.rm)
  | .vmovdqu32 true | .vmovdqa32 true => setZero Z d.rm (lowKL d.reg)
  -- VPRORD xmm1 (vvvv), xmm2 (r/m), imm8 (`prordImm`); DEST[MAXVL-1:VL] := 0
  | .vprord => setZero Z d.vvvv (prordImm d.KL (lowKL d.rm) d.imm)
  -- VPTERNLOGD xmm1 (reg, DEST), xmm2 (vvvv, SRC1), xmm3 (r/m, SRC2), imm8; DEST[MAXVL-1:VL] := 0
  | .vpternlogd => setZero Z d.reg (pternlogd d.KL (lowKL d.reg) (lowKL d.vvvv) (lowKL d.rm) d.imm)
  -- general-register forms: `execM`
  | .vmovToXmm _ | .vmovFromXmm _ => Z

variable [SailChoice]

/-- Execute the intercepted instruction `d` that starts at `pc`: the fault checks, the data
operation, then `rip := pc + length`. -/
def execM (pc : BitVec 64) (d : MDec) : SailM Unit := do
  let cr ← readReg Register.ctrs
  if faultM d cr[0] cr[4] cr[16] then x86_fault "(:ud/:nm, manual semantics)" else pure ()
  match d.op with
  -- VMOVD (VEX-Encoded Version when Destination is an XMM Register):
  --   DEST[31:0] := SRC[31:0]; DEST[MAXVL-1:32] := 0
  -- VMOVQ (VEX-Encoded Version When Destination is an XMM Register):
  --   DEST[63:0] := SRC[63:0]; DEST[MAXVL-1:64] := 0
  | .vmovToXmm w64 => do
    let src ← rgfi (d.rm.setWidth 4).toNatInt
    let Z ← readReg Register.zmms
    if w64 then writeReg Register.zmms (setZero Z d.reg src)
    else writeReg Register.zmms (setZero Z d.reg (src.extractLsb' 0 32))
  -- MOVD (When Source Operand is an MMX Technology or XMM Register): DEST := SRC[31:0];
  -- MOVQ (When Destination Operand is r/m64): DEST[63:0] := SRC[63:0];
  -- A 32-bit general-register destination is zero-extended to 64 bits (SDM Vol. 1 §3.4.1.1).
  | .vmovFromXmm w64 => do
    let Z ← readReg Register.zmms
    let v := (zmmAt Z d.reg).extractLsb' 0 64
    write_rgfi (d.rm.setWidth 4).toNatInt
      (if w64 then v else (v.extractLsb' 0 32).setWidth 64)
  | _ => do
    let Z ← readReg Register.zmms
    writeReg Register.zmms (vecResult d Z)
  writeReg Register.rip (pc + BitVec.ofNat 64 d.len)

end KrakenRefinement.Manual
