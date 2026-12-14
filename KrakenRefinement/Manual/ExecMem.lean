import KrakenRefinement.Manual.Exec
import KrakenRefinement.Manual.DecodeMem
import KrakenRefinement.Statement.Defs

/-!
# Stage P3: the manual handlers of the memory forms, on the model's state

`execMemM pc m` executes the decoded memory form `m` (`Manual/DecodeMem.lean`), which starts at
`pc`, in the model's monad, through the model's own accessors wherever one exists:

1. the #UD/#NM checks of the register forms, `faultM` (`Manual/Exec.lean`): the SDM's exception
   tables (Vol. 2A Table 2-21, Type 4, for the legacy pages; Table 2-22, Type 5, for
   `VMOVD`/`VMOVQ`; the Type E1 and E4.nb tables of §2.8 for `VMOVDQA32`/`VMOVDQU32`) list the
   same #UD and #NM conditions for a memory operand;
2. the effective address and the displacement length: the model's `x86_effective_addr` in 64-bit
   mode without an address-size override (`p4 = false`), on the ModRM and SIB bytes and the
   displacement at `pc + M`; for a `rip`-relative operand the model adds the displacement to the
   end of the instruction, `pc + M + 4 + immLen`; for the EVEX forms with ModRM.mod = 01 the
   8-bit displacement is scaled (`disp8*N`, `evexEA` below);
3. the instruction length `M + disp + immLen`: #GP if above 15 (SDM Vol. 2A §2.3.11), #GP if the
   next `rip` is not canonical (the check `interceptM` makes for the register forms); the
   immediate byte, if any, is fetched after the displacement with the model's `rme08`;
4. the default segment: the model's `select_segment_register` with no prefix (DS, or SS for an
   `rsp`/`rbp` base; in 64-bit mode both have base 0, and the model's `ea_to_la` applies only the
   canonical check);
5. the access, with the model's `load_bytes_from_ea` / `store_bytes_to_ea` (`ea_to_la`, the
   alignment check, then `rb`/`wb`, which fault on a non-canonical byte address or a missing
   byte):
   * legacy SSE `m128`: alignment checked (`check_alignment? = true`, 16 bytes): Table 2-21,
     "#GP(0) ... If a memory operand is not aligned on a 16-byte boundary" (the legacy SSE
     version; `SHA256*` cite the same class, see issue I-130 for this CPU);
   * `VMOVDQA32` (stage P3, pass 2) `m128`/`m256`/`m512`: alignment checked to the access size
     (`check_alignment? = true`, 16, 32 or 64 bytes; the model's `address_aligned_p` masks the
     address with `nbytes - 1`): the page's "EVEX-encoded instruction, see Exceptions Type E1"
     (SDM Vol. 2A §2.8), #GP(0) "EVEX.512 encoded instruction, if memory operand is not aligned
     at 64-byte boundary", likewise at 32 (EVEX.256) and 16 (EVEX.128) bytes;
   * `VMOVDQU32` (stage P3, pass 2): no alignment requirement, `check_alignment?` the model's
     `alignment_checking_enabled_p` as for `VMOVD`/`VMOVQ` below (the #AC(0) row of the page's
     Type E4.nb class);
   * `VMOVD`/`VMOVQ` `m32`/`m64`: no alignment requirement; #AC(0) "If alignment checking is
     enabled and an unaligned memory reference is made while the current privilege level is 3"
     (Table 2-22): `check_alignment?` is the model's `alignment_checking_enabled_p` (CR0.AM,
     rflags.AC, CPL 3), so the access faults exactly when the SDM's #AC applies;
6. the result (below) and `rip := pc + length`.

**Results** (the Operation sections, as for the register forms):
* legacy SSE: the SDM function of `Manual/Sdm.lean` with SRC (or SRC2) the 16 bytes at the
  address; bits 127:0 of the destination replaced, bits 511:128 kept (`setLegacy`);
* `VMOVD xmm1, m32`: `DEST[31:0] := SRC; DEST[MAXVL-1:32] := 0`; `VMOVQ xmm1, m64`:
  `DEST[63:0] := SRC; DEST[MAXVL-1:64] := 0` (`setZero`);
* `VMOVD m32, xmm1`: `DEST := SRC[31:0]`; `VMOVQ m64, xmm1`: `DEST := SRC[63:0]` (4 or 8
  little-endian bytes stored);
* `VMOVDQU32`/`VMOVDQA32` (EVEX encoded versions, no writemask; `KL` = 4, 8, 16, `VL` = 32·KL):
  load `DEST[VL-1:0] := SRC[VL-1:0]; DEST[MAXVL-1:VL] := 0` (`setZero`); store
  `DEST[VL-1:0] := SRC[VL-1:0]` (`4·KL` little-endian bytes).
* stage P3, pass 3, `VPRORD`/`VPSRLD` (`EVEX.66.0F.W0 72 /0 ib`, `/2 ib`; DEST = `vvvv`, SRC =
  the `4·KL` bytes at the address, no broadcast or writemask) and `VPTERNLOGD`
  (`EVEX.66.0F3A.W0 25 /r ib`; DEST = SRC1 = ModRM.reg, SRC2 = `vvvv`, SRC3 = the bytes): the
  functions of `Manual/Sdm.lean` the register forms use (`prordImm`, `psrldImm`, `pternlogd`),
  `DEST[MAXVL-1:VL] := 0` (`setZero`). No alignment requirement: the three pages cite Exceptions
  Type E4 (§2.8), whose only alignment row is #AC(0), so `check_alignment?` is the model's
  `alignment_checking_enabled_p` as for `VMOVDQU32`.

The model's accessors are typed in the Sail source for `nbytes ∈ {1, 2, 4, 6, 8, 10, 16}` (the
comment above `load_bytes_from_ea`); the Lean functions are total in `nbytes`, and the EVEX forms
call them with 32 and 64 as well, where they read and write `nbytes` bytes and check alignment to
`nbytes` exactly as for 16 (`Manual/Sim/ExecMemRun.lean` runs them).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Manual

/-- The legacy SSE result for a memory source `src` (16 bytes) and immediate `imm`: bits 127:0 of
`reg` replaced by the SDM operation, bits 511:128 kept. -/
def memOpResult (op : MOp) (Z : Vector (BitVec 512) 32) (reg : BitVec 5) (src : BitVec 128)
    (imm : BitVec 8) : Vector (BitVec 512) 32 :=
  let dst := (zmmAt Z reg).extractLsb' 0 128
  match op with
  -- PSHUFB xmm1, m128: DEST = xmm1, SRC = m128
  | .pshufb => setLegacy Z reg (pshufb128 dst src)
  -- PALIGNR xmm1, m128, imm8
  | .palignr => setLegacy Z reg (palignr128 dst src imm)
  -- PBLENDW xmm1, m128, imm8
  | .pblendw => setLegacy Z reg (pblendw128 dst src imm)
  -- SHA256RNDS2 xmm1, m128, <XMM0>: SRC1 = xmm1, SRC2 = m128
  | .sha256rnds2 => setLegacy Z reg (sha256rnds2 dst src ((zmmAt Z 0).extractLsb' 0 128))
  -- SHA256MSG1/2 xmm1, m128: SRC1 = xmm1, SRC2 = m128
  | .sha256msg1 => setLegacy Z reg (sha256msg1 dst src)
  | .sha256msg2 => setLegacy Z reg (sha256msg2 dst src)
  | _ => Z

variable [SailChoice]

/-- The effective address of an EVEX memory form from the model's address `ea`. The model's
`x86_effective_addr` adds the 8-bit displacement of ModRM.mod = 01 sign-extended but unscaled;
EVEX scales it (SDM Vol. 2A §2.7.5, "compressed displacement": the displacement is
`disp8·N`), and for the forms decoded here (full vector, no broadcast: Tuple Type Full Mem for
`VMOVDQU32`/`VMOVDQA32`, Full with EVEX.b = 0 for `VPRORD`, `VPSRLD` by an immediate and
`VPTERNLOGD`; §2.7.5, the tables "EVEX DISP8*N for Instructions Not Affected by Embedded
Broadcast" and "... Affected by Embedded Broadcast") N is the vector length in bytes, `4·KL`. So with
mod = 01 the displacement byte at `pc + M` is read (the model's `rme08`, as for the immediate) and
`(N - 1)·disp8` added; with any other mod the address is `ea`. -/
def evexEA (pc : BitVec 64) (m : MemDec) (ea : BitVec 64) : SailM (BitVec 64) :=
  if modOf m.modrm = 1 then do
    let d ← rme08 .Mode_64bit (Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 m.M).setWidth 48) 64)
      1 ":X"
    pure (ea + BitVec.ofNat 64 (4 * m.KL - 1) * d.signExtend 64)
  else pure ea

/-- Execute the intercepted memory form `m` that starts at `pc` (module docstring). -/
def execMemM (pc : BitVec 64) (m : MemDec) : SailM Unit := do
  let cr ← readReg Register.ctrs
  if faultM m.mdec cr[0] cr[4] cr[16] then x86_fault "(:ud/:nm, manual semantics)" else pure ()
  let (ea, n) ← x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 m.M).setWidth 48)
    m.rex (rmOf m.modrm) (modOf m.modrm) m.sib (BitVec.ofNat 3 m.immLen)
  let len := m.M + n.toNat + m.immLen
  if 15 < len then x86_fault "(:gp, instruction longer than 15 bytes)" else pure ()
  let next := pc + BitVec.ofNat 64 len
  if decide (Canonical next) then pure () else x86_fault "(:gp, non-canonical rip)"
  let imm ← if m.immLen = 1 then
      rme08 .Mode_64bit (Sail.BitVec.signExtend ((pc + BitVec.ofNat 64 (m.M + n.toNat)).setWidth 48)
        64) 1 ":X"
    else pure 0#8
  let seg ← select_segment_register .Mode_64bit 0#52 (modOf m.modrm) (rmOf m.modrm) m.sib
  let ac ← alignment_checking_enabled_p ()
  match m.op with
  | .pshufb | .palignr | .pblendw | .sha256rnds2 | .sha256msg1 | .sha256msg2 => do
    let v ← load_bytes_from_ea .Mode_64bit 8 16 ea none seg ":R" true false
    let Z ← readReg Register.zmms
    writeReg Register.zmms (memOpResult m.op Z m.reg v imm)
  | .vmovToXmm true => do
    let v ← load_bytes_from_ea .Mode_64bit 8 8 ea none seg ":R" ac false
    let Z ← readReg Register.zmms
    writeReg Register.zmms (setZero Z m.reg v)
  | .vmovToXmm false => do
    let v ← load_bytes_from_ea .Mode_64bit 8 4 ea none seg ":R" ac false
    let Z ← readReg Register.zmms
    writeReg Register.zmms (setZero Z m.reg v)
  | .vmovFromXmm true => do
    let Z ← readReg Register.zmms
    store_bytes_to_ea .Mode_64bit 8 8 ea none seg ((zmmAt Z m.reg).extractLsb' 0 64) ac false
  | .vmovFromXmm false => do
    let Z ← readReg Register.zmms
    store_bytes_to_ea .Mode_64bit 8 4 ea none seg ((zmmAt Z m.reg).extractLsb' 0 32) ac false
  | .vmovdqu32 false => do
    let ea ← evexEA pc m ea
    let v ← load_bytes_from_ea .Mode_64bit 8 (4 * m.KL) ea none seg ":R" ac false
    let Z ← readReg Register.zmms
    writeReg Register.zmms (setZero Z m.reg v)
  | .vmovdqa32 false => do
    let ea ← evexEA pc m ea
    let v ← load_bytes_from_ea .Mode_64bit 8 (4 * m.KL) ea none seg ":R" true false
    let Z ← readReg Register.zmms
    writeReg Register.zmms (setZero Z m.reg v)
  | .vmovdqu32 true => do
    let ea ← evexEA pc m ea
    let Z ← readReg Register.zmms
    store_bytes_to_ea .Mode_64bit 8 (4 * m.KL) ea none seg
      ((zmmAt Z m.reg).extractLsb' 0 (8 * (4 * m.KL))) ac false
  | .vmovdqa32 true => do
    let ea ← evexEA pc m ea
    let Z ← readReg Register.zmms
    store_bytes_to_ea .Mode_64bit 8 (4 * m.KL) ea none seg
      ((zmmAt Z m.reg).extractLsb' 0 (8 * (4 * m.KL))) true false
  -- stage P3, pass 3: no alignment requirement (Exceptions Type E4, #AC as for `VMOVDQU32`)
  | .vprord => do
    let ea ← evexEA pc m ea
    let v ← load_bytes_from_ea .Mode_64bit 8 (4 * m.KL) ea none seg ":R" ac false
    let Z ← readReg Register.zmms
    writeReg Register.zmms (setZero Z m.vvvv (prordImm m.KL (v.setWidth (32 * m.KL)) imm))
  | .vpsrld => do
    let ea ← evexEA pc m ea
    let v ← load_bytes_from_ea .Mode_64bit 8 (4 * m.KL) ea none seg ":R" ac false
    let Z ← readReg Register.zmms
    writeReg Register.zmms (setZero Z m.vvvv (psrldImm m.KL (v.setWidth (32 * m.KL)) imm))
  | .vpternlogd => do
    let ea ← evexEA pc m ea
    let v ← load_bytes_from_ea .Mode_64bit 8 (4 * m.KL) ea none seg ":R" ac false
    let Z ← readReg Register.zmms
    writeReg Register.zmms (setZero Z m.reg (pternlogd m.KL
      ((zmmAt Z m.reg).extractLsb' 0 (32 * m.KL)) ((zmmAt Z m.vvvv).extractLsb' 0 (32 * m.KL))
      (v.setWidth (32 * m.KL)) imm))
  | _ => x86_model_error "(manual semantics: no memory form)"
  writeReg Register.rip next

end KrakenRefinement.Manual
