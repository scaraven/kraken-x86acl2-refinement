import KrakenRefinement.Sim.Forms.Vex.Padd
import KrakenRefinement.Sim.Forms.MemSrc.Mulx
import KrakenRefinement.Model.Forms.MemSrc.Vpaddd

/-!
# Stage S5 (`MemSrc`): `vpaddd xmm/ymm, xmm/ymm, [m]` (C-3 with a memory second source)

`vpaddd dst, src1, [b + e]` or `[b + x*s + e]` (address size 64), `VEX.66.0F FE /r` at VEX.L = 0
(xmm, 16 bytes read) and 1 (ymm, 32 bytes), `dst` in ModRM.reg, `src1` in VEX.vvvv, under
`Enc.encX` (`avxForms`' `.mem` arm). Kraken (`Sem:1062-1065`) loads the memory operand without an
alignment check (`loadAvx … false`), reads `src1` and writes `setAvx dst (packedBinOp 32 (· + ·)
src1 mem)`, clearing the bits from 128 (256) up; the model's `x86_vpaddb_vpaddw_vpaddd_vpaddq_vex`
(`vpaddd_rm_run`) reads the same bytes (`inst_ac? = false`), adds lane-wise with `simd_add_spec`
(`simd_add_spec_packed`, E14) and writes register type 2 (3), the same bits.

`VpadddMX`, `VpadddMY`, their simulations and the batch `S_vpadddMem` (in `S_C`,
`KrakenRefinement/Ext/SetX.lean`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Vex
open KrakenRefinement.Model.Simd KrakenRefinement.Model.MemSrc
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse KrakenRefinement.Sim.Vex

namespace KrakenRefinement.Sim.MemSrc

/-- `vpaddd xmm a, xmm v, [b + ix + e]` (address size 64). -/
def VpadddMX (i : Instr) : Prop :=
  ∃ (a v : RegMm) (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr),
    i = .avx .W64 .W128 (.vpaddd (.avx (.xmm a)) (.avx (.xmm v)) (memV b ix e))

/-- `vpaddd ymm a, ymm v, [b + ix + e]` (address size 64). -/
def VpadddMY (i : Instr) : Prop :=
  ∃ (a v : RegMm) (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr),
    i = .avx .W64 .W256 (.vpaddd (.avx (.ymm a)) (.avx (.ymm v)) (memV b ix e))

/-- The batch of `vpaddd` with a memory second source (stage S5, group C). -/
def S_vpadddMem (i : Instr) : Prop := VpadddMX i ∨ VpadddMY i

/-! ## Encoding -/

/-- The bytes of `vpaddd a, v, [b + ix + e]` at one width (VEX.L = `l`). -/
theorem encX_vpadddMem {w : AvxWidth} {l : Bool} (hl : Enc.vexL w = some l)
    (ctor : RegMm → AvxReg w)
    (hnum : ∀ r n, Enc.vecNum (ctor r) = some n → n = Enc.mmNum r ∧ n < 16)
    {L : Labels} {c : EncCtx Enc.encX.Hint} {a v : RegMm} {b : Reg64} {ix : Option AddrIndex}
    {e : ConstExpr} {bs : List UInt8}
    (he : Enc.encX.encode L c
      (.avx .W64 w (.vpaddd (.avx (ctor a)) (.avx (ctor v)) (memV b ix e))) = some bs) :
    Enc.mmNum a < 16 ∧ Enc.mmNum v < 16 ∧ IxOk ix ∧
      AShape L c.addr (Enc.vexPrefix c.hint.2.vex3 (decide (8 ≤ Enc.mmNum a)) (ixX ix)
        (decide (8 ≤ Enc.regNum b)) 1 false (Enc.mmNum v) l 1 ++ [0xfe]) (Enc.mmNum a) b ix e
        [] bs := by
  have he' := encX_avx he
  cases hv : Enc.vecNum (ctor v) with
  | none => simp [Enc.avxForms, hv] at he'
  | some nv =>
    cases ha : Enc.vecNum (ctor a) with
    | none => simp [Enc.avxForms, hv, ha, hl] at he'
    | some na =>
      obtain ⟨rfl, ha'⟩ := hnum a na ha
      obtain ⟨rfl, hv'⟩ := hnum v nv hv
      simp only [Enc.avxForms, hv, ha, hl, Option.bind_eq_bind, Option.bind_some] at he'
      exact ⟨ha', hv', enc_vexMemG he'⟩

/-! ## Kraken side -/

section Kraken
variable [Host] (k : Nat) (a v : RegMm) (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr)
  (dat : MachineData) (P : MachineState → Prop)

theorem vpadddMX_eff :
    (instrEffect k (.avx .W64 .W128 (.vpaddd (.avx (.xmm a)) (.avx (.xmm v)) (memV b ix e)))
      dat).All P ↔
    (dat.loadAvx (krAddrIx dat.regs b ix e (rngOf k)) .W128 (fun m d' => .done ⟨{ d' with
        zmms := d'.zmms.set512 a ((BitVec.packedBinOp 32 (· + ·) ((d'.zmms.get512 v).take 128)
          m).zeroExtend 512) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) false).All P :=
  Iff.rfl

theorem vpadddMY_eff :
    (instrEffect k (.avx .W64 .W256 (.vpaddd (.avx (.ymm a)) (.avx (.ymm v)) (memV b ix e)))
      dat).All P ↔
    (dat.loadAvx (krAddrIx dat.regs b ix e (rngOf k)) .W256 (fun m d' => .done ⟨{ d' with
        zmms := d'.zmms.set512 a ((BitVec.packedBinOp 32 (· + ·) ((d'.zmms.get512 v).take 256)
          m).zeroExtend 512) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) false).All P :=
  Iff.rfl

end Kraken

/-! ## Model side -/

theorem vecAddM_zmmVec [SailChoice] (σ : XState) (z : RegZmms) (a v : RegMm)
    (ha : Enc.mmNum a < 16) (hv : Enc.mmNum v < 16) {B : Nat} (m : BitVec B) (x : BitVec 64) :
    vecAddM σ (zmmVec z) (BitVec.ofNat 4 (Enc.mmNum a)) (BitVec.ofNat 4 (Enc.mmNum v)) m x =
      { σ with regs := (σ.regs.insert .zmms (zmmVec (z.set512 a ((BitVec.packedBinOp 32 (· + ·)
        ((z.get512 v).take B) m).zeroExtend 512)))).insert .rip x } := by
  have ea : (BitVec.ofNat 4 (Enc.mmNum a)).toNat = mmIdx a := by
    rw [mmIdx_eq, BitVec.toNat_ofNat]; omega
  have ev : (BitVec.ofNat 4 (Enc.mmNum v)).toNat = mmIdx v := by
    rw [mmIdx_eq, BitVec.toNat_ofNat]; omega
  simp only [vecAddM, zmmVec_set512, ← getElem_zmmVec, take_eq_setWidth, ea, ev,
    Sail.BitVec.zeroExtend]

/-- Fetch, VEX decode (map `0F`, pp = 1), dispatch and the exception check of
`vpaddd a, v, [b + ix + e]`, up to the handler, with the operand's effective address. -/
theorem vpadddMem_front [SailChoice] {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {L : Labels} {ad : Int64} {vex3 l : Bool} {a v : Nat}
    {b : Reg64} {ix : Option AddrIndex} {e : ConstExpr} {bs : List UInt8} (ha : a < 16)
    (hv : v < 16) (hok : IxOk ix)
    (hsh : AShape L ad (Enc.vexPrefix vex3 (decide (8 ≤ a)) (ixX ix)
      (decide (8 ≤ Enc.regNum b)) 1 false v l 1 ++ [0xfe]) a b ix e [] bs)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) {kr : Reg64s}
    (hregs : ∀ q, gprGet? σ.regs q = some (kr.get64 q)) :
    ∃ (M n : Nat) (pf : BitVec 52) (vp : BitVec 24) (d : VexDec) (modrm sb : BitVec 8),
      n ≤ 4 ∧ M + n = bs.length ∧ M + n ≤ 15 ∧
      _get_prefixes_adr pf = 0 ∧ _get_prefixes_seg pf = 0 ∧ d.Holds vp ∧ d.l = vbit l ∧
      vex_vvvv_reg_index .Mode_64bit d.vvvv = BitVec.ofNat 4 v ∧
      reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2 = BitVec.ofNat 4 a ∧
      _get_modr_m_mod modrm ≠ 3#2 ∧
      (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 M).setWidth 48)
        (bits_of_int d.rex 8) (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sb 0#3).run σ =
        .ok (@krAddrIx L kr b ix e ⟨ad, ad + Int64.ofNat bs.length⟩, (n : Int)) σ ∧
      (x86_fetch_decode_execute ()).run σ =
        (x86_vpaddb_vpaddw_vpaddd_vpaddq_vex .Mode_64bit (pc.setWidth 48)
          ((pc + BitVec.ofNat 64 M).setWidth 48) pf 0#8 vp 0xFE#8 modrm sb).run σ := by
  obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh
  have hPl : (Enc.vexPrefix vex3 (decide (8 ≤ a)) (ixX ix) (decide (8 ≤ Enc.regNum b)) 1 false
      v l 1 ++ [0xfe]).length ≤ 4 := by
    rw [vexPrefix_eq]; split <;> simp
  have hbl : (Enc.vexPrefix vex3 (decide (8 ≤ a)) (ixX ix) (decide (8 ≤ Enc.regNum b)) 1 false
      v l 1 ++ [0xfe]).length ≤ bs.length := by
    rw [ht]; simp
  obtain ⟨pf, vp, d, hadr, hseg, hlck, hd, hdo, hdec⟩ := decode_vex_m h hrip (.inl rfl)
    hv (by decide : 1 < 4) ⟨t, by rw [ht]⟩ hb (fun j hj => hc j (by omega)) (by decide)
  obtain ⟨-, hR2, hX1, hB0⟩ := rex_bits d
  have hB : logbitp_bits 0 (bits_of_int d.rex 8) = decide (8 ≤ Enc.regNum b) := by
    rw [hB0, hdo.b, vbit_not_beq]
  have hX : logbitp_bits 1 (bits_of_int d.rex 8) = ixX ix := by
    rw [hX1, hdo.x, vbit_not_beq]
  obtain ⟨md, sN, n, sb, -, hn, hmbm, hsib, hmod3, -, hregf, hl, hea⟩ :=
    operand_ix h hrip hsh hb hc (bits_of_int d.rex 8) hB hX hok hregs
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  simp only [List.length_nil, Nat.add_zero] at hl
  have hfde := hdec sN (fun j hj => hc j (by omega)) hmbm hsib
  have hpp : d.pp = 1#2 := by rw [hdo.pp]
  rw [ite_eq_left_of_eq_true _ _ (eq_self 1), show (0xfe : UInt8).toBitVec = 0xFE#8 from rfl,
    dispatch_vpaddd _ _ _ _ _ _ _ _ hd hpp, run_bind,
    Model.Sse.chk_exc_legacy_run h _ (by decide) _ hlck] at hfde
  refine ⟨_, n, pf, vp, d, _, sb, hn, hl.symm, by omega, hadr, hseg, hd, hdo.l,
    by rw [hdo.vvvv, vvvv_index _ hv], ?_, hmod3, hea _ rfl, hfde⟩
  rw [hregf]
  exact regIdx_vec _ ha (by
    rw [show BitVec.toNatInt (2#2) = 2 from rfl, hR2, hdo.r, vbit_not_beq])

/-! ## Simulations -/

/-- The simulation of `vpaddd xmm a, xmm v, [b + ix + e]`. -/
theorem instrSim_vpadddMX : InstrSimFor Enc.encX VpadddMX := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨a, v, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨ha, hv, hok, hsh⟩ := encX_vpadddMem rfl AvxReg.xmm (fun _ _ => vecNum_xmm) hbs
  rw [vpadddMX_eff] at hstep
  obtain ⟨-, bs1, hl1, hstep⟩ := loadAvx_all hstep
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]] at hl1
  rw [← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hz := hR.regs.2
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨M, n, pf, vp, d, modrm, sb, hn, hMn, hM15, hadr, hseg, hd, hdl, hvv, hregi, hmod3,
    hea, hfde⟩ := vpadddMem_front hm hrip ha hv hok hsh hbytes hcan hR.regs.1
  have e16 : (if d.l = 1#1 then 32 else 16 : Nat) = 16 := by rw [hdl]; decide
  have hrun := vpaddd_rm_run (rex := 0#8) hm M n hn hM15 (fun j hj => hcan j (by omega)) hadr
    hseg hd
    (B := 128) (.inl ⟨hdl, rfl⟩) hmod3 hea (fun seg hs => by
      rw [e16]
      exact Sse.rme_size16_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs ":R" _)
    (fun _ => by rw [zeroExtend_toNat _ 256 (by decide)]; exact BitVec.isLt _) hz
  rw [hregi, hvv, setWidth_zeroExtend_128, rbAccN_ofBytes, vecAddM_zmmVec σ _ a v ha hv,
    hMn] at hrun
  exact sim_zmm_rip hR (hfde.trans hrun) hQ rfl rfl rfl rfl rfl
    (by rw [hpc]; generalize bs.length = L; simp) hC.1

/-- The simulation of `vpaddd ymm a, ymm v, [b + ix + e]`. -/
theorem instrSim_vpadddMY : InstrSimFor Enc.encX VpadddMY := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨a, v, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨ha, hv, hok, hsh⟩ := encX_vpadddMem rfl AvxReg.ymm (fun _ _ => vecNum_ymm) hbs
  rw [vpadddMY_eff] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := loadAvx_all256 hstep
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]] at hl1
  rw [← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hz := hR.regs.2
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨M, n, pf, vp, d, modrm, sb, hn, hMn, hM15, hadr, hseg, hd, hdl, hvv, hregi, hmod3,
    hea, hfde⟩ := vpadddMem_front hm hrip ha hv hok hsh hbytes hcan hR.regs.1
  have e32 : (if d.l = 1#1 then 32 else 16 : Nat) = 32 := by rw [hdl]; decide
  have hrun := vpaddd_rm_run (rex := 0#8) hm M n hn hM15 (fun j hj => hcan j (by omega)) hadr
    hseg hd
    (B := 256) (.inr ⟨hdl, rfl⟩) hmod3 hea (fun seg hs => by
      rw [e32]
      exact rme_size32_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs ":R" _)
    (fun h0 => by rw [hdl] at h0; exact absurd h0 (by decide)) hz
  rw [hregi, hvv, BitVec.setWidth_eq, rbAccN_ofBytes, vecAddM_zmmVec σ _ a v ha hv,
    hMn] at hrun
  exact sim_zmm_rip hR (hfde.trans hrun) hQ rfl rfl rfl rfl rfl
    (by rw [hpc]; generalize bs.length = L; simp) hC.1

/-- The batch's simulation. -/
theorem instrSim_vpadddMem : InstrSimFor Enc.encX S_vpadddMem := by
  intro _ _ hints k i s σ Q hk hS
  rcases hS with h | h
  · exact instrSim_vpadddMX hints k i s σ Q hk h
  · exact instrSim_vpadddMY hints k i s σ Q hk h

end KrakenRefinement.Sim.MemSrc
