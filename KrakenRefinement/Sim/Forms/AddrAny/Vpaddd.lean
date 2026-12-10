import KrakenRefinement.Sim.Forms.AddrAny.EncX
import KrakenRefinement.Sim.Forms.MemSrc.Vpaddd

/-!
# Stage S7: `vpaddd xmm/ymm, xmm/ymm, m` with any address-size-64 memory operand

`VpadddMXAny`, `VpadddMYAny`: S5's `VpadddMX`, `VpadddMY` (`Sim/Forms/MemSrc/Vpaddd.lean`) with
`[b + ix + e]` replaced by any `mA : AddrExpr`, by S5's scripts with `enc_vexMemAny`,
`operand_any`, `gshape_split`. No alignment check on either side.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Vex
open KrakenRefinement.Model.MemSrc
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse KrakenRefinement.Sim.Vex
open KrakenRefinement.Sim.MemSrc

namespace KrakenRefinement.Sim.AddrAny

/-- `vpaddd xmm a, xmm v, mA` (address size 64, any operand). -/
def VpadddMXAny (i : Instr) : Prop :=
  ∃ (a v : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W128 (.vpaddd (.avx (.xmm a)) (.avx (.xmm v)) (.mem mA))

/-- `vpaddd ymm a, ymm v, mA` (address size 64, any operand). -/
def VpadddMYAny (i : Instr) : Prop :=
  ∃ (a v : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W256 (.vpaddd (.avx (.ymm a)) (.avx (.ymm v)) (.mem mA))

/-! ## Encoding -/

/-- The bytes of `vpaddd a, v, mA` at one width (VEX.L = `l`). -/
theorem encX_vpadddMemAny {w : AvxWidth} {l : Bool} (hl : Enc.vexL w = some l)
    (ctor : RegMm → AvxReg w)
    (hnum : ∀ r n, Enc.vecNum (ctor r) = some n → n = Enc.mmNum r ∧ n < 16)
    {L : Labels} {c : EncCtx Enc.encX.Hint} {a v : RegMm} {mA : AddrExpr} {bs : List UInt8}
    (he : Enc.encX.encode L c
      (.avx .W64 w (.vpaddd (.avx (ctor a)) (.avx (ctor v)) (.mem mA))) = some bs) :
    Enc.mmNum a < 16 ∧ Enc.mmNum v < 16 ∧ AOk mA ∧
      GShape L c.addr (Enc.vexPrefix c.hint.2.vex3 (decide (8 ≤ Enc.mmNum a)) (ixX mA.idx)
        (baseB mA) 1 false (Enc.mmNum v) l 1 ++ [0xfe]) (Enc.mmNum a) mA [] bs := by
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
      exact ⟨ha', hv', enc_vexMemAny he'⟩

/-! ## Kraken side -/

section Kraken
variable [Host] (k : Nat) (a v : RegMm) (mA : AddrExpr)
  (dat : MachineData) (P : MachineState → Prop)

theorem vpadddMXAny_eff :
    (instrEffect k (.avx .W64 .W128 (.vpaddd (.avx (.xmm a)) (.avx (.xmm v)) (.mem mA)))
      dat).All P ↔
    (dat.loadAvx (krAddrAny dat.regs mA (rngOf k)) .W128 (fun m d' => .done ⟨{ d' with
        zmms := d'.zmms.set512 a ((BitVec.packedBinOp 32 (· + ·) ((d'.zmms.get512 v).take 128)
          m).zeroExtend 512) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) false).All P :=
  Iff.rfl

theorem vpadddMYAny_eff :
    (instrEffect k (.avx .W64 .W256 (.vpaddd (.avx (.ymm a)) (.avx (.ymm v)) (.mem mA)))
      dat).All P ↔
    (dat.loadAvx (krAddrAny dat.regs mA (rngOf k)) .W256 (fun m d' => .done ⟨{ d' with
        zmms := d'.zmms.set512 a ((BitVec.packedBinOp 32 (· + ·) ((d'.zmms.get512 v).take 256)
          m).zeroExtend 512) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) false).All P :=
  Iff.rfl

end Kraken

/-! ## Model side -/

/-- Fetch, VEX decode (map `0F`, pp = 1), dispatch and the exception check of
`vpaddd a, v, mA`, up to the handler, with the operand's effective address. -/
theorem vpadddMem_frontAny [SailChoice] {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {L : Labels} {ad : Int64} {vex3 l : Bool} {a v : Nat}
    {A : AddrExpr} {bs : List UInt8} (ha : a < 16)
    (hv : v < 16) (hok : AOk A)
    (hsh : GShape L ad (Enc.vexPrefix vex3 (decide (8 ≤ a)) (ixX A.idx)
      (baseB A) 1 false v l 1 ++ [0xfe]) a A [] bs) (hpa : ad.toBitVec = pc)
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
        .ok (@krAddrAny L kr A ⟨ad, ad + Int64.ofNat bs.length⟩, (n : Int)) σ ∧
      (x86_fetch_decode_execute ()).run σ =
        (x86_vpaddb_vpaddw_vpaddd_vpaddq_vex .Mode_64bit (pc.setWidth 48)
          ((pc + BitVec.ofNat 64 M).setWidth 48) pf 0#8 vp 0xFE#8 modrm sb).run σ := by
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hPl : (Enc.vexPrefix vex3 (decide (8 ≤ a)) (ixX A.idx) (baseB A) 1 false
      v l 1 ++ [0xfe]).length ≤ 4 := by
    rw [vexPrefix_eq]; split <;> simp
  have hbl : (Enc.vexPrefix vex3 (decide (8 ≤ a)) (ixX A.idx) (baseB A) 1 false
      v l 1 ++ [0xfe]).length ≤ bs.length := by
    rw [ht]; simp
  obtain ⟨pf, vp, d, hadr, hseg, hlck, hd, hdo, hdec⟩ := decode_vex_m h hrip (.inl rfl)
    hv (by decide : 1 < 4) ⟨t, by rw [ht]⟩ hb (fun j hj => hc j (by omega)) (by decide)
  obtain ⟨-, hR2, hX1, hB0⟩ := rex_bits d
  have hB : logbitp_bits 0 (bits_of_int d.rex 8) = baseB A := by
    rw [hB0, hdo.b, vbit_not_beq]
  have hX : logbitp_bits 1 (bits_of_int d.rex 8) = ixX A.idx := by
    rw [hX1, hdo.x, vbit_not_beq]
  obtain ⟨md, sN, n, sb, -, hn, hmbm, hsib, hmod3, hregf, hl, hea⟩ :=
    operand_any h hrip hpa hsh hb hc (bits_of_int d.rex 8) hB hX hok hregs
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  simp only [List.length_nil, Nat.add_zero] at hl
  have hfde := hdec sN (fun j hj => hc j (by omega)) hmbm hsib
  have hpp : d.pp = 1#2 := by rw [hdo.pp]
  rw [ite_eq_left_of_eq_true _ _ (eq_self 1), show (0xfe : UInt8).toBitVec = 0xFE#8 from rfl,
    dispatch_vpaddd _ _ _ _ _ _ _ _ hd hpp, run_bind,
    Model.Sse.chk_exc_legacy_run h _ (by decide) _ hlck] at hfde
  refine ⟨_, n, pf, vp, d, _, sb, hn, hl.symm, by omega, hadr, hseg, hd, hdo.l,
    by rw [hdo.vvvv, vvvv_index _ hv], ?_, hmod3, hea _ 0#3 rfl rfl, hfde⟩
  rw [hregf]
  exact regIdx_vec _ ha (by
    rw [show BitVec.toNatInt (2#2) = 2 from rfl, hR2, hdo.r, vbit_not_beq])

/-! ## Simulations -/

/-- The simulation of `vpaddd xmm a, xmm v, mA`. -/
theorem instrSim_vpadddMXAny : InstrSimFor Enc.encX VpadddMXAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨a, v, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨ha, hv, hok, hsh⟩ := encX_vpadddMemAny rfl AvxReg.xmm (fun _ _ => vecNum_xmm) hbs
  rw [vpadddMXAny_eff] at hstep
  obtain ⟨-, bs1, hl1, hstep⟩ := loadAvx_all hstep
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]] at hl1
  rw [← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hz := hR.regs.2
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨M, n, pf, vp, d, modrm, sb, hn, hMn, hM15, hadr, hseg, hd, hdl, hvv, hregi, hmod3,
    hea, hfde⟩ := vpadddMem_frontAny hm hrip ha hv hok hsh (by rw [hpc]; rfl) hbytes hcan hR.regs.1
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

/-- The simulation of `vpaddd ymm a, ymm v, mA`. -/
theorem instrSim_vpadddMYAny : InstrSimFor Enc.encX VpadddMYAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨a, v, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨ha, hv, hok, hsh⟩ := encX_vpadddMemAny rfl AvxReg.ymm (fun _ _ => vecNum_ymm) hbs
  rw [vpadddMYAny_eff] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := loadAvx_all256 hstep
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]] at hl1
  rw [← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hz := hR.regs.2
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨M, n, pf, vp, d, modrm, sb, hn, hMn, hM15, hadr, hseg, hd, hdl, hvv, hregi, hmod3,
    hea, hfde⟩ := vpadddMem_frontAny hm hrip ha hv hok hsh (by rw [hpc]; rfl) hbytes hcan hR.regs.1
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

end KrakenRefinement.Sim.AddrAny
