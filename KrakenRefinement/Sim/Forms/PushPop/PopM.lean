import KrakenRefinement.Sim.Forms.PushPop.PushM
import KrakenRefinement.Model.Forms.PushPop.PopM

/-!
# Round 4 stage P1: `pop qword [m]` and `pop word [m]`, any address-size-64 operand

`PopM64Any`, `PopM16Any`: `pop` into a memory operand at W64 (`[REX] 8F /0`) and W16
(`66 [REX] 8F /0`), every operand `Enc.enc` encodes at address size 64. Kraken (`Sem:617`) loads
8 (or 2) bytes at the old `rsp`, sets `rsp := rsp + 8` (or `+ 2`), and only then computes the
destination address (`MachineData.set` reads the updated registers), so `pop [rsp + d]` writes at
the new `rsp` plus `d`, as the SDM requires and the CPU does (`test/hw/r4-P1`, `stk*` rows). The
model (`popm64_exec_run`, `popm16_exec_run`) recomputes the effective address after
`write_sptr`; `operand_any` is applied in both register states. Both the old stack slot and the
destination must lie in Kraken's data memory; the canonicity of the new `rsp`, which the model
checks, is `CanonSucc`'s rsp conjunct (Kraken's successor has `rsp + 8`, since a memory
destination cannot alias `rsp`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.PushPop
open KrakenRefinement.Model.NarrowMov KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.AddrAny
open KrakenRefinement.Sim.NarrowMov (bytesv_W16)

namespace KrakenRefinement.Sim.PushPop

/-- `pop qword [m]`, any operand at address size 64. -/
def PopM64Any (i : Instr) : Prop :=
  ∃ mA, i = .regular .W64 .W64 (.pop (.mem mA))

/-- `pop word [m]`, any operand at address size 64. -/
def PopM16Any (i : Instr) : Prop :=
  ∃ mA, i = .regular .W64 .W16 (.pop (.mem mA))

section Kraken
variable [Host] (k : Nat) (dat : MachineData) (P : MachineState → Prop)

theorem popM64Any_instrEffect (mA : AddrExpr) :
    (instrEffect k (.regular .W64 .W64 (.pop (.mem mA))) dat).All P ↔
    (dat.load (dat.regs.get64 .rsp) .W64
      (fun v d => ({ d with regs := d.regs.set64 .rsp (dat.regs.get64 .rsp + Width.W64.bytesv) }.store
        (krAddrAny (d.regs.set64 .rsp (dat.regs.get64 .rsp + Width.W64.bytesv)) mA
          ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) (w := .W64) v
        (fun d' => Effects.done ⟨d', Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)))).All P :=
  Iff.rfl

theorem popM16Any_instrEffect (mA : AddrExpr) :
    (instrEffect k (.regular .W64 .W16 (.pop (.mem mA))) dat).All P ↔
    (dat.load (dat.regs.get64 .rsp) .W16
      (fun v d => ({ d with regs := d.regs.set64 .rsp (dat.regs.get64 .rsp + Width.W16.bytesv) }.store
        (krAddrAny (d.regs.set64 .rsp (dat.regs.get64 .rsp + Width.W16.bytesv)) mA
          ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) (w := .W16) v
        (fun d' => Effects.done ⟨d', Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩)))).All P :=
  Iff.rfl

end Kraken

section Lemmas
variable [SailChoice]

/-- The register agreement after `rsp` is written on both sides. -/
theorem gprGet?_gprSet_agree {σ : XState} {kr : Reg64s} (h : ∀ q, gprGet? σ.regs q = some (kr.get64 q))
    (r : Reg64) (v : BitVec 64) (q : Reg64) :
    gprGet? (gprSet σ.regs r v) q = some ((kr.set64 r v).get64 q) := by
  by_cases hq : r = q
  · subst hq; rw [gprGet?_gprSet_self, get64_set64_self]
  · rw [gprGet?_gprSet_ne _ _ hq, get64_set64_ne _ _ hq]; exact h q

/-- Two `OpAtG` facts for the same bytes (in two register states with the same memory) decode the
same ModRM and SIB bytes: the second effective-address run, restated at the first decode. -/
theorem opAtG_same {σ σ' : XState} {pc : BitVec 64} {P : List UInt8}
    {rg rmv : Nat} {rx : BitVec 8} {T bs : List UInt8} {ea' : BitVec 64}
    (h' : OpAtG σ' pc P rg rmv rx T bs ea') (hmem : σ'.mem = σ.mem) {md s : Nat} {sb : BitVec 8}
    (hmb : σ.mem[memKey (pc + BitVec.ofNat 64 P.length)]? = some (Enc.modrm md rg rmv).toBitVec)
    (hsib : (s = 0 ∧ x86_decode_sib_p (Enc.modrm md rg rmv).toBitVec false = false ∧ sb = 0#8) ∨
      (s = 1 ∧ x86_decode_sib_p (Enc.modrm md rg rmv).toBitVec false = true ∧
        σ.mem[memKey (pc + BitVec.ofNat 64 (P.length + 1))]? = some sb)) :
    ∀ M (k : BitVec 3), M = P.length + 1 + s → k.toNat = T.length →
    ∃ m : Int, (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 M).setWidth 48)
      rx (_get_modr_m_r_m (Enc.modrm md rg rmv).toBitVec)
      (_get_modr_m_mod (Enc.modrm md rg rmv).toBitVec) sb k).run σ' = .ok (ea', m) σ' := by
  obtain ⟨md', s', n', sb', -, -, hmb', hsib', -, -, -, hea'⟩ := h'
  rw [hmem] at hmb' hsib'
  have hm : (Enc.modrm md rg rmv).toBitVec = (Enc.modrm md' rg rmv).toBitVec := by
    rw [hmb] at hmb'; exact Option.some.inj hmb'
  intro M k hM hk
  have hss : s' = s ∧ sb' = sb := by
    rcases hsib with ⟨rfl, h1, rfl⟩ | ⟨rfl, h1, h2⟩ <;>
    rcases hsib' with ⟨rfl, h1', rfl⟩ | ⟨rfl, h1', h2'⟩
    · exact ⟨rfl, rfl⟩
    · rw [← hm, h1] at h1'; cases h1'
    · rw [← hm, h1] at h1'; cases h1'
    · rw [h2] at h2'; exact ⟨rfl, (Option.some.inj h2').symm⟩
  obtain ⟨rfl, rfl⟩ := hss
  rw [hm]
  exact ⟨_, hea' M k hM hk⟩

end Lemmas

theorem instrSim_popM64Any : InstrSimFor Enc.enc PopM64Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape (A := mA) (pre := []) (W := false)
    (opc := [0x8f]) (rc := Enc.digit 0) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.popOp]; rfl) hbs
  change GShape _ _ ([] ++ rx ++ [0x8f]) 0 mA T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨-, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [popM64Any_instrEffect] at hstep
  obtain ⟨bs8, hl8, hstep⟩ := load64_all hstep
  obtain ⟨⟨bsw, hlw⟩, hQ, hC⟩ := store64_all hstep
  rw [← hlen] at hlw hQ hC
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.load hR.dmem hl8
  have hsp8 : Canonical (s.data.regs.get64 .rsp + 8#64) := by
    have := hC.2
    rw [rspOf, get64_set64_self] at this
    exact this
  have hs : ∀ j ≤ 8, Canonical (s.data.regs.get64 .rsp + BitVec.ofNat 64 j) := fun j hj => by
    rcases Nat.lt_or_ge j 8 with hj' | hj'
    · exact hcw j (by omega)
    · rw [show j = 8 by omega]; exact hsp8
  -- the operand in the old and in the new register state
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  have hm1 := userMode64_gprSet hm hrip .rsp (s.data.regs.get64 .rsp + 8#64)
  have hrip1 : ({ σ with regs := gprSet σ.regs .rsp (s.data.regs.get64 .rsp + 8#64) } : XState).regs.get? .rip =
      some s.pc.toBitVec := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hrip
  have hop1 := operand_any hm1 hrip1 (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok
    (gprGet?_gprSet_agree hR.regs.1 .rsp (s.data.regs.get64 .rsp + 8#64))
  obtain ⟨⟨t, ht⟩, -, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 2 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨m', hea1⟩ := opAtG_same hop1 rfl hmbm hsib M 0#3 (by simp; omega) rfl
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr⟩ := decode_one hm hrip (pre := []) (Or.inl rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  have hwin : ∀ j < 8, _ + BitVec.ofNat 64 j ∈ s.data.dmem := mem_of_loadBytes hlw
  obtain ⟨hcd, -⟩ := MemAgree.load hR.dmem hlw
  have hpc' : s.pc.toBitVec = (Host.addrOf k).toBitVec := by rw [hpc]
  have hnext : s.pc.toBitVec + BitVec.ofNat 64 (M + n) =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by
    rw [← hl', toBitVec_add_ofNat, hpc', hlen]
  have hrun := popm64_exec_run hm hrip M n (by omega) (by omega)
    (fun j hj => hcan j (by omega)) hlck hadr hseg (by simpa using hopr) (hreg.trans rfl)
    hmod3 (hR.regs.1 .rsp) hs _ hmb (hea M 0#3 (by simp; omega) rfl) hea1 hcd
  rw [hnext, rbAcc8_ofBytes, gprSet_insert_rip] at hrun
  exact sim_rsp_storeN_rip (n := 8) (by decide) hR he hwin (hfde.trans hrun) hQ rfl
    (by rw [bytesv_W64]) rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

theorem instrSim_popM16Any : InstrSimFor Enc.enc PopM16Any := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  obtain ⟨hok, -, rx, T, hrex, hT, hsh⟩ := enc_gshape (A := mA) (pre := [0x66]) (W := false)
    (opc := [0x8f]) (rc := Enc.digit 0) (tl := [])
    (by simp only [Enc.encodeAt, Enc.operationForms, Enc.popOp]; rfl) hbs
  change GShape _ _ ([0x66] ++ rx ++ [0x8f]) 0 mA T bs at hsh
  have hT0 := tail_nil hT
  subst hT0
  have hrxl := rx_len hrex
  obtain ⟨hW, -, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [popM16Any_instrEffect] at hstep
  obtain ⟨bs8, hl8, hstep⟩ := load16_all hstep
  obtain ⟨⟨bsw, hlw⟩, hQ, hC⟩ := store16_all hstep
  rw [← hlen] at hlw hQ hC
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl8
  have hsp8 : Canonical (s.data.regs.get64 .rsp + 2#64) := by
    have := hC.2
    rw [rspOf, get64_set64_self] at this
    exact this
  have hs : ∀ j ≤ 2, Canonical (s.data.regs.get64 .rsp + BitVec.ofNat 64 j) := fun j hj => by
    rcases Nat.lt_or_ge j 2 with hj' | hj'
    · exact hcw j (by omega)
    · rw [show j = 2 by omega]; exact hsp8
  -- the operand in the old and in the new register state
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  have hm1 := userMode64_gprSet hm hrip .rsp (s.data.regs.get64 .rsp + 2#64)
  have hrip1 : ({ σ with regs := gprSet σ.regs .rsp (s.data.regs.get64 .rsp + 2#64) } : XState).regs.get? .rip =
      some s.pc.toBitVec := by
    rw [get?_gprSet_of_not_gpr _ _ _ (by intro q; cases q <;> decide)]; exact hrip
  have hop1 := operand_any hm1 hrip1 (by rw [hpc]; rfl) hsh hbytes hcan (rxv rx) hB hX hok
    (gprGet?_gprSet_agree hR.regs.1 .rsp (s.data.regs.get64 .rsp + 2#64))
  obtain ⟨⟨t, ht⟩, -, -⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
  have hl' : bs.length = M + n := by simp at hl; omega
  obtain ⟨m', hea1⟩ := opAtG_same hop1 rfl hmbm hsib M 0#3 (by simp; omega) rfl
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr⟩ := decode_one hm hrip (pre := [0x66]) (Or.inr rfl)
    hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
    (fun j hj => hcan j (by simp at hj; omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) hmbm hsib M (by simp; omega)
  have hwin := mem_of_loadBytesN hlw
  obtain ⟨hcd, -⟩ := MemAgree.loadN hR.dmem hlw
  have hpc' : s.pc.toBitVec = (Host.addrOf k).toBitVec := by rw [hpc]
  have hnext : s.pc.toBitVec + BitVec.ofNat 64 (M + n) =
      (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec := by
    rw [← hl', toBitVec_add_ofNat, hpc', hlen]
  have hrun := popm16_exec_run hm hrip M n (by omega) (by omega)
    (fun j hj => hcan j (by omega)) hlck hadr hseg (by simpa using hopr) hW (hreg.trans rfl)
    hmod3 (hR.regs.1 .rsp) hs _ hmb (hea M 0#3 (by simp; omega) rfl) hea1 (fun j hj => hcd j (by omega))
  rw [hnext, rbAccN_ofBytes, gprSet_insert_rip] at hrun
  exact sim_rsp_storeN_rip (n := 2) (by decide) hR he hwin (hfde.trans hrun) hQ rfl
    (by rw [bytesv_W16]) rfl rfl rfl (by simp [hlen, ← hpc]) hC.1

end KrakenRefinement.Sim.PushPop
