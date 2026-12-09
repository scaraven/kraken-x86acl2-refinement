import KrakenRefinement.Sim.Forms.Sse.Arith
import KrakenRefinement.Sim.Forms.Sse.MoveMem
import KrakenRefinement.Model.Forms.Sse.ArithMem

/-!
# E14 A-SSE: legacy SSE `paddd` and `pshufd` with a memory source (EXTEND-ABC §1.3, A-15)

`paddd xmm, [b + ix + e]` (`66 0F FE /r`) and `pshufd xmm, [b + ix + e], imm8`
(`66 0F 70 /r ib`), address size 64, any base register, optional index, any displacement, every
register below 16 and every immediate the encoder admits.

Kraken (`Sem:970-981`) reads the 16 bytes with `loadAvx … (checkAlign := true)`: at an address
that is not 16-byte aligned its step is `gp_unaligned`, whose `Effects.All` is `False`, so the
statement has content only at aligned addresses, as for `movaps`/`movdqa`
(`Sim/Forms/Sse/MoveMem.lean`). The model reads at every address (issue I-9). The model's
handlers are `Model/Forms/Sse/ArithMem.lean`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Sse
open KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Sse

/-! ## The forms -/

/-- `paddd` from memory into an xmm register (address size 64). -/
def SsePadddM (i : Instr) : Prop :=
  ∃ (a : RegMm) (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr),
    i = .avx .W64 .W128 (.paddd (.avx (.xmm a)) (memB b ix e))

/-- `pshufd` from memory into an xmm register with an immediate (address size 64). -/
def SsePshufdM (i : Instr) : Prop :=
  ∃ (a : RegMm) (b : Reg64) (ix : Option AddrIndex) (e c : ConstExpr),
    i = .avx .W64 .W128 (.pshufd (.avx (.xmm a)) (memB b ix e) c)

/-! ## Kraken -/

section Kraken
variable [Host] (k : Nat) (a : RegMm) (b : Reg64) (ix : Option AddrIndex) (e c : ConstExpr)
  (dat : MachineData) (P : MachineState → Prop)

theorem padddM_eff : (instrEffect k (.avx .W64 .W128
    (.paddd (.avx (.xmm a)) (memB b ix e))) dat).All P ↔
    (dat.loadAvx (krAddrIx dat.regs b ix e (rngOf k)) .W128
      (fun v d' => .done ⟨{ d' with zmms := d'.zmms.set512 a ((d'.zmms.get512 a).replaceLow
        (BitVec.packedBinOp 32 (· + ·) ((d'.zmms.get512 a).take 128) v)) },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) true).All P :=
  Iff.rfl

theorem pshufdM_eff : (instrEffect k (.avx .W64 .W128
    (.pshufd (.avx (.xmm a)) (memB b ix e) c)) dat).All P ↔
    (dat.loadAvx (krAddrIx dat.regs b ix e (rngOf k)) .W128
      (fun v d' => .done ⟨{ d' with zmms := d'.zmms.set512 a ((d'.zmms.get512 a).replaceLow
        (v.shuffleDwords (immByte k c))) },
        Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) true).All P :=
  Iff.rfl

end Kraken

/-! ## Encoding -/

/-- The bytes of `paddd xmm a, [b + ix + e]`. -/
theorem enc_padddM {L : Labels} {ad : Int64} {h : Enc.HintX} {a : RegMm} {b : Reg64}
    {ix : Option AddrIndex} {e : ConstExpr} {bs : List UInt8}
    (he : Enc.avxForms .W64 h (AvxOperation.paddd (w := .W128) (.avx (.xmm a)) (memB b ix e)) >>=
      Enc.firstFit L ad = some bs) :
    Enc.mmNum a < 16 ∧ IxOk ix ∧ ∃ rx,
      Enc.rex false (decide (8 ≤ Enc.mmNum a)) (ixX ix) (decide (8 ≤ Enc.regNum b)) false
        false = some rx ∧
      AShape L ad ([0x66] ++ rx ++ [0x0f, 0xfe]) (Enc.mmNum a) b ix e [] bs := by
  simp only [Enc.avxForms, Enc.vecRmMod] at he
  cases hv : Enc.vecNum (.xmm a) with
  | none => simp [hv] at he
  | some n =>
    obtain ⟨rfl, h16⟩ := vecNum_xmm hv
    simp only [hv, Option.bind_eq_bind, Option.bind_some] at he
    obtain ⟨hok, rx, T, hrex, hT, hsh⟩ := enc_sseMem (pre := [0x66]) (opc := 0xfe) (tl := []) he
    obtain rfl := tail_nil hT
    exact ⟨h16, hok, rx, hrex, hsh⟩

/-- The bytes of `pshufd xmm a, [b + ix + e], c`: the tail is `c`'s byte. -/
theorem enc_pshufdM {L : Labels} {ad : Int64} {h : Enc.HintX} {a : RegMm} {b : Reg64}
    {ix : Option AddrIndex} {e c : ConstExpr} {bs : List UInt8}
    (he : Enc.avxForms .W64 h (AvxOperation.pshufd (w := .W128) (.avx (.xmm a)) (memB b ix e) c) >>=
      Enc.firstFit L ad = some bs) :
    Enc.mmNum a < 16 ∧ IxOk ix ∧ ∃ rx,
      Enc.rex false (decide (8 ≤ Enc.mmNum a)) (ixX ix) (decide (8 ≤ Enc.regNum b)) false
        false = some rx ∧ AShape L ad ([0x66] ++ rx ++ [0x0f, 0x70]) (Enc.mmNum a) b ix e
          (Enc.leBytes (Narrow.immV L ad bs c) 1) bs := by
  simp only [Enc.avxForms, Enc.vecRmMod] at he
  cases hv : Enc.vecNum (.xmm a) with
  | none => simp [hv] at he
  | some n =>
    obtain ⟨rfl, h16⟩ := vecNum_xmm hv
    simp only [hv, Option.bind_eq_bind, Option.bind_some] at he
    obtain ⟨hok, rx, T, hrex, hT, hsh⟩ :=
      enc_sseMem (pre := [0x66]) (opc := 0x70) (tl := [Enc.imm8 c]) he
    obtain ⟨rfl, -⟩ := tail_num hT
    exact ⟨h16, hok, rx, hrex, hsh⟩

/-! ## The simulations -/

theorem dispatch_FE_run [SailChoice] {σ : XState} (h : UserMode64 σ) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (sr tr rex modrm sib) :
    (two_byte_opcode_execute .Mode_64bit sr tr pf 0x66#8 rex (0xfe : UInt8).toBitVec modrm
      sib).run σ =
      (x86_paddb_paddw_paddd_paddq_sse .Mode_64bit sr tr pf rex 0xFE#8 modrm sib).run σ := by
  rw [show (0xfe : UInt8).toBitVec = 0xFE#8 from rfl, dispatch_66_FE,
    legacy_run h _ (by decide) _ (by decide) hlck]

theorem dispatch_70_run [SailChoice] {σ : XState} (h : UserMode64 σ) {pf : BitVec 52}
    (hlck : _get_prefixes_lck pf = 0) (sr tr rex modrm sib) :
    (two_byte_opcode_execute .Mode_64bit sr tr pf 0x66#8 rex (0x70 : UInt8).toBitVec modrm
      sib).run σ = (x86_pshufd .Mode_64bit sr tr pf rex 0x70#8 modrm sib).run σ := by
  rw [show (0x70 : UInt8).toBitVec = 0x70#8 from rfl, dispatch_66_70,
    legacy_run h _ (by decide) _ (by decide) hlck]

theorem instrSim_padddM : InstrSimFor Enc.encX SsePadddM := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨a, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨ha, hok, rx, hrex, hsh⟩ := enc_padddM (encX_avx hbs)
  obtain ⟨-, hR', hX, hB, -, hrx⟩ := rex_rxv hrex
  have hrxl : rx.length ≤ 1 := by rcases hrx with rfl | ⟨y, rfl, -⟩ <;> simp
  rw [padddM_eff] at hstep
  obtain ⟨-, bs1, hl1, hstep⟩ := loadAvx_all hstep
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]] at hl1
  rw [← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hz := hR.regs.2
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, -, hreg, hl, hea⟩ :=
    operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = ([0x66] ++ rx ++ [(0x0f : UInt8), 0xfe]).length + 1 + sN :=
    ⟨_, rfl⟩
  have hP : ([0x66] ++ rx ++ [(0x0f : UInt8), 0xfe]).length = rx.length + 3 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [hP] at hl hM
  simp only [List.length_nil, Nat.add_zero] at hl
  have hl' : bs.length = M + n := by omega
  obtain ⟨pf, hadr, hseg, hlck, hfde⟩ := decode_sse_m hm hrip (.inr (.inl rfl)) hrx ⟨t, ht⟩
    hbytes sN (by rw [hP]; omega) (fun j hj => hcan j (by rw [hP] at hj; omega)) 0x66#8
    (by decide) (by decide) hmbm hsib M (by rw [hP]; omega)
  have hrun := paddd_mem_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega)) hadr
    hseg hmod3 (hea M (by rw [hP]; omega)) (fun j hj => hcw j (by omega))
    (fun j => (bs1[j]?.getD 0).toBitVec) hmb hz
  simp only [hreg, regIdx_vec (k := 2#2) (Enc.mmNum a) ha hR', rbAccN_ofBytes,
    xmmSet_zmmVec σ _ a ha, zmmVec_xmm _ _ ha] at hrun
  rw [← hl'] at hrun
  exact sim_zmm_rip hR (hfde.trans ((dispatch_FE_run hm hlck _ _ _ _ _).trans hrun)) hQ rfl rfl
    rfl rfl rfl
    (by rw [hpc]; generalize bs.length = L; simp) hC.1

theorem instrSim_pshufdM : InstrSimFor Enc.encX SsePshufdM := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨a, b, ix, e, c, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨ha, hok, rx, hrex, hsh⟩ := enc_pshufdM (encX_avx hbs)
  generalize hvv : Narrow.immV _ _ bs c = v at hsh
  obtain ⟨-, hR', hX, hB, -, hrx⟩ := rex_rxv hrex
  have hrxl : rx.length ≤ 1 := by rcases hrx with rfl | ⟨y, rfl, -⟩ <;> simp
  rw [pshufdM_eff] at hstep
  obtain ⟨-, bs1, hl1, hstep⟩ := loadAvx_all hstep
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]] at hl1
  rw [← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hz := hR.regs.2
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hrel, hreg, hl, hea⟩ :=
    operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := cshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = ([0x66] ++ rx ++ [(0x0f : UInt8), 0x70]).length + 1 + sN :=
    ⟨_, rfl⟩
  have hP : ([0x66] ++ rx ++ [(0x0f : UInt8), 0x70]).length = rx.length + 3 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [hP] at hl hM
  have hT1 : (Enc.leBytes v 1).length = 1 := by simp [Enc.leBytes]
  rw [hT1] at hl
  have hl' : bs.length = M + n + 1 := by omega
  have hXl : X.length = M + n := by
    have := congrArg List.length hXT
    rw [List.length_append, hT1] at this; omega
  have hib : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 (M + n))]? =
      some (BitVec.ofInt 8 v) := by
    rw [hbytes (M + n) (by omega), ← leBytes_one]
    congr 2
    simp only [hXT]
    rw [List.getElem_append_right (by omega)]
    simp [hXl, Enc.leBytes]
  obtain ⟨pf, hadr, hseg, hlck, hfde⟩ := decode_sse_m hm hrip (.inr (.inl rfl)) hrx ⟨t, ht⟩
    hbytes sN (by rw [hP]; omega) (fun j hj => hcan j (by rw [hP] at hj; omega)) 0x66#8
    (by decide) (by decide) hmbm hsib M (by rw [hP]; omega)
  have hrun := pshufd_mem_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega)) hadr
    hseg hmod3 hrel (hea M (by rw [hP]; omega)) (fun j hj => hcw j (by omega))
    (fun j => (bs1[j]?.getD 0).toBitVec) hmb hib hz
  have himm : BitVec.ofInt 8 v = immByte k c := by
    rw [← hvv, Narrow.immV, Int64.toInt, ofInt8_toInt_take, hlen]
    rfl
  simp only [hreg, regIdx_vec (k := 2#2) (Enc.mmNum a) ha hR', rbAccN_ofBytes,
    xmmSet_zmmVec σ _ a ha, himm] at hrun
  rw [← hl'] at hrun
  exact sim_zmm_rip hR (hfde.trans ((dispatch_70_run hm hlck _ _ _ _ _).trans hrun)) hQ rfl rfl
    rfl rfl rfl (by rw [hpc]; generalize bs.length = L; simp) hC.1

/-- `paddd` or `pshufd` with a memory source. -/
def SseArithM (i : Instr) : Prop := SsePadddM i ∨ SsePshufdM i

theorem instrSim_sseArithM : InstrSimFor Enc.encX SseArithM :=
  instrSim_or instrSim_padddM instrSim_pshufdM

end KrakenRefinement.Sim.Sse
