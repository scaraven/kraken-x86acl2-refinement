import KrakenRefinement.Sim.Forms.Sse.Move
import KrakenRefinement.Sim.Forms.Sse.DecodeMem
import KrakenRefinement.Sim.Forms.Sse.Mem
import KrakenRefinement.Model.Forms.Sse.MoveMem

/-!
# A-SSE: legacy SSE moves with a memory operand (EXTEND-ABC §1.3, A-14)

`movups`, `movaps`, `movdqu` and `movdqa` between an xmm register and the 16 bytes at
`[b + e]` or `[b + x*s + e]` (address size 64), in both directions:

* `SseMovLoad`: `xmm ← [m]`, the load opcode (`0F 10`, `0F 28`, `F3 0F 6F`, `66 0F 6F`);
* `SseMovStore`: `[m] ← xmm`, the store opcode (`0F 11`, `0F 29`, `F3 0F 7F`, `66 0F 7F`).

Kraken reads (writes) the 16 bytes with `loadAvx` (`storeAvx`), for `movaps`/`movdqa` with
`checkAlign := true`. An address that is not 16-byte aligned makes Kraken's step `gp_unaligned`,
whose `Effects.All` is `False`, so `InstrSimFor`'s hypothesis on Kraken's step is unsatisfiable
there and nothing is claimed about the model for such an address. No alignment hypothesis is
needed: `loadAvx_all`/`storeAvx_all` return the alignment fact, and the proofs do not use it,
because the model (alignment checking off under `UserMode64`) performs the access at every
address. So the predicates allow every address; for `movaps`/`movdqa` the statement has content
only at aligned addresses, the only ones at which Kraken's step is not `False`. The model's
16-byte accesses are `Model/Forms/Sse/Mem.lean`, its handlers `Model/Forms/Sse/MoveMem.lean`.

`instrSim_sseLoadRow` and `instrSim_sseStoreRow` are the proofs for one mnemonic;
`instrSim_sseMovLoad`, `instrSim_sseMovStore` the four rows of each direction.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Sse
open KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Sse

/-! ## The forms -/

/-- The memory operand `[b + e]` or `[b + x*s + e]`. -/
abbrev memB (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr) : AvxRegOrMem .W128 :=
  .mem ⟨some (.reg b), ix, e⟩

/-- `movups`, `movaps`, `movdqu` or `movdqa` from memory to an xmm register (address size 64). -/
def SseMovLoad (i : Instr) : Prop :=
  ∃ (a : RegMm) (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr),
    i = .avx .W64 .W128 (.movups (.avx (.xmm a)) (memB b ix e)) ∨
    i = .avx .W64 .W128 (.movaps (.avx (.xmm a)) (memB b ix e)) ∨
    i = .avx .W64 .W128 (.movdqu (.avx (.xmm a)) (memB b ix e)) ∨
    i = .avx .W64 .W128 (.movdqa (.avx (.xmm a)) (memB b ix e))

/-- `movups`, `movaps`, `movdqu` or `movdqa` from an xmm register to memory (address size 64). -/
def SseMovStore (i : Instr) : Prop :=
  ∃ (a : RegMm) (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr),
    i = .avx .W64 .W128 (.movups (memB b ix e) (.avx (.xmm a))) ∨
    i = .avx .W64 .W128 (.movaps (memB b ix e) (.avx (.xmm a))) ∨
    i = .avx .W64 .W128 (.movdqu (memB b ix e) (.avx (.xmm a))) ∨
    i = .avx .W64 .W128 (.movdqa (memB b ix e) (.avx (.xmm a)))

/-! ## Encoding -/

/-- The bytes of a legacy SSE form `pre 0F opc /r` with the memory operand `[b + ix + e]` and a
tail `tl`. -/
theorem enc_sseMem {L : Labels} {ad : Int64} {pre : List UInt8} {opc : UInt8} {reg : Nat}
    {ch : Enc.Choice} {b : Reg64} {ix : Option AddrIndex} {e : ConstExpr} {tl : List Enc.Piece}
    {bs : List UInt8}
    (he : (Enc.memMod .W64 ch ⟨some (.reg b), ix, e⟩ >>= fun m =>
      Enc.sseForms pre opc reg m [tl]) >>= Enc.firstFit L ad = some bs) :
    IxOk ix ∧ ∃ rx T,
      Enc.rex false (decide (8 ≤ reg)) (ixX ix) (decide (8 ≤ Enc.regNum b)) false false =
        some rx ∧
      (tl.mapM (pieceRes L ⟨ad, ad + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
      AShape L ad (pre ++ rx ++ [0x0f, opc]) reg b ix e T bs := by
  have key : ∀ X, Enc.memMod .W64 ch ⟨some (.reg b), ix, e⟩ =
      some (Enc.Mod.mk X (decide (8 ≤ Enc.regNum b)) false false [] fun r =>
        (Enc.dispCands .W64 ch (Enc.regNum b % 8 != 5) e).map fun y =>
          Enc.Piece.lit (Enc.modrm y.1 r (rmB b ix)) :: (Enc.lits (sibB b ix) ++ y.2)) →
      X = ixX ix → ∃ rx T,
      Enc.rex false (decide (8 ≤ reg)) (ixX ix) (decide (8 ≤ Enc.regNum b)) false false =
        some rx ∧
      (tl.mapM (pieceRes L ⟨ad, ad + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
      AShape L ad (pre ++ rx ++ [0x0f, opc]) reg b ix e T bs := by
    intro X hm hX
    subst hX
    rw [hm] at he
    simp only [Option.bind_eq_bind, Option.bind_some, Enc.sseForms, Enc.withModRM,
      Bool.or_false] at he
    cases hr : Enc.rex false (decide (8 ≤ reg)) (ixX ix) (decide (8 ≤ Enc.regNum b)) false false
      with
    | none => simp [hr] at he
    | some rx =>
      simp only [hr, Option.bind_some, List.nil_append] at he
      obtain ⟨T, hT, hc⟩ := ff_shape (H := pre ++ rx ++ [0x0f, opc]) he
      refine ⟨rx, T, rfl, hT, ?_⟩
      unfold AShape CShape
      rcases hc with ⟨h1, h2, h3⟩ | hc | hc
      · exact Or.inl ⟨h1, h2, by simpa using h3⟩
      · exact Or.inr (Or.inl hc)
      · exact Or.inr (Or.inr hc)
  cases ix with
  | none => exact ⟨trivial, key _ (memMod_bd _ _ _) rfl⟩
  | some ai =>
    obtain ⟨x, s⟩ := ai
    by_cases hx : x = .rsp
    · subst hx; simp [Enc.memMod] at he
    · exact ⟨hx, key _ (memMod_bi _ _ _ _ _ hx) rfl⟩

theorem vecNum_xmm_some {a : RegMm} {α : Type} {f : Nat → Option α} {r : α}
    (h : (Enc.vecNum (.xmm a) >>= f) = some r) : Enc.mmNum a < 16 ∧ f (Enc.mmNum a) = some r := by
  cases hv : Enc.vecNum (.xmm a) with
  | none => simp [hv] at h
  | some n =>
    obtain ⟨rfl, h16⟩ := vecNum_xmm hv
    simp only [hv, Option.bind_eq_bind, Option.bind_some] at h
    exact ⟨h16, h⟩

/-- The bytes of a legacy SSE load `xmm a ← [b + ix + e]`. -/
theorem enc_sseLoadMem {L : Labels} {ad : Int64} {pre : List UInt8} {ld st : UInt8}
    {h : Enc.Hint} {a : RegMm} {b : Reg64} {ix : Option AddrIndex} {e : ConstExpr}
    {bs : List UInt8}
    (he : Enc.sseMove pre ld st .W64 h (.avx (.xmm a)) (memB b ix e) >>= Enc.firstFit L ad =
      some bs) :
    Enc.mmNum a < 16 ∧ IxOk ix ∧ ∃ rx,
      Enc.rex false (decide (8 ≤ Enc.mmNum a)) (ixX ix) (decide (8 ≤ Enc.regNum b)) false
        false = some rx ∧ AShape L ad (pre ++ rx ++ [0x0f, ld]) (Enc.mmNum a) b ix e [] bs := by
  simp only [Enc.sseMove] at he
  cases hv : Enc.vecNum (.xmm a) with
  | none => simp [hv] at he
  | some n =>
    obtain ⟨rfl, h16⟩ := vecNum_xmm hv
    simp only [hv, Option.bind_eq_bind, Option.bind_some] at he
    obtain ⟨hok, rx, T, hrex, hT, hsh⟩ := enc_sseMem (pre := pre) (opc := ld) (tl := []) he
    obtain rfl := tail_nil hT
    exact ⟨h16, hok, rx, hrex, hsh⟩

/-- The bytes of a legacy SSE store `[b + ix + e] ← xmm a`. -/
theorem enc_sseStoreMem {L : Labels} {ad : Int64} {pre : List UInt8} {ld st : UInt8}
    {h : Enc.Hint} {a : RegMm} {b : Reg64} {ix : Option AddrIndex} {e : ConstExpr}
    {bs : List UInt8}
    (he : Enc.sseMove pre ld st .W64 h (memB b ix e) (.avx (.xmm a)) >>= Enc.firstFit L ad =
      some bs) :
    Enc.mmNum a < 16 ∧ IxOk ix ∧ ∃ rx,
      Enc.rex false (decide (8 ≤ Enc.mmNum a)) (ixX ix) (decide (8 ≤ Enc.regNum b)) false
        false = some rx ∧ AShape L ad (pre ++ rx ++ [0x0f, st]) (Enc.mmNum a) b ix e [] bs := by
  simp only [Enc.sseMove] at he
  cases hv : Enc.vecNum (.xmm a) with
  | none => simp [hv] at he
  | some n =>
    obtain ⟨rfl, h16⟩ := vecNum_xmm hv
    simp only [hv, Option.bind_eq_bind, Option.bind_some] at he
    obtain ⟨hok, rx, T, hrex, hT, hsh⟩ := enc_sseMem (pre := pre) (opc := st) (tl := []) he
    obtain rfl := tail_nil hT
    exact ⟨h16, hok, rx, hrex, hsh⟩

/-! ## Kraken's effects -/

section Kraken
variable [Host] (k : Nat) (a : RegMm) (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr)
  (dat : MachineData) (P : MachineState → Prop)

/-- The range of directive `k`, the `p` of its interpretation. -/
abbrev rngOf (k : Nat) : Std.Rco Int64 :=
  ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩

/-- Kraken's legacy SSE load of `xmm a` from `[b + ix + e]`, alignment check `ca`. -/
abbrev loadEff (ca : Bool) : Effects :=
  dat.loadAvx (krAddrIx dat.regs b ix e (rngOf k)) .W128
    (fun v d' => .done ⟨{ d' with zmms := d'.zmms.set512 a ((d'.zmms.get512 a).replaceLow v) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) ca

/-- Kraken's legacy SSE store of `xmm a` to `[b + ix + e]`, alignment check `ca`. -/
abbrev storeEff (ca : Bool) : Effects :=
  dat.storeAvx (krAddrIx dat.regs b ix e (rngOf k)) (w := .W128) ((dat.zmms.get512 a).take 128)
    (fun d' => .done ⟨d', Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) ca

theorem movupsLoad_eff : (instrEffect k (.avx .W64 .W128
    (.movups (.avx (.xmm a)) (memB b ix e))) dat).All P ↔ (loadEff k a b ix e dat false).All P :=
  Iff.rfl
theorem movapsLoad_eff : (instrEffect k (.avx .W64 .W128
    (.movaps (.avx (.xmm a)) (memB b ix e))) dat).All P ↔ (loadEff k a b ix e dat true).All P :=
  Iff.rfl
theorem movdquLoad_eff : (instrEffect k (.avx .W64 .W128
    (.movdqu (.avx (.xmm a)) (memB b ix e))) dat).All P ↔ (loadEff k a b ix e dat false).All P :=
  Iff.rfl
theorem movdqaLoad_eff : (instrEffect k (.avx .W64 .W128
    (.movdqa (.avx (.xmm a)) (memB b ix e))) dat).All P ↔ (loadEff k a b ix e dat true).All P :=
  Iff.rfl
theorem movupsStore_eff : (instrEffect k (.avx .W64 .W128
    (.movups (memB b ix e) (.avx (.xmm a)))) dat).All P ↔ (storeEff k a b ix e dat false).All P :=
  Iff.rfl
theorem movapsStore_eff : (instrEffect k (.avx .W64 .W128
    (.movaps (memB b ix e) (.avx (.xmm a)))) dat).All P ↔ (storeEff k a b ix e dat true).All P :=
  Iff.rfl
theorem movdquStore_eff : (instrEffect k (.avx .W64 .W128
    (.movdqu (memB b ix e) (.avx (.xmm a)))) dat).All P ↔ (storeEff k a b ix e dat false).All P :=
  Iff.rfl
theorem movdqaStore_eff : (instrEffect k (.avx .W64 .W128
    (.movdqa (memB b ix e) (.avx (.xmm a)))) dat).All P ↔ (storeEff k a b ix e dat true).All P :=
  Iff.rfl

end Kraken

/-! ## The model's register file after a load -/

theorem xmmLoad_zmmVec [SailChoice] (σ : XState) (z : RegZmms) (a : RegMm)
    (ha : Enc.mmNum a < 16) (v : BitVec 128) (x : BitVec 64) :
    xmmLoad σ (zmmVec z) (BitVec.ofNat 4 (Enc.mmNum a)) v x =
      { σ with regs := (σ.regs.insert .zmms (zmmVec (z.set512 a
        ((z.get512 a).replaceLow v)))).insert .rip x } := by
  have ea : (BitVec.ofNat 4 (Enc.mmNum a)).toNat = mmIdx a := by
    rw [mmIdx_eq, BitVec.toNat_ofNat]; omega
  simp only [xmmLoad, zmmVec_set512, ← getElem_zmmVec, ea]

theorem xmmVal_zmmVec (z : RegZmms) (a : RegMm) (ha : Enc.mmNum a < 16) :
    xmmVal (zmmVec z) (BitVec.ofNat 4 (Enc.mmNum a)) = (z.get512 a).take 128 := by
  have ea : (BitVec.ofNat 4 (Enc.mmNum a)).toNat = mmIdx a := by
    rw [mmIdx_eq, BitVec.toNat_ofNat]; omega
  simp only [xmmVal, ea, getElem_zmmVec, take_eq_setWidth]

/-! ## One row: a mnemonic in one direction -/

/-- The simulation of the load form of one mnemonic `mk` (mandatory prefix `pre`, load opcode
`ld`, Kraken alignment check `ca`), given the model's dispatch of `ld` to a load handler. -/
theorem instrSim_sseLoadRow (mk : AvxRegOrMem .W128 → AvxRegOrMem .W128 → AvxOperation .W128)
    (pre : List UInt8) (ld st : UInt8) (mp : BitVec 8) (ca : Bool)
    (henc : ∀ aw h d s, Enc.avxForms aw h (mk d s) = Enc.sseMove pre ld st aw h.1 d s)
    (heff : ∀ [Host] k a b ix e dat P, (instrEffect k (.avx .W64 .W128
      (mk (.avx (.xmm a)) (memB b ix e))) dat).All P ↔ (loadEff k a b ix e dat ca).All P)
    (hpre : pre = [] ∨ pre = [0x66] ∨ pre = [0xF3])
    (hokL : ∀ n, compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit ld.toBitVec
      (pfPre pre n) = mp ∧ two_byte_opcode_modr_m_p .Mode_64bit mp ld.toBitVec = true)
    (hcrL : (ld.toBitVec == 32#8 || (ld.toBitVec == 33#8 || (ld.toBitVec == 34#8 ||
      ld.toBitVec == 35#8))) = false)
    (hdL : ∀ [SailChoice] (σ : XState), UserMode64 σ → ∀ sr tr pf rex modrm sib,
      _get_prefixes_lck pf = 0 → ∃ f, (f = x86_movups_movupd_movdqu_op_en_rm ∨
        f = x86_movaps_movapd_op_en_rm ∨ f = x86_movdqa_to_xmm) ∧
      (two_byte_opcode_execute .Mode_64bit sr tr pf mp rex ld.toBitVec modrm sib).run σ =
        (f .Mode_64bit sr tr pf rex ld.toBitVec modrm sib).run σ) :
    InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (b : Reg64) (ix : Option AddrIndex)
      (e : ConstExpr), i = .avx .W64 .W128 (mk (.avx (.xmm a)) (memB b ix e))) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨a, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := encX_avx hbs
  erw [henc] at hbs'
  obtain ⟨ha, hok, rx, hrex, hsh⟩ := enc_sseLoadMem hbs'
  obtain ⟨-, hR', hX, hB, -, hrx⟩ := rex_rxv hrex
  have hrxl : rx.length ≤ 1 := by rcases hrx with rfl | ⟨y, rfl, -⟩ <;> simp
  rw [heff] at hstep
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
  have hpl : pre.length ≤ 1 := by rcases hpre with rfl | rfl | rfl <;> simp
  obtain ⟨M, hM⟩ : ∃ M, M = (pre ++ rx ++ [(0x0f : UInt8), ld]).length + 1 + sN :=
    ⟨_, rfl⟩
  have hP : (pre ++ rx ++ [(0x0f : UInt8), ld]).length = pre.length + rx.length + 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  rw [hP] at hl hM
  simp only [List.length_nil, Nat.add_zero] at hl
  have hl' : bs.length = M + n := by omega
  have hMl : M ≤ 6 := by omega
  obtain ⟨pf, hadr, hseg, hlck, hfde⟩ := decode_sse_m hm hrip hpre hrx ⟨t, ht⟩ hbytes sN
    (by rw [hP]; omega) (fun j hj => hcan j (by rw [hP] at hj; omega)) mp hokL hcrL hmbm hsib M
    (by rw [hP]; omega)
  obtain ⟨f, hf, hd⟩ := hdL σ hm (s.pc.toBitVec.setWidth 48)
    ((s.pc.toBitVec + BitVec.ofNat 64 M).setWidth 48) pf (rxv rx)
    (Enc.modrm md (Enc.mmNum a) (rmB b ix)).toBitVec sb hlck
  have hrun := sse_load_mem_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega)) hadr
    hseg hmod3 (hea M (by rw [hP]; omega)) (fun j hj => hcw j (by omega))
    (fun j => (bs1[j]?.getD 0).toBitVec) hmb
    hz ld.toBitVec f hf
  rw [hreg, regIdx_vec (k := 2#2) (Enc.mmNum a) ha hR', rbAccN_ofBytes,
    xmmLoad_zmmVec σ _ a ha] at hrun
  rw [← hl'] at hrun
  exact sim_zmm_rip hR (hfde.trans (hd.trans hrun)) hQ rfl rfl rfl rfl rfl
    (by rw [hpc]; generalize bs.length = L; simp) hC.1

/-- The simulation of the store form of one mnemonic `mk` (mandatory prefix `pre`, store opcode
`st`, Kraken alignment check `ca`), given the model's dispatch of `st` to a store handler. -/
theorem instrSim_sseStoreRow (mk : AvxRegOrMem .W128 → AvxRegOrMem .W128 → AvxOperation .W128)
    (pre : List UInt8) (ld st : UInt8) (mp : BitVec 8) (ca : Bool)
    (henc : ∀ aw h d s, Enc.avxForms aw h (mk d s) = Enc.sseMove pre ld st aw h.1 d s)
    (heff : ∀ [Host] k a b ix e dat P, (instrEffect k (.avx .W64 .W128
      (mk (memB b ix e) (.avx (.xmm a)))) dat).All P ↔ (storeEff k a b ix e dat ca).All P)
    (hpre : pre = [] ∨ pre = [0x66] ∨ pre = [0xF3])
    (hokS : ∀ n, compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit st.toBitVec
      (pfPre pre n) = mp ∧ two_byte_opcode_modr_m_p .Mode_64bit mp st.toBitVec = true)
    (hcrS : (st.toBitVec == 32#8 || (st.toBitVec == 33#8 || (st.toBitVec == 34#8 ||
      st.toBitVec == 35#8))) = false)
    (hdS : ∀ [SailChoice] (σ : XState), UserMode64 σ → ∀ sr tr pf rex modrm sib,
      _get_prefixes_lck pf = 0 → ∃ f, (f = x86_movups_movupd_movdqu_op_en_mr ∨
        f = x86_movaps_movapd_op_en_mr ∨ f = x86_movdqa_from_xmm) ∧
      (two_byte_opcode_execute .Mode_64bit sr tr pf mp rex st.toBitVec modrm sib).run σ =
        (f .Mode_64bit sr tr pf rex st.toBitVec modrm sib).run σ) :
    InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (b : Reg64) (ix : Option AddrIndex)
      (e : ConstExpr), i = .avx .W64 .W128 (mk (memB b ix e) (.avx (.xmm a)))) := by
  intro _ _ hints k i s σ Q hk hS he hpc hE hR hstep
  obtain ⟨a, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc hE hR
  have hbs' := encX_avx hbs
  erw [henc] at hbs'
  obtain ⟨ha, hok, rx, hrex, hsh⟩ := enc_sseStoreMem hbs'
  obtain ⟨-, hR', hX, hB, -, hrx⟩ := rex_rxv hrex
  have hrxl : rx.length ≤ 1 := by rcases hrx with rfl | ⟨y, rfl, -⟩ <;> simp
  rw [heff] at hstep
  obtain ⟨-, ⟨bs1, hl1⟩, hstep⟩ := storeAvx_all hstep
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]] at hl1
  rw [← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hz := hR.regs.2
  obtain ⟨hcw, -⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, -, hreg, hl, hea⟩ :=
    operand_ix hm hrip hsh hbytes hcan (rxv rx) hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  have hpl : pre.length ≤ 1 := by rcases hpre with rfl | rfl | rfl <;> simp
  obtain ⟨M, hM⟩ : ∃ M, M = (pre ++ rx ++ [(0x0f : UInt8), st]).length + 1 + sN :=
    ⟨_, rfl⟩
  have hP : (pre ++ rx ++ [(0x0f : UInt8), st]).length = pre.length + rx.length + 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  rw [hP] at hl hM
  simp only [List.length_nil, Nat.add_zero] at hl
  have hl' : bs.length = M + n := by omega
  have hMl : M ≤ 6 := by omega
  obtain ⟨pf, hadr, hseg, hlck, hfde⟩ := decode_sse_m hm hrip hpre hrx ⟨t, ht⟩ hbytes sN
    (by rw [hP]; omega) (fun j hj => hcan j (by rw [hP] at hj; omega)) mp hokS hcrS hmbm hsib M
    (by rw [hP]; omega)
  obtain ⟨f, hf, hd⟩ := hdS σ hm (s.pc.toBitVec.setWidth 48)
    ((s.pc.toBitVec + BitVec.ofNat 64 M).setWidth 48) pf (rxv rx)
    (Enc.modrm md (Enc.mmNum a) (rmB b ix)).toBitVec sb hlck
  have hrun := sse_store_mem_run hm hrip M n hn (by omega) (fun j hj => hcan j (by omega)) hadr
    hseg hmod3 (hea M (by rw [hP]; omega)) (fun j hj => hcw j (by omega)) hz st.toBitVec f hf
  have ea : (BitVec.ofNat 4 (Enc.mmNum a)).toNat = mmIdx a := by
    rw [mmIdx_eq, BitVec.toNat_ofNat]; omega
  rw [hreg, regIdx_vec (k := 2#2) (Enc.mmNum a) ha hR', xmmVal_zmmVec _ a ha, ← hl'] at hrun
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]]
    at hQ hC
  exact sim_store16_rip hR hE (mem_of_loadBytesN hl1) (hfde.trans (hd.trans hrun)) hQ rfl rfl rfl
    rfl rfl (by rw [hpc]; generalize bs.length = L; simp) hC.1

/-! ## The eight rows -/

theorem instrSim_movupsLoad : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (b : Reg64)
    (ix : Option AddrIndex) (e : ConstExpr),
      i = .avx .W64 .W128 (.movups (.avx (.xmm a)) (memB b ix e))) :=
  instrSim_sseLoadRow .movups [] 0x10 0x11 0x00#8 false (fun _ _ _ _ => rfl)
    (fun k a b ix e dat P => movupsLoad_eff k a b ix e dat P) (.inl rfl)
    (by decide) (by decide)
    (fun σ h _ _ _ _ _ _ hlck => ⟨_, .inl rfl, by
      rw [show (0x10 : UInt8).toBitVec = 0x10#8 from rfl, Model.Sse.dispatch_10,
        legacy_run h _ (by decide) _ (by decide) hlck]⟩)

theorem instrSim_movupsStore : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (b : Reg64)
    (ix : Option AddrIndex) (e : ConstExpr),
      i = .avx .W64 .W128 (.movups (memB b ix e) (.avx (.xmm a)))) :=
  instrSim_sseStoreRow .movups [] 0x10 0x11 0x00#8 false (fun _ _ _ _ => rfl)
    (fun k a b ix e dat P => movupsStore_eff k a b ix e dat P) (.inl rfl)
    (by decide) (by decide)
    (fun σ h _ _ _ _ _ _ hlck => ⟨_, .inl rfl, by
      rw [show (0x11 : UInt8).toBitVec = 0x11#8 from rfl, Model.Sse.dispatch_11,
        legacy_run h _ (by decide) _ (by decide) hlck]⟩)

theorem instrSim_movapsLoad : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (b : Reg64)
    (ix : Option AddrIndex) (e : ConstExpr),
      i = .avx .W64 .W128 (.movaps (.avx (.xmm a)) (memB b ix e))) :=
  instrSim_sseLoadRow .movaps [] 0x28 0x29 0x00#8 true (fun _ _ _ _ => rfl)
    (fun k a b ix e dat P => movapsLoad_eff k a b ix e dat P) (.inl rfl)
    (by decide) (by decide)
    (fun σ h _ _ _ _ _ _ hlck => ⟨_, .inr (.inl rfl), by
      rw [show (0x28 : UInt8).toBitVec = 0x28#8 from rfl, Model.Sse.dispatch_28,
        legacy_run h _ (by decide) _ (by decide) hlck]⟩)

theorem instrSim_movapsStore : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (b : Reg64)
    (ix : Option AddrIndex) (e : ConstExpr),
      i = .avx .W64 .W128 (.movaps (memB b ix e) (.avx (.xmm a)))) :=
  instrSim_sseStoreRow .movaps [] 0x28 0x29 0x00#8 true (fun _ _ _ _ => rfl)
    (fun k a b ix e dat P => movapsStore_eff k a b ix e dat P) (.inl rfl)
    (by decide) (by decide)
    (fun σ h _ _ _ _ _ _ hlck => ⟨_, .inr (.inl rfl), by
      rw [show (0x29 : UInt8).toBitVec = 0x29#8 from rfl, Model.Sse.dispatch_29,
        legacy_run h _ (by decide) _ (by decide) hlck]⟩)

theorem instrSim_movdquLoad : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (b : Reg64)
    (ix : Option AddrIndex) (e : ConstExpr),
      i = .avx .W64 .W128 (.movdqu (.avx (.xmm a)) (memB b ix e))) :=
  instrSim_sseLoadRow .movdqu [0xf3] 0x6f 0x7f 0xF3#8 false (fun _ _ _ _ => rfl)
    (fun k a b ix e dat P => movdquLoad_eff k a b ix e dat P) (.inr (.inr rfl))
    (by decide) (by decide)
    (fun σ h _ _ _ _ _ _ hlck => ⟨_, .inl rfl, by
      rw [show (0x6f : UInt8).toBitVec = 0x6F#8 from rfl, dispatch_F3_6F,
        legacy_run h _ (by decide) _ (by decide) hlck]⟩)

theorem instrSim_movdquStore : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (b : Reg64)
    (ix : Option AddrIndex) (e : ConstExpr),
      i = .avx .W64 .W128 (.movdqu (memB b ix e) (.avx (.xmm a)))) :=
  instrSim_sseStoreRow .movdqu [0xf3] 0x6f 0x7f 0xF3#8 false (fun _ _ _ _ => rfl)
    (fun k a b ix e dat P => movdquStore_eff k a b ix e dat P) (.inr (.inr rfl))
    (by decide) (by decide)
    (fun σ h _ _ _ _ _ _ hlck => ⟨_, .inl rfl, by
      rw [show (0x7f : UInt8).toBitVec = 0x7F#8 from rfl, dispatch_F3_7F,
        legacy_run h _ (by decide) _ (by decide) hlck]⟩)

theorem instrSim_movdqaLoad : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (b : Reg64)
    (ix : Option AddrIndex) (e : ConstExpr),
      i = .avx .W64 .W128 (.movdqa (.avx (.xmm a)) (memB b ix e))) :=
  instrSim_sseLoadRow .movdqa [0x66] 0x6f 0x7f 0x66#8 true (fun _ _ _ _ => rfl)
    (fun k a b ix e dat P => movdqaLoad_eff k a b ix e dat P) (.inr (.inl rfl))
    (by decide) (by decide)
    (fun σ h _ _ _ _ _ _ hlck => ⟨_, .inr (.inr rfl), by
      rw [show (0x6f : UInt8).toBitVec = 0x6F#8 from rfl, dispatch_66_6F,
        legacy_run h _ (by decide) _ (by decide) hlck]⟩)

theorem instrSim_movdqaStore : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (b : Reg64)
    (ix : Option AddrIndex) (e : ConstExpr),
      i = .avx .W64 .W128 (.movdqa (memB b ix e) (.avx (.xmm a)))) :=
  instrSim_sseStoreRow .movdqa [0x66] 0x6f 0x7f 0x66#8 true (fun _ _ _ _ => rfl)
    (fun k a b ix e dat P => movdqaStore_eff k a b ix e dat P) (.inr (.inl rfl))
    (by decide) (by decide)
    (fun σ h _ _ _ _ _ _ hlck => ⟨_, .inr (.inr rfl), by
      rw [show (0x7f : UInt8).toBitVec = 0x7F#8 from rfl, dispatch_66_7F,
        legacy_run h _ (by decide) _ (by decide) hlck]⟩)

/-- The legacy SSE moves from memory to an xmm register. -/
theorem instrSim_sseMovLoad : InstrSimFor Enc.encX SseMovLoad := by
  refine instrSim_mono (fun i hi => ?_) (instrSim_or instrSim_movupsLoad (instrSim_or
    instrSim_movapsLoad (instrSim_or instrSim_movdquLoad instrSim_movdqaLoad)))
  obtain ⟨a, b, ix, e, h | h | h | h⟩ := hi
  · exact .inl ⟨a, b, ix, e, h⟩
  · exact .inr (.inl ⟨a, b, ix, e, h⟩)
  · exact .inr (.inr (.inl ⟨a, b, ix, e, h⟩))
  · exact .inr (.inr (.inr ⟨a, b, ix, e, h⟩))

/-- The legacy SSE moves from an xmm register to memory. -/
theorem instrSim_sseMovStore : InstrSimFor Enc.encX SseMovStore := by
  refine instrSim_mono (fun i hi => ?_) (instrSim_or instrSim_movupsStore (instrSim_or
    instrSim_movapsStore (instrSim_or instrSim_movdquStore instrSim_movdqaStore)))
  obtain ⟨a, b, ix, e, h | h | h | h⟩ := hi
  · exact .inl ⟨a, b, ix, e, h⟩
  · exact .inr (.inl ⟨a, b, ix, e, h⟩)
  · exact .inr (.inr (.inl ⟨a, b, ix, e, h⟩))
  · exact .inr (.inr (.inr ⟨a, b, ix, e, h⟩))

end KrakenRefinement.Sim.Sse
