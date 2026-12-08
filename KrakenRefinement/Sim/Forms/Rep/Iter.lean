import KrakenRefinement.Sim.Forms.Rep.Kraken

/-!
# String instructions: one iteration (EXTEND-ABC §3.1, B-1)

`movs_iter`, `stos_iter`: from `R` at the instruction's own pc, one Kraken iteration (`movsStep`,
`stosStep`) and one model step (fetch, decode, `x86_movs`/`x86_stos`) end in `R` again: at the
same pc with the count register stepped down under `rep`, at the next pc otherwise.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Rep KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Rep

set_option linter.unusedSimpArgs false

variable [SailChoice]

theorem bytes_map {σ : XState} {pc : BitVec 64} {bs : List UInt8} {L : List (BitVec 8)}
    (hmap : bs.map UInt8.toBitVec = L)
    (hb : ∀ j (hj : j < bs.length), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec) :
    ∀ j (hj : j < L.length), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some L[j] := by
  subst hmap; intro j hj
  rw [hb j (by simpa using hj)]; simp

theorem hsz_movs (w : Width) (pf : BitVec 52)
    (hopr : _get_prefixes_opr pf = (if w = .W16 then 0x66#8 else 0#8)) (σ : XState) :
    (select_operand_size .Mode_64bit (0xA4#8 == opB 0xA4#8 w) (if rxB w = [] then 0#8 else 0x48#8)
      false pf false false false).run σ = .ok (w.bytes : Int) σ := by
  cases w <;> simp_all +decide [select_operand_size, in_64bit_mode, opB, rxB, logbitp_bits]

theorem hsz_stos (w : Width) (pf : BitVec 52)
    (hopr : _get_prefixes_opr pf = (if w = .W16 then 0x66#8 else 0#8)) (σ : XState) :
    (select_operand_size .Mode_64bit (0xAA#8 == opB 0xAA#8 w) (if rxB w = [] then 0#8 else 0x48#8)
      false pf false false false).run σ = .ok (w.bytes : Int) σ := by
  cases w <;> simp_all +decide [select_operand_size, in_64bit_mode, opB, rxB, logbitp_bits]

section Post
variable [Host] {hints : Nat → Enc.Hint}

/-- `R`, `Frame` and `SameDom` after a model step that stores `v` at `y` with `wrN` and leaves
the register file `M`, where Kraken stores the same bytes and writes the same GPRs. -/
theorem sim_strpost {n : Nat} (hn : n ≤ 8) {d d' : MachineData} {pc pc' : Int64} {σ : XState}
    (hR : R Enc.enc hints ⟨d, pc⟩ σ) (he : Encodable Enc.enc hints) {y : BitVec 64}
    {v : BitVec (8 * n)} (hwin : ∀ j < n, y + BitVec.ofNat 64 j ∈ d.dmem)
    (M : RegFile) (hgpr : ∀ q, gprGet? M q = some (d'.regs.get64 q))
    (hoth : ∀ r, ¬ Tracked r → M.get? r = σ.regs.get? r)
    (hfl : M.get? .rflags = σ.regs.get? .rflags) (hzm : M.get? .zmms = σ.regs.get? .zmms)
    (hrip : M.get? .rip = some pc'.toBitVec) (hcan : Canonical pc'.toBitVec)
    (hd : d'.dmem = Mem.storeInt d.dmem y n v.toInt) (hz : d'.zmms = d.zmms)
    (hs : d'.status = d.status) (hdf : d'.df = d.df) :
    R Enc.enc hints ⟨d', pc'⟩ { σ with regs := M, mem := wrN n σ.mem y v } ∧
      Frame ⟨d, pc⟩ σ { σ with regs := M, mem := wrN n σ.mem y v } ∧
      SameDom ⟨d, pc⟩ ⟨d', pc'⟩ := by
  obtain ⟨f, hf, -⟩ := hR.flags
  have hf' : M.get? .rflags = some f := hfl.trans hf
  refine ⟨?_, frame_of_storeN hwin rfl hoth hf hf' rfl, sameDom_storeN hwin hd⟩
  refine R.of_storeN hn hR he hwin hd rfl ⟨hgpr, ?_⟩ (FlagsAgree.keep hR.flags hs hdf hfl)
    ⟨hrip, hcan⟩ (hR.mode.of_regs hoth hf hf' rfl)
  rw [hzm, hz]; exact hR.regs.2

omit [SailChoice] [Host] in
theorem bytes_cases (w : Width) : w.bytes = 1 ∨ w.bytes = 2 ∨ w.bytes = 4 ∨ w.bytes = 8 := by
  cases w <;> simp

omit [SailChoice] [Host] in
theorem ofInt_toInt_bytes (w : Width) (x : Int) :
    (BitVec.ofInt w.bits x).toInt = (BitVec.ofInt (8 * w.bytes) x).toInt := by
  cases w <;> rfl

/-- The model's decode of a string instruction at directive `k`, from `R`. -/
theorem str_decode {k : Nat} {aw w : Width} {i : Instr} (haw : aw = .W64 ∨ aw = .W32)
    (rep : Bool) (op8 : Nat)
    (hi : ∀ L a h, Enc.encodeAt L a h i = Enc.stringOp op8 w aw h rep >>= Enc.firstFit L a)
    (hop : opB (BitVec.ofNat 8 op8) w = 0xA4#8 ∨ opB (BitVec.ofNat 8 op8) w = 0xA5#8 ∨
        opB (BitVec.ofNat 8 op8) w = 0xAA#8 ∨ opB (BitVec.ofNat 8 op8) w = 0xAB#8)
    (hk : Host.prog[k]? = some (.instr i : Directive)) (he : Encodable Enc.enc hints)
    {d : MachineData} {σ : XState} (hR : R Enc.enc hints ⟨d, Host.addrOf k⟩ σ) :
    ∃ rf : Bool, Canonical (Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec ∧
      (x86_fetch_decode_execute ()).run σ =
        (one_byte_opcode_execute .Mode_64bit ((Host.addrOf k).toBitVec.setWidth 48)
          ((Host.addrOf k + .ofNat (Host.layout.instrSize k)).toBitVec.setWidth 48)
          (pfStr (psB aw w rep rf) (opB (BitVec.ofNat 8 op8) w)
            ((psB aw w rep rf).length + (rxB w).length))
          (if rxB w = [] then 0#8 else 0x48#8) (opB (BitVec.ofNat 8 op8) w) 0#8 0#8).run σ := by
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk rfl he hR
  have hmap := enc_string haw rep op8 hi hbs
  have hl : bs.length = (psB aw w rep (ctxAt Enc.enc hints k).hint.repFirst ++ rxB w ++
      [opB (BitVec.ofNat 8 op8) w]).length := by
    rw [← hmap, List.length_map]
  refine ⟨(ctxAt Enc.enc hints k).hint.repFirst, ?_, ?_⟩
  · have := hcan bs.length (Nat.le_refl _)
    rwa [hlen, ← toBitVec_add_ofNat] at this
  · have hf := str_fetch hR.mode hR.pc.1 (psB_mem aw w rep _) (psB_len aw w rep _) (rxB_cases w)
      hop (bytes_map hmap hbytes) (fun j hj => hcan j (by rw [hl]; exact hj)) (by
        obtain ⟨-, -, h, -⟩ := psB_fold aw w rep (ctxAt Enc.enc hints k).hint.repFirst
        rcases haw with rfl | rfl <;> simp [h])
    rw [hf, ← hl, hlen, toBitVec_add_ofNat]

omit [SailChoice] [Host] in
theorem opB_movs (w : Width) : opB (BitVec.ofNat 8 0xa4) w = 0xA4#8 ∨ opB (BitVec.ofNat 8 0xa4) w = 0xA5#8 := by
  cases w <;> decide

omit [Host] in
theorem dispatch_movs (w : Width) (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex (opB (BitVec.ofNat 8 0xa4) w) modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_movs pm sr tr pf rex (opB (BitVec.ofNat 8 0xa4) w) modrm sib) := by
  rcases opB_movs w with h | h <;> rw [h]
  · exact dispatch_A4 ..
  · exact dispatch_A5 ..

omit [SailChoice] [Host] in
theorem post_helper {A B C : Prop} {d d₁ d' : MachineData} {pc pc' pc'' : Int64}
    (h : A ∧ B ∧ SameDom ⟨d, pc⟩ ⟨d', pc'⟩) (hd : d'.dmem = d₁.dmem) (hC : C) :
    A ∧ B ∧ SameDom ⟨d, pc⟩ ⟨d₁, pc''⟩ ∧ C :=
  ⟨h.1, h.2.1, fun a => by have := h.2.2 a; rwa [hd] at this, hC⟩

/-- One `movs` iteration. -/
theorem movs_iter {k : Nat} {aw w : Width} {rep : Bool} (haw : aw = .W64 ∨ aw = .W32)
    (hk : Host.prog[k]? = some (.instr (.regular aw w (.movs rep)) : Directive))
    (he : Encodable Enc.enc hints) {d : MachineData} {σ : XState}
    (hR : R Enc.enc hints ⟨d, Host.addrOf k⟩ σ)
    (hcnt : rep = true → ptrOf (aOf aw) (d.regs.get64 .rcx) ≠ 0)
    {K : MachineData → Effects} {P : MachineState → Prop}
    (hK : (movsStep aw w (strDelta w.bytes d.df) d K).All P) :
    ∃ d₁ σ₁, (K d₁).All P ∧ runN 1 σ = some σ₁ ∧
      R Enc.enc hints ⟨if rep then @MachineData.stepString ⟨aw⟩ d₁ .rcx (-1) else d₁,
        if rep then Host.addrOf k else Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ σ₁ ∧
      Frame ⟨d, Host.addrOf k⟩ σ σ₁ ∧ SameDom ⟨d, Host.addrOf k⟩ ⟨d₁, Host.addrOf k⟩ ∧
      d₁.regs.get64 .rcx = d.regs.get64 .rcx ∧ d₁.df = d.df := by
  -- Kraken
  simp only [movsStep, stringPtr_eq haw] at hK
  obtain ⟨bs1, hl1, hK1⟩ := loadW_all hK
  obtain ⟨⟨bs2, hl2⟩, hK2⟩ := storeW_all hK1
  rw [stepString_eq haw, stepString_eq haw] at hK2
  dsimp only at hK2
  -- model
  obtain ⟨rf, hnext, hfde⟩ := str_decode (hints := hints) haw rep 0xa4
    (fun _ _ _ => rfl) (by rcases opB_movs w with h | h <;> simp [h]) hk he hR
  obtain ⟨hlck, hseg, hadr, hrep, hopr⟩ := psB_fold aw w rep rf
  obtain ⟨fl, hfl, -, -, -, -, -, -, hdf⟩ := hR.flags
  have hm := hR.mode
  obtain ⟨hcs, hms⟩ := MemAgree.loadN hR.dmem hl1
  have hcd := (MemAgree.loadN hR.dmem hl2).1
  have hwin := mem_of_loadBytesN hl2
  have ha := aOf_cases haw
  have hadr' : _get_prefixes_adr (pfStr (psB aw w rep rf) (opB 164#8 w)
      ((psB aw w rep rf).length + (rxB w).length)) = if aOf aw = 4 then 0x67#8 else 0#8 := by
    rw [pfStr_adr, hadr]; rcases haw with rfl | rfl <;> simp [aOf]
  have hrun := movs_run hm hR.pc.1 (aOf aw) ha w.bytes (bytes_cases w) (by rw [pfStr_seg, hseg]; rfl)
    hadr' rep (by rw [pfStr_rep, hrep]) (hsz_movs w _ (by rw [pfStr_opr, hopr]) σ)
    (hR.regs.1 .rcx) (hR.regs.1 .rsi) (hR.regs.1 .rdi) hcnt hcs _ hms hcd hfl
    ((Host.addrOf k).toBitVec.setWidth 48) hnext
  rw [dispatch_movs] at hfde
  simp only [run_bind, pfStr_lck, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    run_pure, hrun] at hfde
  rw [hdf] at hfde
  refine ⟨_, _, hK2, runN_one hfde, ?_⟩
  have hv : (BitVec.ofInt w.bits (Int.ofBytes bs1)).toInt =
      (rbAcc w.bytes (fun j => (bs1[j]?.getD 0).toBitVec) w.bytes).toInt := by
    rw [rbAccN_ofBytes, ofInt_toInt_bytes]
  have hn8 : w.bytes ≤ 8 := by rcases bytes_cases w with h | h | h | h <;> omega
  have hrip := hR.pc.1
  have hzm : ∀ M : RegFile, ∀ r : Reg64, ∀ v, (gprSet M r v).get? .zmms = M.get? .zmms :=
    fun M r v => get?_zmms_gprSet M r v
  cases rep
  · simp only [Bool.false_eq_true, ↓reduceIte] at hfde ⊢
    refine post_helper (sim_strpost hn8 hR he hwin (v := rbAcc w.bytes _ w.bytes) _ ?_ ?_ ?_ ?_ ?_
      hnext ?_ rfl rfl rfl) rfl (by simp [get64_set64_ne])
    · intro q
      cases q <;> simp [gprGet?_gprSet_self, gprGet?_gprSet_ne, get64_set64_self,
          get64_set64_ne, gprGet?_insert_rip, hR.regs.1 _]
    · intro r hr
      rw [get?_gprSet_ne_gpr _ _ _ (gpr_ne_of_not_tracked hr _).symm,
        get?_gprSet_ne_gpr _ _ _ (gpr_ne_of_not_tracked hr _).symm,
        get?_insert_ne (Model.not_tracked_ne hr).2.symm]
    · simp [get?_gprSet_rflags, get?_insert_ne]
    · simp [hzm, get?_insert_ne]
    · rw [get?_gprSet_ne_gpr _ _ _ (by decide), get?_gprSet_ne_gpr _ _ _ (by decide),
        Std.ExtDHashMap.get?_insert_self]
    · simp only [hv]
  · simp only [↓reduceIte, stepString_eq haw] at hfde ⊢
    refine post_helper (sim_strpost hn8 hR he hwin (v := rbAcc w.bytes _ w.bytes) _ ?_ ?_ ?_ ?_ ?_
      hR.pc.2 ?_ rfl rfl rfl) rfl (by simp [get64_set64_ne])
    · intro q
      cases q <;> simp [gprGet?_gprSet_self, gprGet?_gprSet_ne, get64_set64_self,
          get64_set64_ne, hR.regs.1 _]
    · intro r hr
      rw [get?_gprSet_ne_gpr _ _ _ (gpr_ne_of_not_tracked hr _).symm,
        get?_gprSet_ne_gpr _ _ _ (gpr_ne_of_not_tracked hr _).symm,
        get?_gprSet_ne_gpr _ _ _ (gpr_ne_of_not_tracked hr _).symm]
    · simp [get?_gprSet_rflags]
    · simp [hzm]
    · rw [get?_gprSet_ne_gpr _ _ _ (by decide), get?_gprSet_ne_gpr _ _ _ (by decide),
        get?_gprSet_ne_gpr _ _ _ (by decide), hrip]
    · simp only [hv]

omit [SailChoice] [Host] in
theorem opB_stos (w : Width) : opB (BitVec.ofNat 8 0xaa) w = 0xAA#8 ∨ opB (BitVec.ofNat 8 0xaa) w = 0xAB#8 := by
  cases w <;> decide

omit [Host] in
theorem dispatch_stos (w : Width) (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex (opB (BitVec.ofNat 8 0xaa) w) modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_stos pm sr tr pf rex (opB (BitVec.ofNat 8 0xaa) w) modrm sib) := by
  rcases opB_stos w with h | h <;> rw [h]
  · exact dispatch_AA ..
  · exact dispatch_AB ..

omit [SailChoice] [Host] in
theorem get_low_toInt (m : Reg64s) (r : Reg64) (w : Width) :
    (m.get (.low r w)).toInt = ((m.get64 r).setWidth (8 * w.bytes)).toInt := by
  cases w
  · rw [Sim.AluImm.get_low8]; rfl
  · rw [Sim.NarrowMem.get_low16]; rfl
  · rw [get_low32]; rfl
  · rw [get_low64]; simp

/-- One `stos` iteration. -/
theorem stos_iter {k : Nat} {aw w : Width} {rep : Bool} (haw : aw = .W64 ∨ aw = .W32)
    (hk : Host.prog[k]? = some (.instr (.regular aw w (.stos rep)) : Directive))
    (he : Encodable Enc.enc hints) {d : MachineData} {σ : XState}
    (hR : R Enc.enc hints ⟨d, Host.addrOf k⟩ σ)
    (hcnt : rep = true → ptrOf (aOf aw) (d.regs.get64 .rcx) ≠ 0)
    {K : MachineData → Effects} {P : MachineState → Prop}
    (hK : (stosStep aw w (strDelta w.bytes d.df) d K).All P) :
    ∃ d₁ σ₁, (K d₁).All P ∧ runN 1 σ = some σ₁ ∧
      R Enc.enc hints ⟨if rep then @MachineData.stepString ⟨aw⟩ d₁ .rcx (-1) else d₁,
        if rep then Host.addrOf k else Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ σ₁ ∧
      Frame ⟨d, Host.addrOf k⟩ σ σ₁ ∧ SameDom ⟨d, Host.addrOf k⟩ ⟨d₁, Host.addrOf k⟩ ∧
      d₁.regs.get64 .rcx = d.regs.get64 .rcx ∧ d₁.df = d.df := by
  -- Kraken
  simp only [stosStep, stringPtr_eq haw] at hK
  obtain ⟨⟨bs2, hl2⟩, hK2⟩ := storeW_all hK
  rw [stepString_eq haw] at hK2
  dsimp only at hK2
  -- model
  obtain ⟨rf, hnext, hfde⟩ := str_decode (hints := hints) haw rep 0xaa
    (fun _ _ _ => rfl) (by rcases opB_stos w with h | h <;> simp [h]) hk he hR
  obtain ⟨hlck, hseg, hadr, hrep, hopr⟩ := psB_fold aw w rep rf
  obtain ⟨fl, hfl, -, -, -, -, -, -, hdf⟩ := hR.flags
  have hm := hR.mode
  have hcd := (MemAgree.loadN hR.dmem hl2).1
  have hwin := mem_of_loadBytesN hl2
  have ha := aOf_cases haw
  have hadr' : _get_prefixes_adr (pfStr (psB aw w rep rf) (opB 170#8 w)
      ((psB aw w rep rf).length + (rxB w).length)) = if aOf aw = 4 then 0x67#8 else 0#8 := by
    rw [pfStr_adr, hadr]; rcases haw with rfl | rfl <;> simp [aOf]
  have hrun := stos_run hm hR.pc.1 (aOf aw) ha w.bytes (bytes_cases w) (by rw [pfStr_seg, hseg]; rfl)
    hadr' rep (by rw [pfStr_rep, hrep]) (hsz_stos w _ (by rw [pfStr_opr, hopr]) σ)
    (hR.regs.1 .rax) (hR.regs.1 .rcx) (hR.regs.1 .rdi) hcnt hcd hfl
    ((Host.addrOf k).toBitVec.setWidth 48) hnext
  rw [dispatch_stos] at hfde
  simp only [run_bind, pfStr_lck, hlck, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    run_pure, hrun] at hfde
  rw [hdf] at hfde
  refine ⟨_, _, hK2, runN_one hfde, ?_⟩
  have hv : (d.regs.get (.low .rax w)).toInt =
      ((d.regs.get64 .rax).setWidth (8 * w.bytes)).toInt := get_low_toInt _ _ _
  have hn8 : w.bytes ≤ 8 := by rcases bytes_cases w with h | h | h | h <;> omega
  have hrip := hR.pc.1
  have hzm : ∀ M : RegFile, ∀ r : Reg64, ∀ v, (gprSet M r v).get? .zmms = M.get? .zmms :=
    fun M r v => get?_zmms_gprSet M r v
  cases rep
  · simp only [Bool.false_eq_true, ↓reduceIte] at hfde ⊢
    refine post_helper (sim_strpost hn8 hR he hwin
      (v := (d.regs.get64 .rax).setWidth (8 * w.bytes)) _ ?_ ?_ ?_ ?_ ?_
      hnext ?_ rfl rfl rfl) rfl (by simp [get64_set64_ne])
    · intro q
      cases q <;> simp [gprGet?_gprSet_self, gprGet?_gprSet_ne, get64_set64_self,
          get64_set64_ne, gprGet?_insert_rip, hR.regs.1 _]
    · intro r hr
      rw [get?_gprSet_ne_gpr _ _ _ (gpr_ne_of_not_tracked hr _).symm,
        get?_insert_ne (Model.not_tracked_ne hr).2.symm]
    · simp [get?_gprSet_rflags, get?_insert_ne]
    · simp [hzm, get?_insert_ne]
    · rw [get?_gprSet_ne_gpr _ _ _ (by decide), Std.ExtDHashMap.get?_insert_self]
    · simp only [hv]
  · simp only [↓reduceIte, stepString_eq haw] at hfde ⊢
    refine post_helper (sim_strpost hn8 hR he hwin
      (v := (d.regs.get64 .rax).setWidth (8 * w.bytes)) _ ?_ ?_ ?_ ?_ ?_
      hR.pc.2 ?_ rfl rfl rfl) rfl (by simp [get64_set64_ne])
    · intro q
      cases q <;> simp [gprGet?_gprSet_self, gprGet?_gprSet_ne, get64_set64_self,
          get64_set64_ne, hR.regs.1 _]
    · intro r hr
      rw [get?_gprSet_ne_gpr _ _ _ (gpr_ne_of_not_tracked hr _).symm,
        get?_gprSet_ne_gpr _ _ _ (gpr_ne_of_not_tracked hr _).symm]
    · simp [get?_gprSet_rflags]
    · simp [hzm]
    · rw [get?_gprSet_ne_gpr _ _ _ (by decide), get?_gprSet_ne_gpr _ _ _ (by decide), hrip]
    · simp only [hv]

end Post

end KrakenRefinement.Sim.Rep
