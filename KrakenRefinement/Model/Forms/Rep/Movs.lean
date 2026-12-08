import KrakenRefinement.Model.Forms.Rep.Mem

/-!
# String instructions, model side: one `x86_movs` step
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Model.Rep

variable [SailChoice]

omit [SailChoice] in
theorem regOfIdx_1 : regOfIdx 1#4 = .rcx := rfl
omit [SailChoice] in
theorem regOfIdx_6 : regOfIdx 6#4 = .rsi := rfl
omit [SailChoice] in
theorem regOfIdx_7 : regOfIdx 7#4 = .rdi := rfl

omit [SailChoice] in
theorem modrm0 : _get_modr_m_mod 0#8 = 0#2 ∧ _get_modr_m_r_m 0#8 = 0#3 := ⟨rfl, rfl⟩

omit [SailChoice] in
theorem get?_gprSet_rflags (m : Std.ExtDHashMap Register RegisterType) (r : Reg64)
    (v : BitVec 64) : (gprSet m r v).get? .rflags = m.get? .rflags :=
  get?_gprSet_of_not_gpr m r v (fun q => by cases q <;> decide)

omit [SailChoice] in
theorem get?_gprSet_log (m : Std.ExtDHashMap Register RegisterType) (r : Reg64)
    (v : BitVec 64) : (gprSet m r v).get? .log_register_writes = m.get? .log_register_writes :=
  get?_gprSet_of_not_gpr m r v (fun q => by cases q <;> decide)

theorem write_rgfi_size4_run' (i : BitVec 4) (v : BitVec 64) (rex : BitVec 8) {σ : XState}
    (hlog : σ.regs.get? .log_register_writes = some false) :
    (write_rgfi_size 4#4 i v rex).run σ =
      .ok () { σ with regs := gprSet σ.regs (regOfIdx i) ((v.setWidth 32).setWidth 64) } :=
  write_rgfi_size4_run i v rex hlog

omit [SailChoice] in
theorem natInt1 : ((1 : Nat) : Int) = 1 := rfl
omit [SailChoice] in
theorem natInt2 : ((2 : Nat) : Int) = 2 := rfl
omit [SailChoice] in
theorem natInt4 : ((4 : Nat) : Int) = 4 := rfl
omit [SailChoice] in
theorem natInt8 : ((8 : Nat) : Int) = 8 := rfl

theorem readReg_run_with (r : Register) (σ : XState) (rg : Std.ExtDHashMap Register RegisterType)
    (m : Std.ExtHashMap Nat (BitVec 8)) :
    (readReg r : SailM _).run { σ with regs := rg, mem := m } =
      match rg.get? r with
      | some v => .ok v { σ with regs := rg, mem := m }
      | none => .error .Unreachable { σ with regs := rg, mem := m } :=
  readReg_run' r _

omit [SailChoice] in
theorem sw_64_32 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq; simp

theorem rgfiN_run (i : BitVec 4) {σ : XState} {v : BitVec 64}
    (hv : gprGet? σ.regs (regOfIdx i) = some v) :
    (rgfi (BitVec.toNatInt i)).run σ = .ok v σ := by
  rw [rgfi_run, hv]

omit [SailChoice] in
theorem trunc_zext65 (x : BitVec 64) :
    Sail.BitVec.truncate (Sail.BitVec.zeroExtend x 65) 64 = x := by
  apply BitVec.eq_of_toNat_eq
  simp [Sail.BitVec.truncate, Sail.BitVec.zeroExtend]

omit [SailChoice] in
theorem trunc_sext65 (x : BitVec 64) :
    Sail.BitVec.truncate (Sail.BitVec.signExtend x 65) 64 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Sail.BitVec.truncate, Sail.BitVec.signExtend, BitVec.getLsbD_signExtend, hi]
  intro; omega

theorem rgfi6_run {σ : XState} {v : BitVec 64} (hv : gprGet? σ.regs .rsi = some v) :
    (rgfi 6).run σ = .ok v σ := rgfiN_run 6#4 hv

theorem rgfi7_run {σ : XState} {v : BitVec 64} (hv : gprGet? σ.regs .rdi = some v) :
    (rgfi 7).run σ = .ok v σ := rgfiN_run 7#4 hv

theorem write_rgfi6_run (v : BitVec 64) {σ : XState}
    (hlog : σ.regs.get? .log_register_writes = some false) :
    (write_rgfi 6 v).run σ = .ok () { σ with regs := gprSet σ.regs .rsi v } :=
  write_rgfi_run 6#4 v hlog

theorem write_rgfi7_run (v : BitVec 64) {σ : XState}
    (hlog : σ.regs.get? .log_register_writes = some false) :
    (write_rgfi 7 v).run σ = .ok () { σ with regs := gprSet σ.regs .rdi v } :=
  write_rgfi_run 7#4 v hlog

theorem write_rgfi_size8_run' (i : BitVec 4) (v : BitVec 64) (rex : BitVec 8) {σ : XState}
    (hlog : σ.regs.get? .log_register_writes = some false) :
    (write_rgfi_size 8#4 i v rex).run σ = .ok () { σ with regs := gprSet σ.regs (regOfIdx i) v } :=
  write_rgfi_size8_run i v rex hlog

omit [SailChoice] in
theorem canon_sext {v : BitVec 64} (hv : Canonical v) :
    decide (-(2 ^ 47 : Int) ≤ (Sail.BitVec.signExtend v 65).toInt ∧
      (Sail.BitVec.signExtend v 65).toInt < 2 ^ 47) = true := by
  rw [Sail.BitVec.signExtend, BitVec.toInt_signExtend_of_le (by omega)]
  simpa using (canonical_iff v).1 hv

theorem raxN_run (n : Nat) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) {σ : XState} {va : BitVec 64}
    (hax : gprGet? σ.regs .rax = some va) :
    (rgfi_size (bits_of_int (n : Int) 4) 0#4 0#8).run σ = .ok ((va.setWidth (8 * n)).setWidth 64) σ := by
  rcases hn with rfl | rfl | rfl | rfl
  · rw [natInt1, AluImm.rgfi_size1_low_run 0#4 0#8 σ (.inr (by decide))]; rw [show regOfIdx 0#4 = .rax from rfl, hax]
  · rw [natInt2, rgfi_size2_run]; rw [show regOfIdx 0#4 = .rax from rfl, hax]
  · rw [natInt4, rgfi_size4_run]; rw [show regOfIdx 0#4 = .rax from rfl, hax]
  · rw [natInt8, rgfi_size8_run]; rw [show regOfIdx 0#4 = .rax from rfl, hax]; simp

omit [SailChoice] in
theorem stv (n : Nat) (hn : n ≤ 8) (va : BitVec 64) :
    (Sail.BitVec.zeroExtend ((va.setWidth (8 * n)).setWidth 64) 128).setWidth (8 * n) =
      va.setWidth (8 * n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Sail.BitVec.zeroExtend, BitVec.getLsbD_setWidth]
  simp [hi, show i < 64 by omega, show i < 128 by omega]

/-- `x86_movs` with a nonzero count or without `rep`. -/
theorem movs_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (a : Nat) (ha : a = 4 ∨ a = 8) (n : Nat)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) {op rex : BitVec 8} {pf : BitVec 52}
    (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = if a = 4 then 0x67#8 else 0#8)
    (rep : Bool) (hrep : _get_prefixes_rep pf = if rep then 0xF3#8 else 0#8)
    (hsz : (select_operand_size .Mode_64bit (0xA4#8 == op) rex false pf false false false).run σ
      = .ok (n : Int) σ)
    {vc vs vd : BitVec 64} (hc : gprGet? σ.regs .rcx = some vc)
    (hs : gprGet? σ.regs .rsi = some vs) (hd : gprGet? σ.regs .rdi = some vd)
    (hcnt : rep = true → ptrOf a vc ≠ 0)
    (hcs : ∀ k < n, Canonical (ptrOf a vs + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hm : ∀ k < n, σ.mem[memKey (ptrOf a vs + BitVec.ofNat 64 k)]? = some (f k))
    (hcd : ∀ k < n, Canonical (ptrOf a vd + BitVec.ofNat 64 k))
    {fl : BitVec 32} (hfl : σ.regs.get? .rflags = some fl)
    (sr : BitVec 48) {next : BitVec 64} (hnext : Canonical next) :
    (x86_movs .Mode_64bit sr (next.setWidth 48) pf rex op 0#8 0#8).run σ = .ok ()
      { σ with
        mem := wrN n σ.mem (ptrOf a vd) (rbAcc n f n)
        regs := gprSet (gprSet (if rep then gprSet σ.regs .rcx (ptrStep a vc (-1))
            else σ.regs.insert .rip next) .rsi (ptrStep a vs (strDelta n fl[10])))
          .rdi (ptrStep a vd (strDelta n fl[10])) } := by
  have hlog := h.log_register_writes
  have hfl' : (σ.regs.insert .rip next).get? .rflags = some fl := by
    rw [get?_insert_ne (by decide)]; exact hfl
  have hlog' : (σ.regs.insert .rip next).get? .log_register_writes = some false := by
    rw [get?_insert_ne (by decide)]; exact hlog
  have hsel : (select_address_size .Mode_64bit (some pf)).run σ = .ok (a : Int) σ := by
    rcases ha with rfl | rfl <;> simp [select_address_size, hadr, in_64bit_mode]
  have hcnt' : ((_get_prefixes_rep pf == 0xF3#8) && (ptrOf a vc == 0#64)) = false := by
    cases rep <;> simp_all
  have hseg3 := select_segment_register_str hseg (by rcases ha with rfl | rfl <;> simp [hadr]) σ
  have hsrc := rme_sizeN_run h hrip n hn hcs f hm 3 rfl ":R"
  have hwr := wme_sizeN_run h hrip n hn hcd 0 rfl
  have hn8 : (n : Int).toNat = n := rfl
  simp only [x86_movs, run_bind, hsel, rgfi_sizeA_run a ha 1#4 rex (σ := σ) hc, hcnt',
    Bool.false_eq_true, ↓reduceIte, hsz, alignment_checking_enabled_p_run h, hseg3,
    run_pure, hn8]
  rcases ha with rfl | rfl
  · simp only [ptrOf, ↓reduceIte] at hcnt hcs hm hcd hsrc hwr ⊢
    simp only [show ((4 : Nat) : Int) = 4 from rfl, Int.reduceBEq, Bool.or_true, Bool.not_true,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, rgfi_size4_run, hs, hd, run_bind, run_pure,
      canonical_address_p_run, alignment_checking_enabled_p_run h, trunc_zext65, hseg3,
      regOfIdx_1, regOfIdx_6, regOfIdx_7, Int.toNat_natCast, hsrc, hwr, modrm0.1, modrm0.2,
      write_rgfi_size4_run, hlog, get?_gprSet_rflags, get?_gprSet_log, readReg_run hfl,
      df_beq, hrep, cnt4_dec, write_iptr_run hnext, get?_insert_ne]
    cases rep <;> cases hdf : fl[10] <;> rcases hn with rfl | rfl | rfl | rfl <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, run_bind, run_pure,
      ptr4_next, strDelta, val_setWidth, write_rgfi_size4_run, hlog, get?_gprSet_log,
      write_rgfi_size4_run, regOfIdx_6, regOfIdx_7, BitVec.reduceBEq, natInt1, natInt2, natInt4, natInt8,
      readReg_run hfl, get?_gprSet_rflags, get?_insert_ne, df_beq, hdf, Bool.cond_true, Bool.cond_false,
      write_iptr_run hnext, readReg_run_with, hfl', hfl, hlog', write_rgfi_size4_run']
    all_goals rw [readReg_run_with]
    all_goals simp only [hfl', hfl, get?_gprSet_rflags, df_beq, hdf, Bool.not_false, Bool.not_true,
      ↓reduceIte, Bool.false_eq_true, ptr4_next, write_rgfi_size4_run', hlog', hlog, get?_gprSet_log,
      run_bind, run_pure, val_setWidth, strDelta, regOfIdx_6, regOfIdx_7, BitVec.reduceBEq,
      Nat.reduceLeDiff, sw_64_32, ptrStep, regOfIdx_1, cnt4_dec, natInt1, natInt2, natInt4, natInt8]

  · have hcs0 : Canonical vs := by simpa [ptrOf] using hcs 0 (by rcases hn with rfl | rfl | rfl | rfl <;> decide)
    have hcd0 : Canonical vd := by simpa [ptrOf] using hcd 0 (by rcases hn with rfl | rfl | rfl | rfl <;> decide)
    simp only [ptrOf, Nat.reduceEqDiff, ↓reduceIte, Int.toNat_natCast] at hcnt hcs hm hcd hsrc hwr ⊢
    simp only [natInt8, Int.reduceBEq, Bool.or_self, Bool.not_false, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, rgfi_size8_run, hs, hd, run_bind, run_pure, rgfi6_run hs,
      rgfi7_run hd, canonical_address_p_run, canon_sext hcs0, canon_sext hcd0, Bool.not_true,
      alignment_checking_enabled_p_run h, trunc_sext65, hseg3,
      regOfIdx_1, regOfIdx_6, regOfIdx_7, hsrc, hwr, modrm0.1, modrm0.2,
      hlog, get?_gprSet_rflags, get?_gprSet_log,
      df_beq, hrep, cnt8_dec, write_iptr_run hnext]
    cases rep <;> cases hdf : fl[10] <;> rcases hn with rfl | rfl | rfl | rfl <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, run_bind, run_pure,
      strDelta, val_setWidth, hlog, get?_gprSet_log, natInt8, write_rgfi_size8_run',
      write_rgfi_size8_run,
      regOfIdx_1, regOfIdx_6, regOfIdx_7, BitVec.reduceBEq, natInt1, natInt2, natInt4,
      get?_gprSet_rflags, get?_insert_ne, df_beq, hdf, Bool.cond_true, Bool.cond_false,
      write_iptr_run hnext, hfl', hfl, hlog', cnt8_dec]
    all_goals rw [readReg_run_with]
    all_goals simp only [hfl', hfl, get?_gprSet_rflags, df_beq, hdf, Bool.not_false, Bool.not_true,
      ↓reduceIte, Bool.false_eq_true, ptr8_next hcs0, ptr8_next hcd0, write_rgfi6_run,
      write_rgfi7_run, hlog', hlog, get?_gprSet_log, Int.reduceLE, Int.reduceNeg,
      run_bind, run_pure, val_setWidth, strDelta, regOfIdx_6, regOfIdx_7, BitVec.reduceBEq,
      Nat.reduceLeDiff, ptrStep, regOfIdx_1, cnt8_dec, natInt1, natInt2, natInt4, natInt8,
      Nat.reduceEqDiff]

/-- `x86_stos` with a nonzero count or without `rep`. -/
theorem stos_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (a : Nat) (ha : a = 4 ∨ a = 8) (n : Nat)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) {op rex : BitVec 8} {pf : BitVec 52}
    (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = if a = 4 then 0x67#8 else 0#8)
    (rep : Bool) (hrep : _get_prefixes_rep pf = if rep then 0xF3#8 else 0#8)
    (hsz : (select_operand_size .Mode_64bit (0xAA#8 == op) rex false pf false false false).run σ
      = .ok (n : Int) σ)
    {va vc vd : BitVec 64} (hax : gprGet? σ.regs .rax = some va) (hc : gprGet? σ.regs .rcx = some vc)
    (hd : gprGet? σ.regs .rdi = some vd)
    (hcnt : rep = true → ptrOf a vc ≠ 0)
    (hcd : ∀ k < n, Canonical (ptrOf a vd + BitVec.ofNat 64 k))
    {fl : BitVec 32} (hfl : σ.regs.get? .rflags = some fl)
    (sr : BitVec 48) {next : BitVec 64} (hnext : Canonical next) :
    (x86_stos .Mode_64bit sr (next.setWidth 48) pf rex op 0#8 0#8).run σ = .ok ()
      { σ with
        mem := wrN n σ.mem (ptrOf a vd) (va.setWidth (8 * n))
        regs := gprSet (if rep then gprSet σ.regs .rcx (ptrStep a vc (-1))
            else σ.regs.insert .rip next) .rdi (ptrStep a vd (strDelta n fl[10])) } := by
  have hlog := h.log_register_writes
  have hfl' : (σ.regs.insert .rip next).get? .rflags = some fl := by
    rw [get?_insert_ne (by decide)]; exact hfl
  have hlog' : (σ.regs.insert .rip next).get? .log_register_writes = some false := by
    rw [get?_insert_ne (by decide)]; exact hlog
  have hsel : (select_address_size .Mode_64bit (some pf)).run σ = .ok (a : Int) σ := by
    rcases ha with rfl | rfl <;> simp [select_address_size, hadr, in_64bit_mode]
  have hcnt' : ((_get_prefixes_rep pf == 0xF3#8) && (ptrOf a vc == 0#64)) = false := by
    cases rep <;> simp_all
  have hseg3 := select_segment_register_str hseg (by rcases ha with rfl | rfl <;> simp [hadr]) σ
  have hsrc := raxN_run n hn hax
  have hwr := wme_sizeN_run h hrip n hn hcd 0 rfl
  have hn8 : (n : Int).toNat = n := rfl
  simp only [x86_stos, run_bind, hsel, rgfi_sizeA_run a ha 1#4 rex (σ := σ) hc, hcnt',
    Bool.false_eq_true, ↓reduceIte, hsz, alignment_checking_enabled_p_run h, hseg3,
    run_pure, hn8]
  rcases ha with rfl | rfl
  · simp only [ptrOf, ↓reduceIte] at hcnt hcd hsrc hwr ⊢
    simp only [show ((4 : Nat) : Int) = 4 from rfl, Int.reduceBEq, Bool.or_true, Bool.not_true,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, rgfi_size4_run, hd, run_bind, run_pure,
      canonical_address_p_run, alignment_checking_enabled_p_run h, trunc_zext65, hseg3,
      regOfIdx_1, regOfIdx_6, regOfIdx_7, Int.toNat_natCast, hsrc, hwr, modrm0.1, modrm0.2,
      write_rgfi_size4_run, hlog, get?_gprSet_rflags, get?_gprSet_log, readReg_run hfl,
      df_beq, hrep, cnt4_dec, write_iptr_run hnext, get?_insert_ne]
    cases rep <;> cases hdf : fl[10] <;> rcases hn with rfl | rfl | rfl | rfl <;>
    simp only [natInt1, natInt2, natInt4, natInt8] at hsrc <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, run_bind, run_pure,
      ptr4_next, strDelta, stv, write_rgfi_size4_run, hlog, get?_gprSet_log,
      write_rgfi_size4_run, regOfIdx_6, regOfIdx_7, BitVec.reduceBEq, natInt1, natInt2, natInt4, natInt8,
      readReg_run hfl, get?_gprSet_rflags, get?_insert_ne, df_beq, hdf, Bool.cond_true, Bool.cond_false,
      write_iptr_run hnext, readReg_run_with, hfl', hfl, hlog', write_rgfi_size4_run']
    all_goals rw [readReg_run_with]
    all_goals simp only [hfl', hfl, get?_gprSet_rflags, df_beq, hdf, Bool.not_false, Bool.not_true,
      ↓reduceIte, Bool.false_eq_true, ptr4_next, write_rgfi_size4_run', hlog', hlog, get?_gprSet_log,
      run_bind, run_pure, stv, strDelta, regOfIdx_6, regOfIdx_7, BitVec.reduceBEq,
      Nat.reduceLeDiff, sw_64_32, ptrStep, regOfIdx_1, cnt4_dec, natInt1, natInt2, natInt4, natInt8]

  · have hcd0 : Canonical vd := by simpa [ptrOf] using hcd 0 (by rcases hn with rfl | rfl | rfl | rfl <;> decide)
    simp only [ptrOf, Nat.reduceEqDiff, ↓reduceIte, Int.toNat_natCast] at hcnt hcd hsrc hwr ⊢
    simp only [natInt8, Int.reduceBEq, Bool.or_self, Bool.not_false, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, rgfi_size8_run, hd, run_bind, run_pure, 
      rgfi7_run hd, canonical_address_p_run, canon_sext hcd0, Bool.not_true,
      alignment_checking_enabled_p_run h, trunc_sext65, hseg3,
      regOfIdx_1, regOfIdx_6, regOfIdx_7, hsrc, hwr, modrm0.1, modrm0.2,
      hlog, get?_gprSet_rflags, get?_gprSet_log,
      df_beq, hrep, cnt8_dec, write_iptr_run hnext]
    cases rep <;> cases hdf : fl[10] <;> rcases hn with rfl | rfl | rfl | rfl <;>
    simp only [natInt1, natInt2, natInt4, natInt8] at hsrc <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, run_bind, run_pure,
      strDelta, stv, hlog, get?_gprSet_log, natInt8, write_rgfi_size8_run',
      write_rgfi_size8_run,
      regOfIdx_1, regOfIdx_6, regOfIdx_7, BitVec.reduceBEq, natInt1, natInt2, natInt4,
      get?_gprSet_rflags, get?_insert_ne, df_beq, hdf, Bool.cond_true, Bool.cond_false,
      write_iptr_run hnext, hfl', hfl, hlog', cnt8_dec]
    all_goals rw [readReg_run_with]
    all_goals simp only [hfl', hfl, get?_gprSet_rflags, df_beq, hdf, Bool.not_false, Bool.not_true,
      ↓reduceIte, Bool.false_eq_true, ptr8_next hcd0, write_rgfi6_run,
      write_rgfi7_run, hlog', hlog, get?_gprSet_log, Int.reduceLE, Int.reduceNeg,
      run_bind, run_pure, stv, strDelta, regOfIdx_6, regOfIdx_7, BitVec.reduceBEq,
      Nat.reduceLeDiff, ptrStep, regOfIdx_1, cnt8_dec, natInt1, natInt2, natInt4, natInt8,
      Nat.reduceEqDiff]


/-- `x86_movs` under `rep` with a zero count: only `rip` moves on. -/
theorem movs_rep0_run {σ : XState} (h : UserMode64 σ) (a : Nat) (ha : a = 4 ∨ a = 8)
    {op rex : BitVec 8} {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = if a = 4 then 0x67#8 else 0#8)
    (hrep : _get_prefixes_rep pf = 0xF3#8)
    {vc : BitVec 64} (hc : gprGet? σ.regs .rcx = some vc) (hcnt : ptrOf a vc = 0)
    (sr : BitVec 48) {next : BitVec 64} (hnext : Canonical next) :
    (x86_movs .Mode_64bit sr (next.setWidth 48) pf rex op 0#8 0#8).run σ =
      .ok () { σ with regs := σ.regs.insert .rip next } := by
  have hsel : (select_address_size .Mode_64bit (some pf)).run σ = .ok (a : Int) σ := by
    rcases ha with rfl | rfl <;> simp [select_address_size, hadr, in_64bit_mode]
  simp only [x86_movs, run_bind, hsel, rgfi_sizeA_run a ha 1#4 rex (σ := σ) hc, hrep, hcnt,
    BitVec.reduceBEq, beq_self_eq_true, Bool.and_self, ↓reduceIte,
    write_iptr_run hnext h.log_register_writes]

/-- `x86_stos` under `rep` with a zero count: only `rip` moves on. -/
theorem stos_rep0_run {σ : XState} (h : UserMode64 σ) (a : Nat) (ha : a = 4 ∨ a = 8)
    {op rex : BitVec 8} {pf : BitVec 52}
    (hadr : _get_prefixes_adr pf = if a = 4 then 0x67#8 else 0#8)
    (hrep : _get_prefixes_rep pf = 0xF3#8)
    {vc : BitVec 64} (hc : gprGet? σ.regs .rcx = some vc) (hcnt : ptrOf a vc = 0)
    (sr : BitVec 48) {next : BitVec 64} (hnext : Canonical next) :
    (x86_stos .Mode_64bit sr (next.setWidth 48) pf rex op 0#8 0#8).run σ =
      .ok () { σ with regs := σ.regs.insert .rip next } := by
  have hsel : (select_address_size .Mode_64bit (some pf)).run σ = .ok (a : Int) σ := by
    rcases ha with rfl | rfl <;> simp [select_address_size, hadr, in_64bit_mode]
  simp only [x86_stos, run_bind, hsel, rgfi_sizeA_run a ha 1#4 rex (σ := σ) hc, hrep, hcnt,
    BitVec.reduceBEq, beq_self_eq_true, Bool.and_self, ↓reduceIte,
    write_iptr_run hnext h.log_register_writes]

end KrakenRefinement.Model.Rep
