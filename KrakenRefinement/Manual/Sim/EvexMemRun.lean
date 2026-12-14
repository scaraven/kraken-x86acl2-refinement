import KrakenRefinement.Manual.Sim.ExecMemRun
import KrakenRefinement.Manual.Sim.VmovMem

/-!
# Stage P3, pass 2: the 16-, 32- and 64-byte accesses of the EVEX memory forms

The pieces the EVEX `vmovdqu32`/`vmovdqa32` memory cells need beyond the 16-byte ones of
`Manual/Sim/ExecMemRun.lean` and `Sim/Forms/Sse/Mem.lean`:
* Kraken: `loadAvxW_all`, `storeAvxW_all`, `loadAvx`/`storeAvx` at any vector width (the
  16-byte `loadAvx_all`/`storeAvx_all` at every width);
* the store bridge for `n ≤ 64` bytes: `MemAgree.storeN64`, `R.of_storeN64`, `sim_storeN64_ripM`
  (the `n ≤ 8` versions of `Sim/Forms/NarrowMem/MemN.lean` and `Manual/Sim/VmovMem.lean` with
  the wider bound);
* the model: `load_bytes_runW`, `store_bytes_runW`: `load_bytes_from_ea`/`store_bytes_to_ea` at
  16, 32 or 64 bytes in 64-bit mode, with the alignment check on an aligned address or without
  it (`address_aligned_p` masks the address with `nbytes - 1`);
* `execMemM_run_evexLoad`, `execMemM_run_evexStore`: the handler's run on the EVEX forms.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Sse
open KrakenRefinement.Sim KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse

namespace KrakenRefinement.Manual

/-! ## Kraken's accesses at any vector width -/

theorem loadAvxW_all {w : AvxWidth} {d : MachineData} {addr : BitVec 64}
    {ret : w.type → MachineData → Effects} {ca : Bool} {P : MachineState → Prop}
    (h : (d.loadAvx addr w ret ca).All P) :
    (ca = true → isAligned w.bytes addr = true) ∧ ∃ bs, Mem.loadBytes d.dmem addr w.bytes = some bs ∧
      (ret (BitVec.ofInt w.bits (Int.ofBytes bs)) d).All P := by
  unfold MachineData.loadAvx at h
  by_cases hal : (ca && !isAligned w.bytes addr) = true
  · simp only [hal, ↓reduceIte, Effects.All] at h
  · simp only [hal, Bool.false_eq_true, ↓reduceIte, Effects.All_require_read_access] at h
    refine ⟨fun hc => by simpa [hc] using hal, ?_⟩
    simp only [Mem.loadInt] at h
    cases hl : Mem.loadBytes d.dmem addr w.bytes with
    | none => simp [hl, Effects.All] at h
    | some bs => exact ⟨bs, rfl, by simpa [hl] using h⟩

theorem storeAvxW_all {w : AvxWidth} {d : MachineData} {addr : BitVec 64} {v : w.type}
    {ret : MachineData → Effects} {ca : Bool} {P : MachineState → Prop}
    (h : (d.storeAvx addr (w := w) v ret ca).All P) :
    (ca = true → isAligned w.bytes addr = true) ∧
      (∃ bs, Mem.loadBytes d.dmem addr w.bytes = some bs) ∧
      (ret { d with dmem := Mem.storeInt d.dmem addr w.bytes v.toInt }).All P := by
  unfold MachineData.storeAvx at h
  by_cases hal : (ca && !isAligned w.bytes addr) = true
  · simp only [hal, ↓reduceIte, Effects.All] at h
  · simp only [hal, Bool.false_eq_true, ↓reduceIte, Effects.All_require_write_access] at h
    refine ⟨fun hc => by simpa [hc] using hal, ?_⟩
    simp only [Mem.loadInt] at h
    cases hl : Mem.loadBytes d.dmem addr w.bytes with
    | none => simp [hl, Effects.All] at h
    | some bs => exact ⟨⟨bs, rfl⟩, by simpa [hl] using h⟩

/-! ## The store bridge for `n ≤ 64` bytes -/

theorem memKey_add_inj64 (x : BitVec 64) {j k : Nat} (hj : j < 64) (hk : k < 64)
    (h : memKey (x + BitVec.ofNat 64 j) = memKey (x + BitVec.ofNat 64 k)) : j = k := by
  rw [memKey_add_ofNat x (by omega), memKey_add_ofNat x (by omega)] at h
  omega

theorem getElem?_wrN_self64 {n : Nat} (hn : n ≤ 64) (m : Std.ExtHashMap Nat (BitVec 8))
    (x : BitVec 64) (v : BitVec (8 * n)) {j : Nat} (hj : j < n) :
    (wrN n m x v)[memKey (x + BitVec.ofNat 64 j)]? = some (wbByte (n := n) v j) :=
  getElem?_wbMem_self m _ _ n (fun _ ha _ hb => memKey_add_inj64 x (by omega) (by omega)) hj

theorem sub_toNat_lt64_of_eq {a p : BitVec 64} {j : Nat} (hj : j < 64)
    (h : p = a + BitVec.ofNat 64 j) : (p - a).toNat = j := by
  subst h
  rw [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega

theorem MemAgree.storeN64 {n : Nat} (hn : n ≤ 64) {m : DataMem}
    {xm : Std.ExtHashMap Nat (BitVec 8)} {a : BitVec 64} {v : BitVec (8 * n)} (h : MemAgree m xm)
    (hwin : ∀ j < n, a + BitVec.ofNat 64 j ∈ m) :
    MemAgree (Mem.storeInt m a n v.toInt) (wrN n xm a v) := by
  have hcw : ∀ j < n, Canonical (a + BitVec.ofNat 64 j) := fun j hj =>
    (h _ _ (Std.ExtHashMap.getElem?_eq_some_getElem (hwin j hj))).1
  intro p b hp
  rw [getElem?_storeInt m a n (by omega) _ p] at hp
  by_cases hin : (p - a).toNat < n
  · have hpa : p = a + BitVec.ofNat 64 (p - a).toNat := eq_add_of_sub_toNat
    have hb : (Int.toBytes n v.toInt)[(p - a).toNat]? = some b := by
      rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hin)] at hp ⊢
      simpa using hp
    refine ⟨hpa ▸ hcw _ hin, ?_⟩
    rw [hpa, getElem?_wrN_self64 hn xm a v hin, ← toBytesN_toBitVec v hin, hb]
    rfl
  · rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; omega), Option.none_or] at hp
    obtain ⟨hc, hx⟩ := h p b hp
    refine ⟨hc, ?_⟩
    rw [getElem?_wrN_of_ne n xm a v (fun k hk e => hin ?_), hx]
    have := memKey_inj (hcw k hk) hc e
    rw [sub_toNat_lt64_of_eq (by omega) this.symm]; exact hk

variable [SailChoice]

section Host
variable [Host] {E : Encoder} {hints : Nat → E.Hint}

theorem R.of_storeN64 {n : Nat} (hn : n ≤ 64) {s s' : MachineState} {σ σ' : XState}
    (hR : R E hints s σ) (he : Encodable E hints) {a : BitVec 64} {v : BitVec (8 * n)}
    (hwin : ∀ j < n, a + BitVec.ofNat 64 j ∈ s.data.dmem)
    (hd : s'.data.dmem = Mem.storeInt s.data.dmem a n v.toInt) (hm : σ'.mem = wrN n σ.mem a v)
    (hregs : RegsAgree s'.data σ') (hflags : FlagsAgree s'.data σ') (hpc : PcAgree s' σ')
    (hmode : UserMode64 σ') : R E hints s' σ' where
  regs := hregs
  flags := hflags
  pc := hpc
  dmem := hd ▸ hm ▸ MemAgree.storeN64 hn hR.dmem hwin
  code := CodeAt.storeN hR.code he hR.disj hR.dmem hwin hm
  disj := fun k j hj hm' => hR.disj k j hj ((mem_storeIntN hwin _).mp (hd ▸ hm'))
  mode := hmode

variable {s s' : MachineState} {σ : XState} {Q : MachineState → Prop}

/-- `sim_storeN_ripM` (`Manual/Sim/VmovMem.lean`) for stores of up to 64 bytes. -/
theorem sim_storeN64_ripM {n : Nat} (hn : n ≤ 64) (hR : R E hints s σ) (he : Encodable E hints)
    {a pc : BitVec 64} {v : BitVec (8 * n)} (hwin : ∀ j < n, a + BitVec.ofNat 64 j ∈ s.data.dmem)
    (hrun : xstepM σ = some { σ with regs := σ.regs.insert .rip pc, mem := wrN n σ.mem a v })
    (hQ : Q s') (hd : s'.data.dmem = Mem.storeInt s.data.dmem a n v.toInt)
    (hregs : s'.data.regs = s.data.regs) (hz : s'.data.zmms = s.data.zmms)
    (hs : s'.data.status = s.data.status) (hdf : s'.data.df = s.data.df)
    (hpc : pc = s'.pc.toBitVec) (hcan : Canonical s'.pc.toBitVec) :
    ∃ n σ' s', runNM n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  obtain ⟨f, hf, -⟩ := hR.flags
  refine ⟨1, _, _, runNM_one hrun, hQ, ?_, ?_, sameDom_storeN hwin hd⟩
  · refine R.of_storeN64 hn hR he hwin hd rfl ?_ (FlagsAgree.keep hR.flags hs hdf ?_)
      ⟨?_, hcan⟩ ?_
    · refine RegsAgree.keep hR.regs hregs hz (fun q => ?_) ?_
      · simp only [gprGet?_insert_rip]
      · rw [get?_insert_ne (by decide)]
    · rw [get?_insert_ne (by decide)]
    · rw [Std.ExtDHashMap.get?_insert_self, hpc]
    · exact userMode64_rip hR.mode _ rfl
  · exact frame_of_storeN hwin rfl (fun q hq => frame_rip _ _ (Model.not_tracked_ne hq).2) hf
      (by rw [get?_insert_ne (by decide)]; exact hf) rfl

end Host

/-! ## The model's accesses at 16, 32 and 64 bytes -/

theorem rb_run64W {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) (n : Nat) (hn : n ≤ 64) {x : BitVec 64}
    (hc : ∀ k < n, Canonical (x + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < n, σ.mem[memKey (x + BitVec.ofNat 64 k)]? = some (f k)) (kind : String) :
    (rb n x kind).run σ = .ok (rbAcc n f n) σ := by
  refine rb_run n x kind f h.app_view hrip (fun k hk => ?_)
    (fun k hk => by rw [byteKey_64]; exact hmem k hk)
  have hc0 : Canonical x := by simpa using hc 0 (by omega)
  have := (canonical_iff _).1 (hc k hk)
  rw [toInt_add_ofNat_of_canonical hc0 (by omega)] at this
  exact this

theorem wb_run64W {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) (n : Nat) (hn : n ≤ 64) {x : BitVec 64}
    (hc : ∀ k < n, Canonical (x + BitVec.ofNat 64 k)) (kind : String) (v : BitVec (8 * n)) :
    (wb n x kind v).run σ = .ok () { σ with mem := wrN n σ.mem x v } := by
  rw [wb_run n x kind v h.app_view hrip (fun k hk => ?_)]
  · simp only [wrN]
    rw [show byteKey x = fun k => memKey (x + BitVec.ofNat 64 k) from
      funext fun k => byteKey_64 x k]
  · have hc0 : Canonical x := by simpa using hc 0 (by omega)
    have := (canonical_iff _).1 (hc k hk)
    rw [toInt_add_ofNat_of_canonical hc0 (by omega)] at this
    exact this

/-- `address_aligned_p` at 16, 32 or 64 bytes: the address masked with `n - 1`. -/
theorem address_aligned_pW_run (a : BitVec 48) (n : Nat) (hn : n = 16 ∨ n = 32 ∨ n = 64)
    (σ : XState) :
    (address_aligned_p a n false).run σ = .ok ((a &&& bits_of_int ((n : Int) - 1) 48) == 0#48) σ := by
  have hr : (check_range 0 65 ((n : Int) - 1)).run σ = .ok ((n : Int) - 1) σ :=
    check_range_run 0 65 _ (by omega) (by omega) σ
  rcases hn with rfl | rfl | rfl <;>
  simp only [address_aligned_p, Nat.reduceBEq, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    run_bind, hr, run_pure]

omit [SailChoice] in
theorem alignedK_and {x : BitVec 64} {k : Nat} (hk : k ≤ 6) (h : x.toNat % 2 ^ k = 0) :
    ((Sail.BitVec.truncate x 48 &&& BitVec.ofNat 48 (2 ^ k - 1)) == 0#48) = true := by
  rw [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  have h2 : 2 ^ k - 1 < 2 ^ 48 := by
    have : 2 ^ k ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) hk
    omega
  rw [BitVec.toNat_and, Sail.BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h2, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod]
  have : 2 ^ k ∣ 2 ^ 48 := Nat.pow_dvd_pow 2 (by omega)
  rw [Nat.mod_mod_of_dvd _ this]
  exact h

omit [SailChoice] in
theorem alignedW_and {x : BitVec 64} {n : Nat} (hn : n = 16 ∨ n = 32 ∨ n = 64)
    (h : x.toNat % n = 0) :
    ((Sail.BitVec.truncate x 48 &&& bits_of_int ((n : Int) - 1) 48) == 0#48) = true := by
  rcases hn with rfl | rfl | rfl
  · exact alignedK_and (k := 4) (by decide) h
  · exact alignedK_and (k := 5) (by decide) h
  · exact alignedK_and (k := 6) (by decide) h

/-- An `n`-byte read (16, 32 or 64) in 64-bit mode: with the alignment check at an `n`-aligned
address (`ca = true`), or without it. -/
theorem load_bytes_runW {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) (n : Nat) (hn : n = 16 ∨ n = 32 ∨ n = 64) (ca : Bool)
    {x : BitVec 64} (hal : ca = true → x.toNat % n = 0)
    (hc : ∀ k < n, Canonical (x + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < n, σ.mem[memKey (x + BitVec.ofNat 64 k)]? = some (f k)) (seg : Nat)
    (hs : (seg == 4 || seg == 5) = false) :
    (load_bytes_from_ea .Mode_64bit 8 n x none seg ":R" ca false).run σ =
      .ok (rbAcc n f n) σ := by
  have hn64 : n ≤ 64 := by omega
  have hc0 : Canonical x := by simpa using hc 0 (by omega)
  simp only [load_bytes_from_ea, check_linear_memory_access, in_64bit_mode, run_bind, run_pure,
    readReg_run h.seg_hidden_attrs, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, ea_to_la_run x hc0 seg n hs, address_aligned_pW_run _ n hn]
  cases ca with
  | false =>
    simp only [Bool.not_false, Bool.true_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact rb_run64W h hrip n hn64 hc f hmem ":R"
  | true =>
    simp only [Bool.not_true, Bool.false_or, alignedW_and hn (hal rfl), Bool.false_eq_true,
      ↓reduceIte]
    exact rb_run64W h hrip n hn64 hc f hmem ":R"

/-- An `n`-byte write (16, 32 or 64) in 64-bit mode, as `load_bytes_runW`. -/
theorem store_bytes_runW {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) (n : Nat) (hn : n = 16 ∨ n = 32 ∨ n = 64) (ca : Bool)
    {x : BitVec 64} (hal : ca = true → x.toNat % n = 0)
    (hc : ∀ k < n, Canonical (x + BitVec.ofNat 64 k)) (seg : Nat)
    (hs : (seg == 4 || seg == 5) = false) (v : BitVec (8 * n)) :
    (store_bytes_to_ea .Mode_64bit 8 n x none seg v ca false).run σ =
      .ok () { σ with mem := wrN n σ.mem x v } := by
  have hn64 : n ≤ 64 := by omega
  have hc0 : Canonical x := by simpa using hc 0 (by omega)
  simp only [store_bytes_to_ea, check_linear_memory_access, in_64bit_mode, run_bind, run_pure,
    readReg_run h.seg_hidden_attrs, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, ea_to_la_run x hc0 seg n hs, address_aligned_pW_run _ n hn]
  cases ca with
  | false =>
    simp only [Bool.not_false, Bool.true_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact wb_run64W h hrip n hn64 hc ":W" v
  | true =>
    simp only [Bool.not_true, Bool.false_or, alignedW_and hn (hal rfl), Bool.false_eq_true,
      ↓reduceIte]
    exact wb_run64W h hrip n hn64 hc ":W" v

/-! ## The handler on the EVEX forms -/

/-- `execMemM` of an EVEX `vmovdqu32` (`u`) or `vmovdqa32` load under `UserMode64`: `4·KL` bytes
at the effective address `ea` (`evexEA` of the model's `ea0`), a canonical range (aligned to the
access size for `vmovdqa32`), their values `f`. -/
theorem execMemM_run_evexLoad {σ : XState} (hU : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {Z : Vector (BitVec 512) 32}
    (hz : σ.regs.get? .zmms = some Z) (m : MemDec) {u : Bool}
    (hop : m.op = if u then .vmovdqu32 false else .vmovdqa32 false)
    (hKL : m.KL = 4 ∨ m.KL = 8 ∨ m.KL = 16) (h0 : m.immLen = 0) {n : Nat} {ea0 ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 m.M).setWidth 48) m.rex
      (rmOf m.modrm) (modOf m.modrm) m.sib 0#3).run σ = .ok (ea0, (n : Int)) σ)
    (hN : (evexEA pc m ea0).run σ = .ok ea σ)
    (hlen : m.M + n ≤ 15) (hcn : Canonical (pc + BitVec.ofNat 64 (m.M + n)))
    (hal : u = false → ea.toNat % (4 * m.KL) = 0)
    (hcea : ∀ k < 4 * m.KL, Canonical (ea + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < 4 * m.KL, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (f k)) :
    (execMemM pc m).run σ = .ok () { σ with
      regs := (σ.regs.insert .zmms (setZero Z m.reg (rbAcc (4 * m.KL) f (4 * m.KL)))).insert .rip
        (pc + BitVec.ofNat 64 (m.M + n)) } := by
  have h15 : ¬ 15 < m.M + n + 0 := by omega
  have hseg := select_segment_register_pf (pf := 0#52) rfl rfl (modOf m.modrm) (rmOf m.modrm)
    m.sib σ
  have hcn' : Canonical (pc + BitVec.ofNat 64 (m.M + n + 0)) := hcn
  have hn : 4 * m.KL = 16 ∨ 4 * m.KL = 32 ∨ 4 * m.KL = 64 := by omega
  simp only [execMemM, h0, run_bind, readReg_run hU.ctrs, faultM_user_ctrs, Bool.false_eq_true,
    ↓reduceIte, hea, Int.toNat_natCast, h15,
    decide_eq_true hcn', Nat.zero_ne_one, pure_bind, hseg, alignment_checking_enabled_p_run hU,
    hop]
  cases u with
  | true =>
    simp only [↓reduceIte, run_bind, hN, load_bytes_runW hU hrip _ hn false (fun h => by cases h)
      hcea f hmem _ (seg_ok _), readReg_run hz, writeReg_run]
    rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, run_bind, hN, load_bytes_runW hU hrip _ hn true
      (fun _ => hal rfl) hcea f hmem _ (seg_ok _), readReg_run hz, writeReg_run]
    rfl

/-- `execMemM` of an EVEX `vmovdqu32` (`u`) or `vmovdqa32` store under `UserMode64`: the low
`4·KL` bytes of the register stored at the effective address `ea` (`evexEA` of the model's
`ea0`). -/
theorem execMemM_run_evexStore {σ : XState} (hU : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {Z : Vector (BitVec 512) 32}
    (hz : σ.regs.get? .zmms = some Z) (m : MemDec) {u : Bool}
    (hop : m.op = if u then .vmovdqu32 true else .vmovdqa32 true)
    (hKL : m.KL = 4 ∨ m.KL = 8 ∨ m.KL = 16) (h0 : m.immLen = 0) {n : Nat} {ea0 ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 m.M).setWidth 48) m.rex
      (rmOf m.modrm) (modOf m.modrm) m.sib 0#3).run σ = .ok (ea0, (n : Int)) σ)
    (hN : (evexEA pc m ea0).run σ = .ok ea σ)
    (hlen : m.M + n ≤ 15) (hcn : Canonical (pc + BitVec.ofNat 64 (m.M + n)))
    (hal : u = false → ea.toNat % (4 * m.KL) = 0)
    (hcea : ∀ k < 4 * m.KL, Canonical (ea + BitVec.ofNat 64 k)) :
    (execMemM pc m).run σ = .ok () { σ with
      mem := wrN (4 * m.KL) σ.mem ea ((zmmAt Z m.reg).extractLsb' 0 (8 * (4 * m.KL))),
      regs := σ.regs.insert .rip (pc + BitVec.ofNat 64 (m.M + n)) } := by
  have h15 : ¬ 15 < m.M + n + 0 := by omega
  have hseg := select_segment_register_pf (pf := 0#52) rfl rfl (modOf m.modrm) (rmOf m.modrm)
    m.sib σ
  have hcn' : Canonical (pc + BitVec.ofNat 64 (m.M + n + 0)) := hcn
  have hn : 4 * m.KL = 16 ∨ 4 * m.KL = 32 ∨ 4 * m.KL = 64 := by omega
  simp only [execMemM, h0, run_bind, readReg_run hU.ctrs, faultM_user_ctrs, Bool.false_eq_true,
    ↓reduceIte, hea, Int.toNat_natCast, h15,
    decide_eq_true hcn', Nat.zero_ne_one, pure_bind, hseg, alignment_checking_enabled_p_run hU,
    hop]
  cases u with
  | true =>
    simp only [↓reduceIte, run_bind, hN, readReg_run hz, store_bytes_runW hU hrip _ hn false
      (fun h => by cases h) hcea _ (seg_ok _), writeReg_run]
    rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, run_bind, hN, readReg_run hz,
      store_bytes_runW hU hrip _ hn true (fun _ => hal rfl) hcea _ (seg_ok _), writeReg_run]
    rfl

end KrakenRefinement.Manual
