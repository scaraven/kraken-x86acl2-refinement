import KrakenRefinement.Manual.Sim.Legacy
import KrakenRefinement.Manual.Step
import KrakenRefinement.Model.Forms.Sse.Mem
import KrakenRefinement.Model.Forms.NarrowMem.Store
import KrakenRefinement.Model.Fetch

/-!
# Stage P3: `execMemM` under `UserMode64`

The runs of the memory handlers (`Manual/ExecMem.lean`) on a state related to Kraken's:
* `load_bytes16_run`, `load_bytes_run_noac`, `store_bytes_run_noac`: the model's
  effective-address accessors at a canonical range of byte addresses, in 64-bit mode (DS or SS,
  base 0): `ea_to_la` is the identity, the alignment check passes (an aligned address, or no
  check), and `rb`/`wb` read or write the bytes;
* `execMemM_run_leg`, `execMemM_run_toXmm`, `execMemM_run_fromXmm`: the handler's run, given the
  model's effective address and displacement length;
* `xstepM_manualMem`: the manual step where the model fails, `decodeM` does not match and
  `decodeMemM` does.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Sse

namespace KrakenRefinement.Manual

theorem byteKey_64 (a : BitVec 64) (k : Nat) : byteKey a k = memKey (a + BitVec.ofNat 64 k) := by
  rw [← byteKey_setWidth]
  simp [byteKey, sail_mask_signed, Sail.BitVec.length, Sail.BitVec.truncate]

theorem aligned16_and {x : BitVec 64} (h : x.toNat % 16 = 0) :
    ((Sail.BitVec.truncate x 48 &&& bits_of_int 15 48) == 0#48) = true := by
  have e : bits_of_int 15 48 = BitVec.ofNat 48 15 := rfl
  rw [e, beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, Sail.BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [show (15 % 2 ^ 48) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod]
  omega

variable [SailChoice]

theorem address_aligned_p4_run (a : BitVec 48) (σ : XState) :
    (address_aligned_p a 4 false).run σ = .ok ((a &&& bits_of_int 3 48) == 0#48) σ := by
  simp only [address_aligned_p, Nat.reduceBEq, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    run_bind, show ((4 : Nat) : Int) - 1 = 3 from rfl, check_range_run 0 65 3 (by decide)
      (by decide), run_pure]

theorem rb_run64 {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) (n : Nat) (hn : n ≤ 16) {x : BitVec 64}
    (hc : ∀ k < n, Canonical (x + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < n, σ.mem[memKey (x + BitVec.ofNat 64 k)]? = some (f k)) (kind : String) :
    (rb n x kind).run σ = .ok (rbAcc n f n) σ := by
  refine rb_run n x kind f h.app_view hrip (fun k hk => ?_)
    (fun k hk => by rw [byteKey_64]; exact hmem k hk)
  have hc0 : Canonical x := by simpa using hc 0 (by omega)
  have := (canonical_iff _).1 (hc k hk)
  rw [toInt_add_ofNat_of_canonical hc0 (by omega)] at this
  exact this

theorem wb_run64 {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) (n : Nat) (hn : n ≤ 16) {x : BitVec 64}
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

/-- The 16-byte read with the alignment check, at an aligned canonical range. -/
theorem load_bytes16_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) {x : BitVec 64} (hal : x.toNat % 16 = 0)
    (hc : ∀ k < 16, Canonical (x + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < 16, σ.mem[memKey (x + BitVec.ofNat 64 k)]? = some (f k)) (seg : Nat)
    (hs : (seg == 4 || seg == 5) = false) :
    (load_bytes_from_ea .Mode_64bit 8 16 x none seg ":R" true false).run σ =
      .ok (rbAcc 16 f 16) σ := by
  have hc0 : Canonical x := by simpa using hc 0 (by omega)
  simp only [load_bytes_from_ea, check_linear_memory_access, in_64bit_mode, run_bind, run_pure,
    readReg_run h.seg_hidden_attrs, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, ea_to_la_run x hc0 seg 16 hs, address_aligned_p16_run, aligned16_and hal,
    Bool.or_true, Bool.not_true]
  exact rb_run64 h hrip 16 (Nat.le_refl _) hc f hmem ":R"

/-- An `n`-byte read without the alignment check. -/
theorem load_bytes_run_noac {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) (n : Nat) (hn : n = 4 ∨ n = 8) {x : BitVec 64}
    (hc : ∀ k < n, Canonical (x + BitVec.ofNat 64 k)) (hc0 : Canonical x) (f : Nat → BitVec 8)
    (hmem : ∀ k < n, σ.mem[memKey (x + BitVec.ofNat 64 k)]? = some (f k)) (seg : Nat)
    (hs : (seg == 4 || seg == 5) = false) :
    (load_bytes_from_ea .Mode_64bit 8 n x none seg ":R" false false).run σ =
      .ok (rbAcc n f n) σ := by
  simp only [load_bytes_from_ea, check_linear_memory_access, in_64bit_mode, run_bind, run_pure,
    readReg_run h.seg_hidden_attrs, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, ea_to_la_run x hc0 seg n hs, Bool.not_false, Bool.true_or, Bool.not_true]
  rcases hn with rfl | rfl <;>
    simp only [address_aligned_p4_run, address_aligned_p8_run] <;>
    exact rb_run64 h hrip _ (by decide) hc f hmem ":R"

/-- An `n`-byte write without the alignment check. -/
theorem store_bytes_run_noac {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) (n : Nat) (hn : n = 4 ∨ n = 8) {x : BitVec 64}
    (hc : ∀ k < n, Canonical (x + BitVec.ofNat 64 k)) (hc0 : Canonical x) (seg : Nat)
    (hs : (seg == 4 || seg == 5) = false) (v : BitVec (8 * n)) :
    (store_bytes_to_ea .Mode_64bit 8 n x none seg v false false).run σ =
      .ok () { σ with mem := wrN n σ.mem x v } := by
  simp only [store_bytes_to_ea, check_linear_memory_access, in_64bit_mode, run_bind, run_pure,
    readReg_run h.seg_hidden_attrs, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, ea_to_la_run x hc0 seg n hs, Bool.not_false, Bool.true_or, Bool.not_true]
  rcases hn with rfl | rfl <;>
    simp only [address_aligned_p4_run, address_aligned_p8_run] <;>
    exact wb_run64 h hrip _ (by decide) hc ":W" v

/-- `execMemM` of a legacy SSE memory form under `UserMode64`, given the model's effective address
`ea` and displacement length `n`, the immediate byte `ib` (0 without one), an aligned canonical
range of 16 bytes at `ea` and their values `f`. -/
theorem execMemM_run_leg {σ : XState} (hU : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {Z : Vector (BitVec 512) 32}
    (hz : σ.regs.get? .zmms = some Z) (m : MemDec)
    (hop : m.op = .pshufb ∨ m.op = .palignr ∨ m.op = .pblendw ∨ m.op = .sha256rnds2 ∨
      m.op = .sha256msg1 ∨ m.op = .sha256msg2)
    {n : Nat} {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 m.M).setWidth 48) m.rex
      (rmOf m.modrm) (modOf m.modrm) m.sib (BitVec.ofNat 3 m.immLen)).run σ =
        .ok (ea, (n : Int)) σ)
    (hlen : m.M + n + m.immLen ≤ 15)
    (hcn : Canonical (pc + BitVec.ofNat 64 (m.M + n + m.immLen))) {ib : BitVec 8}
    (himm : m.immLen = 0 ∧ ib = 0 ∨
      m.immLen = 1 ∧ σ.mem[memKey (pc + BitVec.ofNat 64 (m.M + n))]? = some ib)
    (hal : ea.toNat % 16 = 0) (hcea : ∀ k < 16, Canonical (ea + BitVec.ofNat 64 k))
    (f : Nat → BitVec 8) (hmem : ∀ k < 16, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (f k)) :
    (execMemM pc m).run σ = .ok () { σ with
      regs := (σ.regs.insert .zmms (memOpResult m.op Z m.reg (rbAcc 16 f 16) ib)).insert .rip
        (pc + BitVec.ofNat 64 (m.M + n + m.immLen)) } := by
  have h15 : ¬ 15 < m.M + n + m.immLen := by omega
  have hseg := select_segment_register_pf (pf := 0#52) rfl rfl (modOf m.modrm) (rmOf m.modrm)
    m.sib σ
  simp only [execMemM, run_bind, readReg_run hU.ctrs, faultM_user_ctrs, Bool.false_eq_true,
    ↓reduceIte, hea, Int.toNat_natCast, h15, decide_eq_true hcn, run_pure]
  rcases himm with ⟨h0, rfl⟩ | ⟨h1, hb⟩
  · simp only [h0, Nat.zero_ne_one, ↓reduceIte, pure_bind, run_bind, hseg,
      alignment_checking_enabled_p_run hU]
    rcases hop with h | h | h | h | h | h <;>
    simp only [h, run_bind, load_bytes16_run hU hrip hal hcea f hmem _ (seg_ok _), readReg_run hz,
      writeReg_run, h0] <;> rfl
  · simp only [h1, ↓reduceIte, run_bind, rme08_fetch_run hU hrip _ hb, hseg,
      alignment_checking_enabled_p_run hU]
    rcases hop with h | h | h | h | h | h <;>
    simp only [h, run_bind, load_bytes16_run hU hrip hal hcea f hmem _ (seg_ok _), readReg_run hz,
      writeReg_run, h1]

/-- `execMemM` of a VEX `vmovd`/`vmovq xmm, m32/m64` under `UserMode64`: `nb` bytes (4 or 8) at
the model's effective address `ea`, a canonical range, their values `f`. -/
theorem execMemM_run_toXmm {σ : XState} (hU : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {Z : Vector (BitVec 512) 32}
    (hz : σ.regs.get? .zmms = some Z) (m : MemDec) {w : Bool} {nb : Nat}
    (hop : m.op = .vmovToXmm w) (hw : w = true ∧ nb = 8 ∨ w = false ∧ nb = 4) (h0 : m.immLen = 0)
    {n : Nat} {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 m.M).setWidth 48) m.rex
      (rmOf m.modrm) (modOf m.modrm) m.sib 0#3).run σ = .ok (ea, (n : Int)) σ)
    (hlen : m.M + n ≤ 15) (hcn : Canonical (pc + BitVec.ofNat 64 (m.M + n)))
    (hcea : ∀ k < nb, Canonical (ea + BitVec.ofNat 64 k))
    (f : Nat → BitVec 8) (hmem : ∀ k < nb, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (f k)) :
    (execMemM pc m).run σ = .ok () { σ with
      regs := (σ.regs.insert .zmms (setZero Z m.reg (rbAcc nb f nb))).insert .rip
        (pc + BitVec.ofNat 64 (m.M + n)) } := by
  have h15 : ¬ 15 < m.M + n + 0 := by omega
  have hseg := select_segment_register_pf (pf := 0#52) rfl rfl (modOf m.modrm) (rmOf m.modrm)
    m.sib σ
  have hc0 : Canonical ea := by
    simpa using hcea 0 (by rcases hw with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide)
  have hcn' : Canonical (pc + BitVec.ofNat 64 (m.M + n + 0)) := hcn
  simp only [execMemM, h0, run_bind, readReg_run hU.ctrs, faultM_user_ctrs, Bool.false_eq_true,
    ↓reduceIte, show BitVec.ofNat 3 0 = 0#3 from rfl, hea, Int.toNat_natCast, h15,
    decide_eq_true hcn', Nat.zero_ne_one, pure_bind, hseg, alignment_checking_enabled_p_run hU,
    hop]
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  simp only [run_bind, load_bytes_run_noac hU hrip _ (by decide) hcea hc0 f hmem _ (seg_ok _),
    readReg_run hz, writeReg_run] <;> rfl

/-- `execMemM` of a VEX `vmovd`/`vmovq m32/m64, xmm` under `UserMode64`: the low `nb` bytes (4
or 8) of the register stored at the model's effective address `ea`, a canonical range. -/
theorem execMemM_run_fromXmm {σ : XState} (hU : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {Z : Vector (BitVec 512) 32}
    (hz : σ.regs.get? .zmms = some Z) (m : MemDec) {w : Bool} {nb : Nat}
    (hop : m.op = .vmovFromXmm w) (hw : w = true ∧ nb = 8 ∨ w = false ∧ nb = 4)
    (h0 : m.immLen = 0) {n : Nat} {ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 m.M).setWidth 48) m.rex
      (rmOf m.modrm) (modOf m.modrm) m.sib 0#3).run σ = .ok (ea, (n : Int)) σ)
    (hlen : m.M + n ≤ 15) (hcn : Canonical (pc + BitVec.ofNat 64 (m.M + n)))
    (hcea : ∀ k < nb, Canonical (ea + BitVec.ofNat 64 k)) :
    (execMemM pc m).run σ = .ok () { σ with
      mem := wrN nb σ.mem ea ((zmmAt Z m.reg).extractLsb' 0 (8 * nb)),
      regs := σ.regs.insert .rip (pc + BitVec.ofNat 64 (m.M + n)) } := by
  have h15 : ¬ 15 < m.M + n + 0 := by omega
  have hseg := select_segment_register_pf (pf := 0#52) rfl rfl (modOf m.modrm) (rmOf m.modrm)
    m.sib σ
  have hc0 : Canonical ea := by
    simpa using hcea 0 (by rcases hw with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide)
  have hcn' : Canonical (pc + BitVec.ofNat 64 (m.M + n + 0)) := hcn
  simp only [execMemM, h0, run_bind, readReg_run hU.ctrs, faultM_user_ctrs, Bool.false_eq_true,
    ↓reduceIte, show BitVec.ofNat 3 0 = 0#3 from rfl, hea, Int.toNat_natCast, h15,
    decide_eq_true hcn', Nat.zero_ne_one, pure_bind, hseg, alignment_checking_enabled_p_run hU,
    hop]
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  simp only [run_bind, readReg_run hz, store_bytes_run_noac hU hrip _ (by decide) hcea hc0 _
    (seg_ok _), writeReg_run] <;> rfl

/-- The manual step on an intercepted memory form, when the model fails and no register form is
intercepted. -/
theorem xstepM_manualMem {σ σ' : XState} {pc : BitVec 64} {m : MemDec} (hx : xstep σ = none)
    (hi : interceptM σ = none) (him : interceptMemM σ = some (pc, m))
    (he : (execMemM pc m).run σ = .ok () σ') : xstepM σ = some σ' := by
  simp [xstepM_of_xstep_none hx, manualStep, hi, him, he]

/-- `interceptM` and `interceptMemM` under `UserMode64`, from the decoders on the bytes at
`rip`. -/
theorem intercept_mem {σ : XState} (hU : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {m : MemDec} (hd : decodeM (codeByteM σ pc) = none)
    (hdm : decodeMemM (codeByteM σ pc) = some m) :
    interceptM σ = none ∧ interceptMemM σ = some (pc, m) := by
  have hm : mode64 σ = true := by simp [mode64, x86_operation_mode_run hU]
  exact ⟨by simp [interceptM, hU.app_view, hrip, hm, hd],
    by simp [interceptMemM, hU.app_view, hrip, hm, hdm]⟩

end KrakenRefinement.Manual