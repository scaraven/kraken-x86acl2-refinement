import KrakenRefinement.Model.Monad

/-!
# App-view memory: `rb` and `wb` (DESIGN §1.2 "Memory keying")

`rb n addr` reads the bytes at keys `(mask_signed 48 addr + k) mod 2^48`, `k < n`, through a
`for` loop over the inclusive range `[0 : n-1]`; `wb` writes them the same way. Both are proved
once, for every `n`, by induction over the loop (`forIn_range_run`). The read value is `rbAcc`,
the loop's own accumulator; the written memory is `wbMem`. Their meaning (little-endian bytes)
is proved in `LittleEndian.lean`; the instruction fetch is in `Fetch.lean`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model

variable [SailChoice]

theorem readByte_run (a : Nat) (σ : XState) :
    (PreSail.readByte a : SailM _).run σ =
      match σ.mem[a]? with | some b => .ok b σ | none => .error (.OutOfMemoryRange a) σ := by
  simp only [PreSail.readByte, run_bind, run_get, Std.ExtHashMap.get?_eq_getElem?]
  cases σ.mem[a]? <;> rfl

theorem read_rip_run {σ : XState} {r : BitVec 64} (h : σ.regs.get? .rip = some r) :
    (read_rip ()).run σ = .ok (r.setWidth 48) σ := by
  simp only [read_rip, run_bind, run_pure, readReg_run h]; rfl

theorem canonical_address_p_run (x : Int) (σ : XState) :
    (canonical_address_p x).run σ = .ok (decide (-(2 ^ 47 : Int) ≤ x ∧ x < 2 ^ 47)) σ := by
  simp only [canonical_address_p, signed_byte_p_int, run_bind]
  rfl

omit [SailChoice] in
theorem toNat_zeroExtend_52_64 (p : BitVec 52) : (Sail.BitVec.zeroExtend p 64).toNat = p.toNat := by
  simp only [Sail.BitVec.zeroExtend, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans p.isLt (by decide))

omit [SailChoice] in
theorem toNat_zeroExtend_48_52 (p : BitVec 48) : (Sail.BitVec.zeroExtend p 52).toNat = p.toNat := by
  simp only [Sail.BitVec.zeroExtend, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans p.isLt (by decide))

theorem memi_run {σ : XState} {r : BitVec 64} {b : BitVec 8} (phys : BitVec 52)
    (hrip : σ.regs.get? .rip = some r) (hb : σ.mem[phys.toNat]? = some b) :
    (memi phys).run σ = .ok b σ := by
  simp only [memi, log_memory_read, PreSail.read_ram, PreSail.readBytes, run_bind, run_pure,
    readByte_run]
  simp [sail_mask, Sail.BitVec.length, toNat_zeroExtend_52_64, hb, read_rip_run hrip]

theorem bang_memi_run {σ : XState} {r : BitVec 64} (phys : BitVec 52) (b : BitVec 8)
    (hrip : σ.regs.get? .rip = some r) :
    (bang_memi phys b).run σ = .ok () { σ with mem := σ.mem.insert phys.toNat b } := by
  simp only [bang_memi, log_memory_write, PreSail.write_ram, PreSail.writeBytes, run_bind,
    run_pure]
  simp only [sail_mask, Sail.BitVec.length, List.ofFn_succ, List.ofFn_zero, PreSail.writeByte]
  simp [toNat_zeroExtend_52_64]
  rw [read_rip_run (σ := { σ with mem := σ.mem.insert phys.toNat b }) hrip]

/-- A `for` loop over the inclusive range `[0 : n-1]` whose body, at offset `k`, turns
`(acc k, st k)` into `(acc (k+1), st (k+1))`, ends in `(acc n, st n)`. -/
theorem forIn_range_run {β} (n : Nat) (hstep : (1 : Int) ≠ 0)
    (f : Int → β → SailM (ForInStep β)) (acc : Nat → β) (st : Nat → XState) (init : β)
    (h0 : init = acc 0) (σ0 : XState) (hσ0 : st 0 = σ0)
    (hf : ∀ k : Nat, k < n → (f k (acc k)).run (st k) = .ok (.yield (acc (k + 1))) (st (k + 1))) :
    (forIn ({ start := 0, stop := (n : Int) - 1, step := 1, step_pos := hstep } : IntRange) init f
      : SailM β).run σ0 = .ok (acc n) (st n) := by
  subst h0 hσ0
  show (IntRange.forIn' _ (acc 0) fun a _ b => f a b).run (st 0) = _
  unfold IntRange.forIn'
  suffices H : ∀ j k : Nat, j + k = n → ∀ hs,
      (IntRange.forIn'.loop
        ({ start := 0, stop := (n : Int) - 1, step := 1, step_pos := hstep } : IntRange)
        (fun a _ b => f a b) (acc k) (k : Int) hs : SailM β).run (st k) = .ok (acc n) (st n) by
    exact H n 0 (by omega) _
  intro j
  induction j with
  | zero =>
    intro k hk hs
    have hm : ¬ (k : Int) ∈
        ({ start := 0, stop := (n : Int) - 1, step := 1, step_pos := hstep } : IntRange) := by
      simp [Membership.mem]; omega
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right hm]
    subst hk; simp only [Nat.zero_add]; rfl
  | succ j ih =>
    intro k hk hs
    have hm : (k : Int) ∈
        ({ start := 0, stop := (n : Int) - 1, step := 1, step_pos := hstep } : IntRange) := by
      simp [Membership.mem]; omega
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left hm, run_bind, hf k (by omega)]
    simpa using ih (k + 1) (by omega) (by simp)

/-- `rb`'s accumulator after the bytes at offsets `0 .. k-1`: byte `j` at bits `8j+7 .. 8j`. -/
def rbAcc (n : Nat) (f : Nat → BitVec 8) : Nat → BitVec (8 * n)
  | 0 => BitVec.zero _
  | k + 1 => BitVec.updateSubrange (rbAcc n f k) ((8 * (k : Int) + 7).toNat) ((8 * (k : Int)).toNat)
      (BitVec.setWidth _ (f k))

/-- The app-view key of byte `k` of an access at `addr`. -/
def byteKey {w : Nat} (addr : BitVec w) (k : Nat) : Nat :=
  (BitVec.addInt (sail_mask_signed 48 addr) (k : Int)).toNat

/-- Reading `n` bytes: every byte address canonical, every key present. -/
theorem rb_run {w : Nat} (n : Nat) (addr : BitVec w) (kind : String) {σ : XState}
    {r : BitVec 64} (f : Nat → BitVec 8)
    (hav : σ.regs.get? .app_view = some true) (hrip : σ.regs.get? .rip = some r)
    (hcan : ∀ k < n, -(2 ^ 47 : Int) ≤ addr.toInt + k ∧ addr.toInt + k < 2 ^ 47)
    (hmem : ∀ k < n, σ.mem[byteKey addr k]? = some (f k)) :
    (rb n addr kind).run σ = .ok (rbAcc n f n) σ := by
  unfold rb
  simp only [run_bind]
  rw [forIn_range_run n _ _ (rbAcc n f) (fun _ => σ) (hσ0 := rfl)]
  · rfl
  · rfl
  · intro k hk
    have hm := hmem k hk
    rw [byteKey, ← toNat_zeroExtend_48_52] at hm
    simp only [run_bind, canonical_address_p_run, decide_eq_true (hcan k hk), Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, readReg_run hav, run_pure, memi_run _ hrip hm]
    rfl

/-- The memory after writing bytes `0 .. k-1`. -/
def wbMem (m : Std.ExtHashMap Nat (BitVec 8)) (key : Nat → Nat) (byte : Nat → BitVec 8) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | k + 1 => (wbMem m key byte k).insert (key k) (byte k)

/-- Byte `k` of the value `wb` writes. -/
def wbByte {n : Nat} (value : BitVec (8 * n)) (k : Nat) : BitVec 8 :=
  BitVec.setWidth 8 (Sail.BitVec.extractLsb value (8 * (k : Int) + 7).toNat (8 * (k : Int)).toNat)

/-- Writing `n` bytes: every byte address canonical. -/
theorem wb_run {w : Nat} (n : Nat) (addr : BitVec w) (kind : String) (value : BitVec (8 * n))
    {σ : XState} {r : BitVec 64}
    (hav : σ.regs.get? .app_view = some true) (hrip : σ.regs.get? .rip = some r)
    (hcan : ∀ k < n, -(2 ^ 47 : Int) ≤ addr.toInt + k ∧ addr.toInt + k < 2 ^ 47) :
    (wb n addr kind value).run σ =
      .ok () { σ with mem := wbMem σ.mem (byteKey addr) (wbByte value) n } := by
  unfold wb
  simp only [run_bind]
  rw [forIn_range_run n _ _ (fun _ => ())
      (fun k => { σ with mem := wbMem σ.mem (byteKey addr) (wbByte value) k }) (σ0 := σ)
          (hσ0 := rfl)]
  · rfl
  · rfl
  · intro k hk
    simp only [run_bind, canonical_address_p_run, decide_eq_true (hcan k hk), Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, readReg_run
          (σ := { σ with mem := wbMem σ.mem (byteKey addr) (wbByte value) k }) hav, run_pure,
      bang_memi_run (σ := { σ with mem := wbMem σ.mem (byteKey addr) (wbByte value) k }) _ _ hrip]
    simp only [toNat_zeroExtend_48_52]
    rfl

end KrakenRefinement.Model
