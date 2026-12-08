import KrakenRefinement.Model.Lib.Addr32

/-!
# String instructions, model side: prefix scan and decode (EXTEND-ABC §3.1, B-1)

The encoder emits a string instruction as `[67] legacy [REX.W] op` (`Enc.stringOp`): `67` for
address size 32, then `F3` (`rep`) and `66` (16-bit operands) in either order, then `48` for
64-bit operands, then `A4`/`A5` (`movs`) or `AA`/`AB` (`stos`). There is no ModRM byte.

* `legUpd`, `get_prefixes_legacy_run`, `scan_legacy`: the scan over any list of `66`/`67`/`F3`
  bytes, one step and the whole list;
* `pfStr ps op p`: the prefix vector after `ps`, then the opcode `op` (`p` bytes scanned);
  `pfStr_lck` … `pfStr_rep`: its fields, through those of `ps.foldl legUpd 0`;
* `str_fetch`: `x86_fetch_decode_execute` up to `one_byte_opcode_execute`, for
  `ps ++ rx ++ [op]` with `rx` empty or a REX byte;
* `dispatch_A4` … `dispatch_AB`: the one-byte dispatch of the four opcodes.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NopAlign KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Model.Rep

/-- The prefix vector update of one legacy prefix byte `66`, `67` or `F3`. -/
def legUpd (pf : BitVec 52) (b : BitVec 8) : BitVec 52 :=
  if b = 0x66#8 then _update_prefixes_opr pf b
  else if b = 0x67#8 then _update_prefixes_adr pf b
  else _update_prefixes_rep pf b

/-- The prefix vector after the legacy bytes `ps` and the opcode `op`, `p` bytes scanned. -/
def pfStr (ps : List (BitVec 8)) (op : BitVec 8) (p : Nat) : BitVec 52 :=
  _update_prefixes_num (_update_prefixes_nxt (ps.foldl legUpd 0#52) op) (BitVec.ofNat 4 p)

macro "pf_field" : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [_get_prefixes_lck, _get_prefixes_num, _get_prefixes_nxt, _get_prefixes_adr,
    _get_prefixes_seg, _get_prefixes_opr, _get_prefixes_rep, _update_prefixes_num,
    _update_prefixes_nxt, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
    Sail.BitVec.extractLsb]
  try (have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
         omega
       rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all <;> omega)))

theorem pfStr_lck (ps op p) :
    _get_prefixes_lck (pfStr ps op p) = _get_prefixes_lck (ps.foldl legUpd 0#52) := by
  unfold pfStr; pf_field
theorem pfStr_seg (ps op p) :
    _get_prefixes_seg (pfStr ps op p) = _get_prefixes_seg (ps.foldl legUpd 0#52) := by
  unfold pfStr; pf_field
theorem pfStr_adr (ps op p) :
    _get_prefixes_adr (pfStr ps op p) = _get_prefixes_adr (ps.foldl legUpd 0#52) := by
  unfold pfStr; pf_field
theorem pfStr_opr (ps op p) :
    _get_prefixes_opr (pfStr ps op p) = _get_prefixes_opr (ps.foldl legUpd 0#52) := by
  unfold pfStr; pf_field
theorem pfStr_rep (ps op p) :
    _get_prefixes_rep (pfStr ps op p) = _get_prefixes_rep (ps.foldl legUpd 0#52) := by
  unfold pfStr; pf_field
theorem pfStr_nxt (ps op p) : _get_prefixes_nxt (pfStr ps op p) = op := by
  unfold pfStr; pf_field
theorem pfStr_num (ps op p) : _get_prefixes_num (pfStr ps op p) = BitVec.ofNat 4 p := by
  unfold pfStr; pf_field

variable [SailChoice]

/-! ## The prefix scan -/

theorem get_prefixes_legacy_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) {x : BitVec 64} (hx : Canonical x)
    (hx1 : Canonical (x + 1#64)) {b : BitVec 8} (hb : σ.mem[memKey x]? = some b)
    (hbv : b = 0x66#8 ∨ b = 0x67#8 ∨ b = 0xF3#8)
    (fuel : Int) (hf : 0 < fuel) (cnt : Nat) (hc1 : 0 < cnt) (hc2 : cnt ≤ 15)
    (pf : BitVec 52) (rex : BitVec 8) :
    (get_prefixes_fuel fuel .Mode_64bit (x.setWidth 48) pf rex cnt).run σ =
      (get_prefixes_fuel (fuel - 1) .Mode_64bit ((x + 1#64).setWidth 48) (legUpd pf b) 0#8
        (cnt - 1)).run σ := by
  rcases hbv with rfl | rfl | rfl
  · simpa [legUpd] using get_prefixes_66_run h hrip hx hx1 hb fuel hf cnt hc1 hc2 pf rex
  · simpa [legUpd] using Addr32.get_prefixes_67_run h hrip hx hx1 hb fuel hf cnt hc1 hc2 pf rex
  · have hf' : (fuel ≤b 0) = false := by simp only [decide_eq_false_iff_not]; omega
    have hc' : (cnt == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
    have hcode : get_one_byte_prefix_array_code 0xF3#8 = 1 := by decide
    have hu : legUpd pf 0xF3#8 = _update_prefixes_rep pf 0xF3#8 := by simp [legUpd]
    rw [hu, get_prefixes_fuel.eq_1]
    simp only [hf', hc', Bool.false_eq_true, ↓reduceIte, run_bind, rme08_fetch_run h hrip x hb,
      hcode, add_to_iptr_run σ 1 hx (by decide) hx1, BitVec.reduceBEq,
      check_range_run 0 15 ((cnt : Int) - 1) (by omega) (by omega)]
    rw [show ((cnt : Int) - 1).toNat = cnt - 1 by omega]
    cases (get_prefixes_fuel (fuel - 1) .Mode_64bit ((x + 1#64).setWidth 48)
      (_update_prefixes_rep pf 0xF3#8) 0#8 (cnt - 1)).run σ <;> rfl

omit [SailChoice] in
theorem add_one_ofNat (x : BitVec 64) (k : Nat) :
    x + 1#64 + BitVec.ofNat 64 k = x + BitVec.ofNat 64 (k + 1) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega

omit [SailChoice] in
theorem add_ofNat_one (x : BitVec 64) (k : Nat) :
    x + BitVec.ofNat 64 k + 1#64 = x + BitVec.ofNat 64 (k + 1) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp

/-- The scan over the legacy bytes `ps`. -/
theorem scan_legacy {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) :
    ∀ (ps : List (BitVec 8)) (x : BitVec 64) (fuel : Int) (cnt : Nat) (pf : BitVec 52)
      (rex : BitVec 8),
      (∀ b ∈ ps, b = 0x66#8 ∨ b = 0x67#8 ∨ b = 0xF3#8) →
      (∀ k ≤ ps.length, Canonical (x + BitVec.ofNat 64 k)) →
      (∀ k (hk : k < ps.length), σ.mem[memKey (x + BitVec.ofNat 64 k)]? = some ps[k]) →
      (ps.length : Int) < fuel → ps.length < cnt → cnt ≤ 15 →
      (get_prefixes_fuel fuel .Mode_64bit (x.setWidth 48) pf rex cnt).run σ =
        (get_prefixes_fuel (fuel - ps.length) .Mode_64bit
          ((x + BitVec.ofNat 64 ps.length).setWidth 48) (ps.foldl legUpd pf)
          (if ps = [] then rex else 0#8) (cnt - ps.length)).run σ
  | [], x, fuel, cnt, pf, rex, _, _, _, _, _, _ => by simp
  | b :: ps, x, fuel, cnt, pf, rex, hps, hc, hb, hf, hc1, hc2 => by
    have h0 := hb 0 (by simp)
    simp only [BitVec.add_zero, List.getElem_cons_zero] at h0
    rw [get_prefixes_legacy_run h hrip (by simpa using hc 0 (by simp))
      (by simpa using hc 1 (by simp)) h0 (hps b (by simp)) fuel (by simp at hf; omega) cnt
      (by omega) hc2 pf rex]
    have ih := scan_legacy h hrip ps (x + 1#64) (fuel - 1) (cnt - 1) (legUpd pf b) 0#8
      (fun b' hb' => hps b' (by simp [hb']))
      (fun k hk => by
        rw [add_one_ofNat]
        exact hc (k + 1) (by simp; omega))
      (fun k hk => by
        rw [add_one_ofNat]
        exact (hb (k + 1) (by simp; omega)).trans (by simp))
      (by simp at hf; omega) (by simp at hc1; omega) (by omega)
    rw [ih]
    have e1 : fuel - 1 - (ps.length : Int) = fuel - ((b :: ps).length : Int) := by simp; omega
    have e2 : cnt - 1 - ps.length = cnt - (b :: ps).length := by simp; omega
    have e3 : x + 1#64 + BitVec.ofNat 64 ps.length = x + BitVec.ofNat 64 (b :: ps).length := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    rw [e1, e2, e3]
    simp only [List.foldl_cons, reduceCtorEq, ↓reduceIte]
    split <;> rfl

omit [SailChoice] in
/-- The four string opcodes: no prefix, no REX, no VEX/EVEX escape, no ModRM. -/
theorem strOp_facts {op : BitVec 8}
    (hop : op = 0xA4#8 ∨ op = 0xA5#8 ∨ op = 0xAA#8 ∨ op = 0xAB#8) :
    get_one_byte_prefix_array_code op = 0 ∧
      (bits_of_int (ash_int (BitVec.toNatInt op) (-4)) 4 == 4#4) = false ∧
      (op == 0xC5#8 || op == 0xC4#8) = false ∧ (op == 0x62#8) = false ∧
      one_byte_opcode_modr_m_p .Mode_64bit op = false := by
  rcases hop with rfl | rfl | rfl | rfl <;> decide

/-- Fetch and decode of `ps ++ rx ++ [op]`: legacy prefixes `ps` (`66`, `67`, `F3`), `rx` empty
or `48`, a string opcode. -/
theorem str_fetch {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {ps rx : List (BitVec 8)} {op : BitVec 8}
    (hps : ∀ b ∈ ps, b = 0x66#8 ∨ b = 0x67#8 ∨ b = 0xF3#8) (hpl : ps.length ≤ 3)
    (hrx : rx = [] ∨ rx = [0x48#8])
    (hop : op = 0xA4#8 ∨ op = 0xA5#8 ∨ op = 0xAA#8 ∨ op = 0xAB#8)
    (hb : ∀ k (hk : k < (ps ++ rx ++ [op]).length),
      σ.mem[memKey (pc + BitVec.ofNat 64 k)]? = some (ps ++ rx ++ [op])[k])
    (hc : ∀ k ≤ (ps ++ rx ++ [op]).length, Canonical (pc + BitVec.ofNat 64 k))
    (hadr : _get_prefixes_adr (ps.foldl legUpd 0#52) = 0#8 ∨
      _get_prefixes_adr (ps.foldl legUpd 0#52) = 0x67#8) :
    (x86_fetch_decode_execute ()).run σ =
      (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 (ps ++ rx ++ [op]).length).setWidth 48)
        (pfStr ps op (ps.length + rx.length)) (if rx = [] then 0#8 else 0x48#8) op 0#8 0#8).run
          σ := by
  obtain ⟨hcode, hnrex, hvex, hevex, hmp⟩ := strOp_facts hop
  have hlen : (ps ++ rx ++ [op]).length = ps.length + rx.length + 1 := by simp; omega
  simp only [hlen] at hc ⊢
  have hsc := scan_legacy h hrip ps pc 1024 15 0#52 0#8 hps (fun k hk => hc k (by omega))
    (fun k hk => (hb k (by simp; omega)).trans (by
      congr 1; rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hk]))
    (by omega) (by omega) (by omega)
  have hrex0 : (if ps = [] then (0#8 : BitVec 8) else 0#8) = 0#8 := by split <;> rfl
  rw [hrex0] at hsc
  have hpre : (get_prefixes .Mode_64bit (pc.setWidth 48) 0#52 0#8 15).run σ =
      .ok (pfStr ps op (ps.length + rx.length), if rx = [] then 0#8 else 0x48#8) σ := by
    rw [get_prefixes, hsc]
    rcases hrx with rfl | rfl
    · have hop' := hb ps.length (by simp)
      simp only [List.append_nil, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero] at hop'
      rw [get_prefixes_opcode_run h hrip hop' hcode hnrex _ (by omega) _ (by omega)]
      simp only [pfStr, List.length_nil, Nat.add_zero, ↓reduceIte]
      congr 3
      rw [bits_of_int_eq]; apply BitVec.eq_of_toNat_eq; simp; omega
    · have hx := hb ps.length (by simp)
      simp only [List.getElem_append_left (show ps.length < (ps ++ [0x48#8]).length by simp),
        List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero] at hx
      have hop' := hb (ps.length + 1) (by simp)
      simp only [List.getElem_append_right (show (ps ++ [0x48#8]).length ≤ ps.length + 1 by simp),
        List.length_append, List.length_singleton, Nat.sub_self, List.getElem_cons_zero] at hop'
      rw [get_prefixes_rex_run h hrip (hc ps.length (by omega))
        (by rw [add_ofNat_one]; exact hc (ps.length + 1) (by simp)) hx (by decide) (by decide)
        _ (by omega) _ (by omega) (by omega),
        get_prefixes_opcode_run h hrip (by rw [add_ofNat_one]; exact hop') hcode hnrex _ (by omega)
          _ (by omega)]
      simp only [pfStr, List.length_singleton, List.cons_ne_nil, ↓reduceIte]
      congr 3
      rw [bits_of_int_eq]; apply BitVec.eq_of_toNat_eq; simp; omega
  have hp : ps.length + rx.length < 15 := by rcases hrx with rfl | rfl <;> simp <;> omega
  rcases hadr with hadr | hadr
  · exact fde_pre_plain_run h hrip _ hp (fun k hk => hc k (by omega)) hpre (pfStr_num _ _ _)
      (pfStr_nxt _ _ _) (by rw [pfStr_adr]; exact hadr) hvex hevex hmp
  · exact Addr32.fde_pre67_plain_run h hrip _ hp (fun k hk => hc k (by omega)) hpre
      (pfStr_num _ _ _) (pfStr_nxt _ _ _) (by rw [pfStr_adr]; exact hadr) hvex hevex hmp

/-! ## Dispatch -/

set_option maxRecDepth 4000 in
theorem dispatch_A4 (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0xA4#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_movs pm sr tr pf rex 0xA4#8 modrm sib) := by
  rfl

set_option maxRecDepth 4000 in
theorem dispatch_A5 (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0xA5#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_movs pm sr tr pf rex 0xA5#8 modrm sib) := by
  rfl

set_option maxRecDepth 4000 in
theorem dispatch_AA (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0xAA#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_stos pm sr tr pf rex 0xAA#8 modrm sib) := by
  rfl

set_option maxRecDepth 4000 in
theorem dispatch_AB (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0xAB#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_stos pm sr tr pf rex 0xAB#8 modrm sib) := by
  rfl

end KrakenRefinement.Model.Rep
