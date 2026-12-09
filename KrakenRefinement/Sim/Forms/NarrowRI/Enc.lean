import KrakenRefinement.Sim.Forms.NarrowRI.Kraken

/-!
# Stage E11 (`NarrowRI`): encoder shapes of `op r, imm` at widths 8 and 16

`Enc.aluOp`/`Enc.testOp` give `op d, imm` up to three candidate forms; `enc_bop_ri` says which
bytes the encoder can emit, for every hint (`v` is the immediate's value over the instruction's
own range):
* the accumulator form (`d` = `al`/`ax`): `[66] accOpc imm`, `accOpc` = `04 0C 24 2C 34 3C A8`
  (`+1` at width 16);
* the general form: `[66] [REX] giOpc ModRM(3, digit, d) imm` with `giOpc` = `80`/`81` (`test`:
  `F6`/`F7`) and the immediate at full width;
* at width 16 only, not for `test`: `66 [REX] 83 ModRM(3, digit, d) imm8`, the byte sign-extended.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Narrow

/-- The ModRM `/digit` of the operation in the immediate group 1 (`80 81 83`); `test` is
`F6 /0`, `F7 /0`. -/
def BOp.digit : BOp → Nat
  | .add => 0 | .or => 1 | .and => 4 | .sub => 5 | .xor => 6 | .cmp => 7 | .test => 0

/-- The opcode of the general form (`80`/`81`; `test`: `F6`/`F7`). -/
def giOpc (o : BOp) (w : Width) : UInt8 :=
  if o = .test then (if w = .W8 then 0xF6 else 0xF7) else (if w = .W8 then 0x80 else 0x81)

/-- The opcode of the accumulator form (`04+8·digit`, `05+8·digit`; `test`: `A8`/`A9`). -/
def accOpc (o : BOp) (w : Width) : UInt8 :=
  if o = .test then (if w = .W8 then 0xA8 else 0xA9)
  else UInt8.ofNat (o.digit * 8 + if w = .W8 then 4 else 5)

/-- The REX byte (or none) the encoder writes for a register `d` in the ModRM `rm` field. -/
abbrev rexOf {w : Width} (d : Reg w) : Option (List UInt8) :=
  Enc.rex false false false (decide (8 ≤ (Enc.regCode d).num)) (Enc.regCode d).needRex
    (Enc.regCode d).noRex

/-- The value of `e` over `[a, a + len bs)`. -/
abbrev immV (L : Labels) (a : Int64) (bs : List UInt8) (e : ConstExpr) : Int :=
  (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt

/-- The encoder's bytes of `op d, imm`. -/
def RIShape (L : Labels) (a : Int64) (o : BOp) {w : Width} (d : Reg w) (e : ConstExpr)
    (bs : List UInt8) : Prop :=
  (Enc.isAcc d = true ∧ bs = (Enc.opsz w).1 ++ [accOpc o w] ++ Enc.leBytes (immV L a bs e) (wsz w) ∧
    Enc.inSU w.bits (immV L a bs e) = true) ∨
  (∃ rx, rexOf d = some rx ∧
    bs = (Enc.opsz w).1 ++ rx ++ [giOpc o w, Enc.modrm 3 o.digit (Enc.regCode d).num] ++
      Enc.leBytes (immV L a bs e) (wsz w) ∧ Enc.inSU w.bits (immV L a bs e) = true) ∨
  (w = .W16 ∧ o ≠ .test ∧ ∃ rx, rexOf d = some rx ∧
    bs = [0x66] ++ rx ++ [0x83, Enc.modrm 3 o.digit (Enc.regCode d).num] ++
      Enc.leBytes (immV L a bs e) 1 ∧
    (Enc.inS 8 (immV L a bs e) || (2 ^ 16 - 128 ≤ immV L a bs e && immV L a bs e < 2 ^ 16)) =
      true)

/-- A resolved form `H imm`: the bytes are `H` and the immediate's `n` bytes. -/
theorem resolve_imm {L : Labels} {a : Int64} {H : List UInt8} {e : ConstExpr} {n : Nat}
    {ok : Int → Bool} {bs : List UInt8}
    (h : Enc.resolve L a (Enc.lits H ++ [.num e n ok]) = some bs) :
    bs = H ++ Enc.leBytes (immV L a bs e) n ∧ ok (immV L a bs e) = true := by
  rw [resolve_eq] at h
  have hlen : ((Enc.lits H ++ [Enc.Piece.num e n ok]).map Enc.Piece.len).sum = H.length + n := by
    have e1 : ∀ H : List UInt8, (H.map fun _ => 1).sum = H.length := by
      intro H; induction H with
      | nil => rfl
      | cons _ _ ih => simp [ih]; omega
    simp [Enc.lits, Enc.Piece.len, Function.comp_def, e1]
  rw [hlen] at h
  cases hr : (Enc.lits H ++ [Enc.Piece.num e n ok]).mapM
      (pieceRes L ⟨a, a + Int64.ofNat (H.length + n)⟩) with
  | none => rw [hr] at h; cases h
  | some r =>
    rw [hr] at h
    simp only [Option.map_some, Option.some.injEq] at h
    obtain ⟨r₁, r₂, h1, h2, rfl⟩ := mapM_append_some hr
    rw [mapM_lits] at h1
    cases h1
    obtain ⟨hT, hok⟩ := tail_num (T := r₂.flatten) (by rw [h2]; rfl)
    have hbl : bs.length = H.length + n := by
      rw [← h, List.flatten_append, List.length_append, flatten_map_singleton, hT]; simp
    rw [← hbl] at hT hok
    refine ⟨?_, hok⟩
    have hb : bs = H ++ r₂.flatten := by rw [← h, List.flatten_append, flatten_map_singleton]
    rw [hT] at hb
    exact hb

theorem rex_reg_some {w : Width} (d : Reg w) : ∃ rx, rexOf d = some rx := by
  unfold rexOf Enc.rex
  split
  · split
    · rename_i h1 h2
      exfalso
      cases d with
      | low r w => cases w <;> simp [Enc.regCode] at h2
      | _ => simp [Enc.regCode] at h1
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem withModRM_reg (pre : List UInt8) (k : Nat) (hk : k < 8) {w : Width} (d : Reg w)
    (opc : List UInt8) (tails : List (List Enc.Piece)) {rx : List UInt8} (hrx : rexOf d = some rx) :
    Enc.withModRM pre false (Enc.digit k) (Enc.regMod d) opc tails =
      some (tails.map fun t => Enc.lits (pre ++ rx ++ opc ++ [Enc.modrm 3 k (Enc.regCode d).num]) ++
        t) := by
  simp only [rexOf] at hrx
  have h8 : decide (8 ≤ (Enc.digit k).num) = false := decide_eq_false (by simp [Enc.digit]; omega)
  simp only [Enc.withModRM, Enc.regMod]
  rw [h8]
  simp only [Enc.digit, Bool.false_or, hrx, Option.bind_eq_bind, Option.bind_some, List.nil_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, Option.some.injEq]
  apply List.map_congr_left
  intro t _
  simp [Enc.lits]

theorem immChoice_mem {ch : Enc.Choice} {s l cs : List (List Enc.Piece)} {c : List Enc.Piece}
    (h : Enc.immChoice ch (some s) (some l) = some cs) (hc : c ∈ cs) : c ∈ s ∨ c ∈ l := by
  cases ch <;> simp only [Enc.immChoice, Option.getD_some, Option.some.injEq] at h <;> subst h
  · exact List.mem_append.mp hc
  · exact .inl hc
  · exact .inr hc

theorem digit_lt (o : BOp) : o.digit < 8 := by cases o <;> decide

/-- A candidate form of `op d, imm` (`rx` the REX byte, or none, of `d`). -/
def RICand (o : BOp) {w : Width} (d : Reg w) (e : ConstExpr) (rx : List UInt8)
    (c : List Enc.Piece) : Prop :=
  (Enc.isAcc d = true ∧ c = Enc.lits ((Enc.opsz w).1 ++ [accOpc o w]) ++ [Enc.immFull w e]) ∨
  c = Enc.lits ((Enc.opsz w).1 ++ rx ++ [giOpc o w, Enc.modrm 3 o.digit (Enc.regCode d).num]) ++
    [Enc.immFull w e] ∨
  (w = .W16 ∧ o ≠ .test ∧
    c = Enc.lits ([0x66] ++ rx ++ [0x83, Enc.modrm 3 o.digit (Enc.regCode d).num]) ++
      [Enc.immS8 w e])

theorem forms_ri (o : BOp) {w : Width} (hw : Narrow w) (aw : Width) (h : Enc.Hint) (d : Reg w)
    (e : ConstExpr) {rx : List UInt8} (hrx : rexOf d = some rx) :
    ∃ cs, Enc.operationForms aw h (o.mk (.reg d) (.imm e)) = some cs ∧
      ∀ c ∈ cs, RICand o d e rx c := by
  rcases hw with rfl | rfl <;> cases o <;>
    simp (disch := decide) only [BOp.mk, Enc.operationForms, Enc.aluOp, Enc.testOp, Enc.opsz,
      Enc.rmMod, Enc.byteOr, Option.bind_eq_bind, Option.bind_some,
      withModRM_reg (d := d) (hrx := hrx), reduceCtorEq, ↓reduceIte, Bool.false_eq_true,
      List.nil_append, List.map_cons, List.map_nil]
  all_goals
    first
    | refine ⟨_, rfl, ?_⟩
    | cases h.imm <;> refine ⟨_, rfl, ?_⟩
  all_goals
    intro c hc
    by_cases hacc : (Enc.isAcc d && !h.noAcc) = true
    · have hacc' : Enc.isAcc d = true := by simp at hacc; exact hacc.1
      simp only [hacc, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil,
        Option.getD_some, or_false] at hc
      rcases hc with rfl | rfl | rfl <;>
        simp [RICand, hacc', accOpc, giOpc, BOp.digit, Enc.lits, Enc.opsz]
    · simp only [hacc, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, List.nil_append, Option.getD_some] at hc
      rcases hc with rfl | rfl | rfl <;>
        simp [RICand, accOpc, giOpc, BOp.digit, Enc.lits, Enc.opsz]

theorem immFull_narrow {w : Width} (hw : Narrow w) (e : ConstExpr) :
    Enc.immFull w e = .num e (wsz w) (Enc.inSU w.bits) := by
  rcases hw with rfl | rfl <;> rfl

theorem encodeAt_bop (L : Labels) (a : Int64) (h : Enc.Hint) (aw : Width) {w : Width} (o : BOp)
    (d : RegOrMem w) (x : Operand w) :
    Enc.encodeAt L a h (.regular aw w (o.mk d x)) =
      Enc.operationForms aw h (o.mk d x) >>= Enc.firstFit L a := by
  cases o <;> rfl

theorem enc_bop_ri {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} (o : BOp) {w : Width}
    (hw : Narrow w) {aw : Width} {d : Reg w} {e : ConstExpr} {bs : List UInt8}
    (he : Enc.encode L a n h (.regular aw w (o.mk (.reg d) (.imm e))) = some bs) :
    RIShape L a o d e bs := by
  obtain ⟨rx, hrx⟩ := rex_reg_some d
  obtain ⟨cs, hcs, hall⟩ := forms_ri o hw aw h d e hrx
  simp only [Enc.encode, encodeAt_bop, hcs, Option.bind_eq_bind, Option.bind_some] at he
  split at he
  · rename_i bs' hff
    split at he
    · cases he
      obtain ⟨c, hc, hres⟩ := firstFit_mem hff
      rcases hall c hc with ⟨hacc, rfl⟩ | rfl | ⟨rfl, ht, rfl⟩
      · rw [immFull_narrow hw] at hres
        obtain ⟨hb, hok⟩ := resolve_imm hres
        exact .inl ⟨hacc, hb, hok⟩
      · rw [immFull_narrow hw] at hres
        obtain ⟨hb, hok⟩ := resolve_imm hres
        exact .inr (.inl ⟨rx, hrx, by simpa using hb, hok⟩)
      · obtain ⟨hb, hok⟩ := resolve_imm hres
        refine .inr (.inr ⟨rfl, ht, rx, hrx, by simpa using hb, ?_⟩)
        simpa [Width.bits, show (Width.W16 != Width.W64) = true from rfl] using hok
    · cases he
  · cases he

end KrakenRefinement.Sim.Narrow
