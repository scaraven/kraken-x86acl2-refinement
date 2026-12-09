import KrakenRefinement.Sim.Bridge.MovIdx

/-!
# Encoder side of B4 `NarrowMem`: one shape lemma for every base(+index) memory form

Every B4 memory form is emitted by `withModRM pre W rc m opc [tl]` with `m` the `memMod` of
`[b + e]` or `[b + x*s + e]` and `tl` the tail (no piece, or one immediate field). `enc_ashape`
derives the bytes from that one fact, for every hint and every prefix `pre`, REX need and tail:
`AShape` is `P ++ ModRM [SIB] [disp] T` with the three ModRM `mod` values, the displacement's
value `v` taken over the whole instruction, and `T` the resolved tail. The proof goes through
the generic `firstFit_mem` and `resolve_split` rather than a case split at concrete offsets.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open KrakenRefinement.Model

namespace KrakenRefinement.Sim.NarrowMem

/-- The ModRM `rm` field of `[b]` (`ix = none`) or `[b + x*s]`. -/
def rmB (b : Reg64) : Option AddrIndex → Nat
  | none => rmOf b
  | some _ => 4

/-- The SIB bytes of `[b]` or `[b + x*s]`. -/
def sibB (b : Reg64) : Option AddrIndex → List UInt8
  | none => sibOf b
  | some ⟨x, s⟩ => [sibIdx s x b]

/-- The bytes `P ++ ModRM S [disp] T` of a ModRM memory form: prefix and opcode bytes `P`,
ModRM `reg` field `rg` and `rm` field `rm`, SIB bytes `S`, tail bytes `T`, the displacement's value
`v` over the whole instruction; `z` is the side condition of the `mod = 00` form. -/
def CShape (L : Labels) (a : Int64) (P : List UInt8) (rg rm : Nat) (S : List UInt8) (z : Prop)
    (e : ConstExpr) (T : List UInt8) (bs : List UInt8) : Prop :=
  let v := (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
  (bs = P ++ Enc.modrm 0 rg rm :: (S ++ T) ∧ v = 0 ∧ z) ∨
  (bs = P ++ Enc.modrm 1 rg rm :: (S ++ (Enc.leBytes v 1 ++ T)) ∧ Enc.inS 8 v) ∨
  (bs = P ++ Enc.modrm 2 rg rm :: (S ++ (Enc.leBytes v 4 ++ T)) ∧ Enc.inS 32 v)

/-- `CShape` for the operand `[b + e]` (`ix = none`) or `[b + x*s + e]`. -/
def AShape (L : Labels) (a : Int64) (P : List UInt8) (rg : Nat) (b : Reg64) (ix : Option AddrIndex)
    (e : ConstExpr) (T : List UInt8) (bs : List UInt8) : Prop :=
  CShape L a P rg (rmB b ix) (sibB b ix) (Enc.regNum b % 8 ≠ 5) e T bs

/-- One piece resolved over the range `p`. -/
def pieceRes (L : Labels) (p : Std.Rco Int64) : Enc.Piece → Option (List UInt8)
  | .lit b => some [b]
  | .num e n ok =>
    let v := (@ConstExpr.interp! L e p).toInt
    if ok v then some (Enc.leBytes v n) else none

theorem resolve_eq (L : Labels) (a : Int64) (ps : List Enc.Piece) :
    Enc.resolve L a ps =
      (ps.mapM (pieceRes L ⟨a, a + Int64.ofNat (ps.map Enc.Piece.len).sum⟩)).map List.flatten := by
  unfold Enc.resolve pieceRes
  rfl

theorem firstFit_mem {L : Labels} {a : Int64} :
    ∀ {cs : List (List Enc.Piece)} {bs : List UInt8}, Enc.firstFit L a cs = some bs →
      ∃ c ∈ cs, Enc.resolve L a c = some bs
  | [], _, h => by simp [Enc.firstFit] at h
  | c :: cs, bs, h => by
    simp only [Enc.firstFit] at h
    cases hc : Enc.resolve L a c with
    | some r => rw [hc] at h; cases h; exact ⟨c, by simp, hc⟩
    | none =>
      rw [hc, Option.none_or] at h
      obtain ⟨c', hc', hr⟩ := firstFit_mem h
      exact ⟨c', by simp [hc'], hr⟩

theorem mapM_append_some {f : Enc.Piece → Option (List UInt8)} :
    ∀ {l₁ l₂ : List Enc.Piece} {r : List (List UInt8)}, (l₁ ++ l₂).mapM f = some r →
      ∃ r₁ r₂, l₁.mapM f = some r₁ ∧ l₂.mapM f = some r₂ ∧ r = r₁ ++ r₂
  | [], l₂, r, h => ⟨[], r, rfl, by simpa using h, rfl⟩
  | x :: l₁, l₂, r, h => by
    simp only [List.cons_append, List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hr : (l₁ ++ l₂).mapM f with
      | none => simp [hx, hr] at h
      | some r' =>
        simp only [hx, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨r₁, r₂, h1, h2, rfl⟩ := mapM_append_some hr
        exact ⟨y :: r₁, r₂, by simp [List.mapM_cons, hx, h1], h2, by rw [← h]; rfl⟩

theorem mapM_lits (L : Labels) (p : Std.Rco Int64) (H : List UInt8) :
    (Enc.lits H).mapM (pieceRes L p) = some (H.map fun b => [b]) := by
  induction H with
  | nil => rfl
  | cons b H ih => simp [Enc.lits, List.mapM_cons, pieceRes] at ih ⊢; rw [ih]; rfl

theorem pieceRes_len {L : Labels} {p : Std.Rco Int64} {c : Enc.Piece} {r : List UInt8}
    (h : pieceRes L p c = some r) : r.length = c.len := by
  cases c with
  | lit b => simp [pieceRes] at h; subst h; rfl
  | num e n ok =>
    simp only [pieceRes] at h
    split at h
    · cases h; simp [Enc.Piece.len]
    · cases h

theorem mapM_len {L : Labels} {p : Std.Rco Int64} :
    ∀ {ps : List Enc.Piece} {r : List (List UInt8)}, ps.mapM (pieceRes L p) = some r →
      r.flatten.length = (ps.map Enc.Piece.len).sum
  | [], r, h => by simp at h; subst h; rfl
  | c :: ps, r, h => by
    simp only [List.mapM_cons] at h
    cases hc : pieceRes L p c with
    | none => simp [hc] at h
    | some y =>
      cases hr : ps.mapM (pieceRes L p) with
      | none => simp [hc, hr] at h
      | some r' =>
        simp only [hc, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        subst h
        simp [pieceRes_len hc, mapM_len hr]

theorem resolve_form {L : Labels} {a : Int64} {H : List UInt8} {m : UInt8} {S : List UInt8}
    {d tl : List Enc.Piece} {bs : List UInt8}
    (h : Enc.resolve L a (Enc.lits H ++ (Enc.Piece.lit m :: (Enc.lits S ++ d)) ++ tl) = some bs) :
    ∃ D T, (d.mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩)).map List.flatten = some D ∧
      (tl.mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
      bs = H ++ m :: (S ++ (D ++ T)) := by
  rw [resolve_eq] at h
  generalize hps : Enc.lits H ++ (Enc.Piece.lit m :: (Enc.lits S ++ d)) ++ tl = ps at h
  cases hr : ps.mapM (pieceRes L ⟨a, a + Int64.ofNat (ps.map Enc.Piece.len).sum⟩) with
  | none => rw [hr] at h; cases h
  | some r =>
    rw [hr] at h
    cases h
    have hlen := mapM_len hr
    rw [hlen]
    subst hps
    obtain ⟨r₁, r₂, h1, h2, rfl⟩ := mapM_append_some hr
    obtain ⟨r₃, r₄, h3, h4, rfl⟩ := mapM_append_some h1
    rw [mapM_lits] at h3; cases h3
    simp only [List.mapM_cons, pieceRes, Option.bind_eq_bind, Option.bind_some] at h4
    cases h5 : (Enc.lits S ++ d).mapM (pieceRes L ⟨a, a + Int64.ofNat
        ((Enc.lits H ++ Enc.Piece.lit m :: (Enc.lits S ++ d) ++ tl).map Enc.Piece.len).sum⟩) with
    | none => rw [h5] at h4; cases h4
    | some r₅ =>
      rw [h5] at h4; cases h4
      obtain ⟨r₆, r₇, h6, h7, rfl⟩ := mapM_append_some h5
      rw [mapM_lits] at h6; cases h6
      refine ⟨r₇.flatten, r₂.flatten, by rw [h7]; rfl, by rw [h2]; rfl, ?_⟩
      have hs : ∀ l : List UInt8, (l.map fun b => [b]).flatten = l := by
        intro l; induction l <;> simp_all
      simp [List.flatten_append, hs]

theorem ff_shape {L : Labels} {a : Int64} {H : List UInt8} {rg rm : Nat} {S : List UInt8}
    {ch : Enc.Choice} {z : Bool} {e : ConstExpr} {tl : List Enc.Piece} {bs : List UInt8}
    (hf : Enc.firstFit L a (((Enc.dispCands .W64 ch z e).map fun x =>
      Enc.Piece.lit (Enc.modrm x.1 rg rm) :: (Enc.lits S ++ x.2)).flatMap fun body =>
        [tl].map fun t => Enc.lits H ++ body ++ t) = some bs) :
    ∃ T, (tl.mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
      let v := (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
      (bs = H ++ Enc.modrm 0 rg rm :: (S ++ T) ∧ v = 0 ∧ z = true) ∨
      (bs = H ++ Enc.modrm 1 rg rm :: (S ++ (Enc.leBytes v 1 ++ T)) ∧ Enc.inS 8 v) ∨
      (bs = H ++ Enc.modrm 2 rg rm :: (S ++ (Enc.leBytes v 4 ++ T)) ∧ Enc.inS 32 v) := by
  obtain ⟨c, hc, hr⟩ := firstFit_mem hf
  simp only [List.flatMap, List.map_cons, List.map_nil, List.mem_flatten, List.mem_map] at hc
  obtain ⟨_, ⟨body, ⟨x, hx, rfl⟩, rfl⟩, hc⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  obtain ⟨D, T, hD, hT, hbs⟩ := resolve_form hr
  refine ⟨T, hT, ?_⟩
  intro v
  have hnum : ∀ (k : Nat) (ok : Int → Bool), Option.map List.flatten
      (List.mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩) [Enc.Piece.num e k ok]) = some D →
      D = Enc.leBytes v k ∧ ok v = true := by
    intro k ok h
    simp only [List.mapM_cons, List.mapM_nil, pieceRes] at h
    split at h
    · simp at h; exact ⟨h.symm, by assumption⟩
    · simp at h
  simp only [Enc.dispCands] at hx
  cases ch <;> simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  all_goals first
    | (rcases hx with (hx | hx) | hx | hx) | (rcases hx with hx | hx | hx) | skip
  all_goals first
    | (split at hx <;> simp at hx) | skip
  all_goals try subst hx
  all_goals simp only at hD hbs
  all_goals first
    | (obtain ⟨rfl, h0⟩ := hnum 0 _ hD
       exact Or.inl ⟨by simpa [Enc.leBytes] using hbs, by simpa [Enc.dispVal] using h0, by assumption⟩)
    | (obtain ⟨rfl, h8⟩ := hnum 1 _ hD
       exact Or.inr (Or.inl ⟨hbs, by simpa [Enc.dispFits, Enc.dispVal] using h8⟩))
    | (obtain ⟨rfl, h32⟩ := hnum 4 _ hD
       exact Or.inr (Or.inr ⟨hbs, by simpa [Enc.dispFits, Enc.dispVal] using h32⟩))

theorem memMod_bd (ch : Enc.Choice) (b : Reg64) (e : ConstExpr) :
    Enc.memMod .W64 ch ⟨some (.reg b), none, e⟩ = some (Enc.Mod.mk false (decide (8 ≤ Enc.regNum b)) false false []
      fun reg => (Enc.dispCands .W64 ch (Enc.regNum b % 8 != 5) e).map fun x =>
        Enc.Piece.lit (Enc.modrm x.1 reg (rmB b none)) :: (Enc.lits (sibB b none) ++ x.2)) := by
  simp only [Enc.memMod, rmB, sibB, rmOf, sibOf]
  by_cases h4 : Enc.regNum b % 8 = 4 <;> simp [h4, Enc.lits]

theorem memMod_bi (ch : Enc.Choice) (b x : Reg64) (s : Width) (e : ConstExpr) (hx : x ≠ .rsp) :
    Enc.memMod .W64 ch ⟨some (.reg b), some ⟨x, s⟩, e⟩ = some (Enc.Mod.mk (decide (8 ≤ Enc.regNum x)) (decide (8 ≤ Enc.regNum b)) false false []
      fun reg => (Enc.dispCands .W64 ch (Enc.regNum b % 8 != 5) e).map fun y =>
        Enc.Piece.lit (Enc.modrm y.1 reg (rmB b (some ⟨x, s⟩))) ::
          (Enc.lits (sibB b (some ⟨x, s⟩)) ++ y.2)) := by
  simp [Enc.memMod, rmB, sibB, sibIdx, hx, Enc.lits]

/-- The bytes of any ModRM memory form with base `b` (and index `ix`), prefix `pre`, REX.W `W`,
`reg` code `rc`, opcode bytes `opc` and tail `tl`, under every hint. -/
theorem enc_ashape {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {i : Instr}
    {bs : List UInt8} {pre opc : List UInt8} {W : Bool} {rc : Enc.RegCode} {tl : List Enc.Piece}
    {b : Reg64} {ix : Option AddrIndex} {e : ConstExpr} {X : Bool}
    (hm : Enc.memMod .W64 h.disp ⟨some (.reg b), ix, e⟩ =
      some (Enc.Mod.mk X (decide (8 ≤ Enc.regNum b)) false false [] fun reg =>
        (Enc.dispCands .W64 h.disp (Enc.regNum b % 8 != 5) e).map fun y =>
          Enc.Piece.lit (Enc.modrm y.1 reg (rmB b ix)) :: (Enc.lits (sibB b ix) ++ y.2)))
    (hop : Enc.encodeAt L a h i = (Enc.memMod .W64 h.disp ⟨some (.reg b), ix, e⟩ >>= fun m =>
      Enc.withModRM pre W rc m opc [tl]) >>= Enc.firstFit L a)
    (he : Enc.encode L a n h i = some bs) :
    n = bs.length ∧ ∃ rx T,
      Enc.rex W (decide (8 ≤ rc.num)) X (decide (8 ≤ Enc.regNum b)) rc.needRex rc.noRex =
        some rx ∧
      (tl.mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
      AShape L a (pre ++ rx ++ opc) rc.num b ix e T bs := by
  simp only [Enc.encode, hop, hm] at he
  cases hr : Enc.rex W (decide (8 ≤ rc.num)) X (decide (8 ≤ Enc.regNum b)) rc.needRex rc.noRex
    with
  | none =>
    simp [Enc.withModRM, hr] at he
  | some rx =>
    simp only [Enc.withModRM, hr, Bool.or_false, Option.bind_eq_bind, Option.bind_some,
      List.nil_append] at he
    split at he
    · rename_i bs' hbs'
      split at he
      · rename_i hl
        cases he
        refine ⟨hl.symm, rx, ?_⟩
        obtain ⟨T, hT, hc⟩ := ff_shape (H := pre ++ rx ++ opc) hbs'
        refine ⟨T, rfl, hT, ?_⟩
        unfold AShape CShape
        rcases hc with ⟨h1, h2, h3⟩ | hc | hc
        · exact Or.inl ⟨h1, h2, by simpa using h3⟩
        · exact Or.inr (Or.inl hc)
        · exact Or.inr (Or.inr hc)
      · cases he
    · cases he

end KrakenRefinement.Sim.NarrowMem
