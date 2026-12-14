import KrakenRefinement.Manual.Sim.EvexMemRun
import KrakenRefinement.Manual.Sim.Evex

/-!
# EVEX compressed displacement (`disp8*N`): the encoder's bytes and the effective address

The EVEX memory forms are encoded with `Enc.memModN N` (`Encoder/Vex.lean`): after a base register
the displacement is absent (mod = 00), the scaled byte `c` with displacement `N·c` (mod = 01), or a
32-bit field (mod = 10). This file holds what the EVEX memory cells need about it:
* `memModN_bd`, `memModN_bi`, `memModN_eq_long`: `Enc.memModN` unfolded per operand kind; on a
  `rip`-relative or base-less operand it is `Enc.memMod .long`;
* `ff_shapeN`: the bytes of the first candidate that fits (`ff_shape` for `dispCandsN`);
* `NShape`: the bytes of an EVEX memory form: stage S7's operand bytes (`GShape`) with
  ModRM.mod ≠ 01, or ModRM.mod = 01 after a base register with the byte `c`, `N·c` the
  displacement;
* `nshape_split`: from `NShape`, an operand with the same base and index whose `GShape` the bytes
  satisfy (for mod = 01: the displacement `c`, as stage S7's 8-bit form);
* `krAddrAny_disp8N`: Kraken's address with displacement `N·c` is that with displacement `c` plus
  `(N - 1)·c`, as `evexEA` computes;
* `evexEA_run_ne`, `evexEA_run_one`: the runs of `evexEA` (`Manual/ExecMem.lean`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Sim KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.AddrAny

namespace KrakenRefinement.Manual

/-! ## `Enc.memModN` unfolded -/

theorem memModN_bd (N : Nat) (ch : Enc.Choice) (b : Reg64) (e : ConstExpr) :
    Enc.memModN N .W64 ch ⟨some (.reg b), none, e⟩ =
      some (Enc.Mod.mk false (decide (8 ≤ Enc.regNum b)) false false []
        fun reg => (Enc.dispCandsN N .W64 ch (Enc.regNum b % 8 != 5) e).map fun x =>
          Enc.Piece.lit (Enc.modrm x.1 reg (rmB b none)) :: (Enc.lits (sibB b none) ++ x.2)) := by
  simp only [Enc.memModN, rmB, sibB, Sim.rmOf, sibOf]
  by_cases h4 : Enc.regNum b % 8 = 4 <;> simp [h4, Enc.lits]

theorem memModN_bi (N : Nat) (ch : Enc.Choice) (b x : Reg64) (s : Width) (e : ConstExpr)
    (hx : x ≠ .rsp) :
    Enc.memModN N .W64 ch ⟨some (.reg b), some ⟨x, s⟩, e⟩ =
      some (Enc.Mod.mk (decide (8 ≤ Enc.regNum x)) (decide (8 ≤ Enc.regNum b)) false false []
        fun reg => (Enc.dispCandsN N .W64 ch (Enc.regNum b % 8 != 5) e).map fun y =>
          Enc.Piece.lit (Enc.modrm y.1 reg (rmB b (some ⟨x, s⟩))) ::
            (Enc.lits (sibB b (some ⟨x, s⟩)) ++ y.2)) := by
  simp [Enc.memModN, rmB, sibB, sibIdx, hx, Enc.lits]

/-- Without a base register `Enc.memModN` is `Enc.memMod` with a 32-bit displacement. -/
theorem memModN_eq_long (N : Nat) (ch : Enc.Choice) (A : AddrExpr)
    (hb : ∀ b, A.base ≠ some (.reg b)) : Enc.memModN N .W64 ch A = Enc.memMod .W64 .long A := by
  obtain ⟨base, ix, e⟩ := A
  match base with
  | some (.reg b) => exact absurd rfl (hb b)
  | some .rip => cases ix <;> rfl
  | none =>
    cases ix with
    | none => rfl
    | some ai =>
      obtain ⟨x, s⟩ := ai
      by_cases hx : x = .rsp <;> simp [Enc.memModN, Enc.memMod, hx]

/-! ## The candidate that fits -/

theorem mem_disp8N {N : Nat} {e : ConstExpr} {y : Nat × List Enc.Piece}
    (hy : y ∈ Enc.disp8N N .W64 e) :
    ∃ c : Int, -128 ≤ c ∧ c < 128 ∧
      y = (1, Enc.Piece.num e 0 (fun v => Enc.dispVal .W64 v == (N : Int) * c) ::
        Enc.lits (Enc.leBytes c 1)) := by
  simp only [Enc.disp8N, List.mem_map, List.mem_range] at hy
  obtain ⟨j, hj, rfl⟩ := hy
  exact ⟨(j : Int) - 128, by omega, by omega, rfl⟩

/-- `ff_shape` for the candidates `Enc.dispCandsN`: no displacement, the scaled byte `c` with
`v = N·c`, or a 32-bit displacement. -/
theorem ff_shapeN {L : Labels} {a : Int64} {H : List UInt8} {rg rm : Nat} {S : List UInt8}
    {N : Nat} {ch : Enc.Choice} {z : Bool} {e : ConstExpr} {tl : List Enc.Piece}
    {bs : List UInt8}
    (hf : Enc.firstFit L a (((Enc.dispCandsN N .W64 ch z e).map fun x =>
      Enc.Piece.lit (Enc.modrm x.1 rg rm) :: (Enc.lits S ++ x.2)).map fun body =>
        Enc.lits H ++ body ++ tl) = some bs) :
    ∃ T, (tl.mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
      let v := (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
      (bs = H ++ Enc.modrm 0 rg rm :: (S ++ T) ∧ v = 0 ∧ z = true) ∨
      (∃ c : Int, -128 ≤ c ∧ c < 128 ∧ v = N * c ∧
        bs = H ++ Enc.modrm 1 rg rm :: (S ++ (Enc.leBytes c 1 ++ T))) ∨
      (bs = H ++ Enc.modrm 2 rg rm :: (S ++ (Enc.leBytes v 4 ++ T)) ∧ Enc.inS 32 v) := by
  obtain ⟨c, hc, hr⟩ := firstFit_mem hf
  simp only [List.mem_map] at hc
  obtain ⟨body, ⟨x, hx, rfl⟩, rfl⟩ := hc
  obtain ⟨D, T, hD, hT, hbs⟩ := resolve_form hr
  refine ⟨T, hT, ?_⟩
  intro v
  have hnum : ∀ (k : Nat) (ok : Int → Bool), Option.map List.flatten
      (List.mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩) [Enc.Piece.num e k ok]) =
        some D →
      D = Enc.leBytes v k ∧ ok v = true := by
    intro k ok h
    simp only [List.mapM_cons, List.mapM_nil, pieceRes] at h
    split at h
    · simp at h; exact ⟨h.symm, by assumption⟩
    · simp at h
  have h8 : ∀ (c : Int),
      x = (1, Enc.Piece.num e 0 (fun v => Enc.dispVal .W64 v == (N : Int) * c) ::
      Enc.lits (Enc.leBytes c 1)) → -128 ≤ c → c < 128 →
      (∃ c : Int, -128 ≤ c ∧ c < 128 ∧ v = N * c ∧
        bs = H ++ Enc.modrm 1 rg rm :: (S ++ (Enc.leBytes c 1 ++ T))) := by
    intro c hxc hc1 hc2
    subst hxc
    simp only [List.mapM_cons, pieceRes, Option.bind_eq_bind] at hD
    split at hD
    · rename_i hok
      rw [mapM_lits] at hD
      simp only [Option.bind_some, Option.pure_def, Option.map_some, Option.some.injEq] at hD
      refine ⟨c, hc1, hc2, by simpa [Enc.dispVal] using hok, ?_⟩
      rw [hbs, ← hD]
      simp [Enc.leBytes]
    · simp at hD
  simp only [Enc.dispCandsN] at hx
  cases ch with
  | auto =>
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (hx | hx) | hx
    · split at hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        obtain ⟨rfl, h0⟩ := hnum 0 _ hD
        exact Or.inl ⟨by simpa [Enc.leBytes] using hbs, by simpa [Enc.dispVal] using h0,
          by assumption⟩
      · simp at hx
    · obtain ⟨c, hc1, hc2, hxc⟩ := mem_disp8N hx
      exact Or.inr (Or.inl (h8 c hxc hc1 hc2))
    · subst hx
      obtain ⟨rfl, h32⟩ := hnum 4 _ hD
      exact Or.inr (Or.inr ⟨hbs, by simpa [Enc.dispFits, Enc.dispVal] using h32⟩)
  | short =>
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx
    · obtain ⟨c, hc1, hc2, hxc⟩ := mem_disp8N hx
      exact Or.inr (Or.inl (h8 c hxc hc1 hc2))
    · subst hx
      obtain ⟨rfl, h32⟩ := hnum 4 _ hD
      exact Or.inr (Or.inr ⟨hbs, by simpa [Enc.dispFits, Enc.dispVal] using h32⟩)
  | long =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    obtain ⟨rfl, h32⟩ := hnum 4 _ hD
    exact Or.inr (Or.inr ⟨hbs, by simpa [Enc.dispFits, Enc.dispVal] using h32⟩)

/-! ## The bytes -/

/-- The bytes `bs` of an EVEX memory form with head `H` (the bytes before ModRM), ModRM.reg `rg`,
operand `A` with `disp8*N` scale `N`, and tail `T` (the immediate): stage S7's operand bytes
with ModRM.mod ≠ 01, or, after a base register, ModRM.mod = 01 with the displacement byte `c`,
where `N·c` is the displacement. -/
def NShape (L : Labels) (a : Int64) (H : List UInt8) (rg N : Nat) (A : AddrExpr)
    (T bs : List UInt8) : Prop :=
  (GShape L a H rg A T bs ∧
    ∃ md rm, md ≠ 1 ∧ md < 4 ∧ bs[H.length]? = some (Enc.modrm md rg rm)) ∨
  ∃ (b : Reg64) (c : Int), A.base = some (.reg b) ∧ -128 ≤ c ∧ c < 128 ∧
    (@ConstExpr.interp! L A.disp ⟨a, a + Int64.ofNat bs.length⟩).toInt = N * c ∧
    bs = H ++ Enc.modrm 1 rg (rmB b A.idx) :: (sibB b A.idx ++ (Enc.leBytes c 1 ++ T))

/-- A byte value `c`, as an 8-bit vector sign-extended to 64 bits, is `c` at 64 bits. -/
theorem ofInt8_signExtend64 (c : Int) (h1 : -128 ≤ c) (h2 : c < 128) :
    (BitVec.ofInt 8 c).signExtend 64 = BitVec.ofInt 64 c := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt, BitVec.toInt_ofInt,
    Int.bmod_eq_of_le (by simp; omega) (by simp; omega),
    Int.bmod_eq_of_le (by simp; omega) (by simp; omega)]

/-- A byte value `c` round-trips through `Int64.ofInt`. -/
theorem int64_ofInt_toInt8 (c : Int) (h1 : -128 ≤ c) (h2 : c < 128) :
    (Int64.ofInt c).toInt = c := by
  rw [Int64.toInt_ofInt, Int.bmod_eq_of_le] <;> simp only [Int64.size] <;> omega

/-- Kraken's address with displacement `N·c` is its address with displacement `c` plus
`(N - 1)·sext(c)`: the scaling `evexEA` adds to the model's unscaled address. -/
theorem krAddrAny_disp8N [Labels] (regs : Reg64s) (b : Reg64) (ix : Option AddrIndex)
    (e : ConstExpr) (p : Std.Rco Int64) {N : Nat} {c : Int} (hN : 1 ≤ N) (hc1 : -128 ≤ c)
    (hc2 : c < 128) (hv : (e.interp! p).toInt = N * c) :
    krAddrAny regs ⟨some (.reg b), ix, .int64 (Int64.ofInt c)⟩ p +
        BitVec.ofNat 64 (N - 1) * (BitVec.ofInt 8 c).signExtend 64 =
      krAddrAny regs ⟨some (.reg b), ix, e⟩ p := by
  simp only [krAddrAny, AddrExpr.interp, ConstExpr.interp!, hv, int64_ofInt_toInt8 c hc1 hc2,
    ofInt8_signExtend64 c hc1 hc2, Width.bits, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]
  have key : ∀ X : Int, BitVec.ofInt 64 (X + c) + BitVec.ofNat 64 (N - 1) * BitVec.ofInt 64 c =
      BitVec.ofInt 64 (X + N * c) := by
    intro X
    rw [show (BitVec.ofNat 64 (N - 1)) = BitVec.ofInt 64 ((N - 1 : Nat) : Int) by simp,
      ← BitVec.ofInt_mul, ← BitVec.ofInt_add]
    congr 1
    rw [Int.ofNat_sub hN, Int.sub_mul, Int.natCast_one, Int.one_mul]
    omega
  exact key _

/-- `NShape` as stage S7's operand bytes of an operand with the same base and index: the operand
itself (ModRM.mod ≠ 01), or (mod = 01) the displacement `c`. -/
theorem nshape_split {L : Labels} {a : Int64} {H : List UInt8} {rg N : Nat} {A : AddrExpr}
    {T bs : List UInt8} (h : NShape L a H rg N A T bs) :
    ∃ d : ConstExpr, GShape L a H rg ⟨A.base, A.idx, d⟩ T bs ∧
      ((d = A.disp ∧
          ∃ md rm, md ≠ 1 ∧ md < 4 ∧ bs[H.length]? = some (Enc.modrm md rg rm)) ∨
       ∃ (b : Reg64) (c : Int), A.base = some (.reg b) ∧ -128 ≤ c ∧ c < 128 ∧
         d = .int64 (Int64.ofInt c) ∧
         (@ConstExpr.interp! L A.disp ⟨a, a + Int64.ofNat bs.length⟩).toInt = N * c ∧
         bs = H ++ Enc.modrm 1 rg (rmB b A.idx) :: (sibB b A.idx ++ (Enc.leBytes c 1 ++ T))) := by
  rcases h with ⟨hg, hm⟩ | ⟨b, c, hb, hc1, hc2, hv, hbs⟩
  · exact ⟨A.disp, hg, Or.inl ⟨rfl, hm⟩⟩
  · refine ⟨.int64 (Int64.ofInt c), ?_, Or.inr ⟨b, c, hb, hc1, hc2, rfl, hv, hbs⟩⟩
    obtain ⟨base, ix, e⟩ := A
    simp only at hb hbs
    subst hb
    show AShape L a H rg b ix (.int64 (Int64.ofInt c)) T bs
    unfold AShape CShape
    refine Or.inr (Or.inl ⟨?_, ?_⟩) <;>
      simp only [ConstExpr.interp!, int64_ofInt_toInt8 c hc1 hc2]
    · exact hbs
    · simp [Enc.inS]; omega

/-- The length of the SIB bytes of `[b + ix]`: one exactly when ModRM.rm is `100`. -/
theorem sibB_length (b : Reg64) (ix : Option AddrIndex) :
    (sibB b ix).length = if rmB b ix = 4 then 1 else 0 := by
  cases ix with
  | none =>
    simp only [sibB, rmB, sibOf, Sim.rmOf]
    by_cases h : Enc.regNum b % 8 = 4 <;> simp [h]
  | some ai => rfl

theorem rmB_lt (b : Reg64) (ix : Option AddrIndex) : rmB b ix < 8 := by
  cases ix with
  | none =>
    simp only [rmB, Sim.rmOf]
    split <;> omega
  | some ai => simp [rmB]

theorem ofNat3_eq_four {r : Nat} (hr : r < 8) : BitVec.ofNat 3 r = (4 : BitVec 3) ↔ r = 4 := by
  obtain ⟨k, rfl⟩ : ∃ k : Fin 8, k.val = r := ⟨⟨r, hr⟩, rfl⟩
  revert k; decide

/-! ## `evexEA` -/

variable [SailChoice]

/-- `evexEA` with ModRM.mod ≠ 01: the model's address. -/
theorem evexEA_run_ne {σ : XState} {pc : BitVec 64} {m : MemDec} {ea : BitVec 64}
    (h : modOf m.modrm ≠ 1) : (evexEA pc m ea).run σ = .ok ea σ := by
  rw [evexEA, ite_eq_right_of_eq_false _ _ (eq_false h)]
  rfl

/-- `evexEA` with ModRM.mod = 01: the displacement byte `d` at `pc + M`, scaled. -/
theorem evexEA_run_one {σ : XState} (hU : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {m : MemDec} {ea : BitVec 64} (h : modOf m.modrm = 1)
    {d : BitVec 8} (hd : σ.mem[memKey (pc + BitVec.ofNat 64 m.M)]? = some d) :
    (evexEA pc m ea).run σ =
      .ok (ea + BitVec.ofNat 64 (4 * m.KL - 1) * d.signExtend 64) σ := by
  simp only [evexEA, h, ↓reduceIte, run_bind, rme08_fetch_run hU hrip _ hd, run_pure]

/-- The effective address of an EVEX memory form with ModRM.mod = 01 after a base register: the
model's address of the operand with displacement `c` (the byte), through `evexEA`, is Kraken's
address with displacement `N·c`. -/
theorem evexEA_disp8N {σ : XState} (hU : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {bs : List UInt8}
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    {H : List UInt8} (hH : H.length = 5) {rg : Nat} {b : Reg64} {ix : Option AddrIndex} {c : Int}
    {T : List UInt8} (hc1 : -128 ≤ c) (hc2 : c < 128)
    (hbs : bs = H ++ Enc.modrm 1 rg (rmB b ix) :: (sibB b ix ++ (Enc.leBytes c 1 ++ T)))
    {m : MemDec} (hmod : m.modrm = (Enc.modrm 1 rg (rmB b ix)).toBitVec)
    (hM : m.M = 6 + if rmOf m.modrm = 4 then 1 else 0) {N : Nat} (hN : 4 * m.KL = N)
    (hN1 : 1 ≤ N) [Labels] (regs : Reg64s) (e : ConstExpr) (p : Std.Rco Int64)
    (hv : (e.interp! p).toInt = N * c) :
    (evexEA pc m (krAddrAny regs ⟨some (.reg b), ix, .int64 (Int64.ofInt c)⟩ p)).run σ =
      .ok (krAddrAny regs ⟨some (.reg b), ix, e⟩ p) σ := by
  obtain ⟨hmd, -, hrmf⟩ := modrm_fields_any 1 rg (rmB b ix) (by decide)
  have hmod1 : modOf m.modrm = 1 := by rw [hmod, modOf_get, hmd]; rfl
  have hrm : rmOf m.modrm = BitVec.ofNat 3 (rmB b ix) := by rw [hmod, rmOf_get, hrmf]
  have hS : (sibB b ix).length = if rmOf m.modrm = 4 then 1 else 0 := by
    rw [sibB_length, hrm]
    by_cases h4 : rmB b ix = 4
    · simp [h4]
    · have h4' : ¬ BitVec.ofNat 3 (rmB b ix) = (4 : BitVec 3) :=
        fun h => h4 ((ofNat3_eq_four (rmB_lt b ix)).1 h)
      simp only [h4, h4', ↓reduceIte]
  have hMS : m.M = H.length + 1 + (sibB b ix).length := by rw [hM, hS, hH]
  have hget : bs[m.M]? = (Enc.leBytes c 1)[0]? := by
    rw [hbs, hMS, List.getElem?_append_right (by omega), show H.length + 1 + (sibB b ix).length -
      H.length = (sibB b ix).length + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by omega), Nat.sub_self, List.getElem?_append_left (by simp)]
  have hj : m.M < bs.length := by
    rcases Nat.lt_or_ge m.M bs.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hget
      simp [Enc.leBytes] at hget
  have hd : σ.mem[memKey (pc + BitVec.ofNat 64 m.M)]? = some (BitVec.ofInt 8 c) := by
    rw [hbytes _ hj, ← leBytes_one, ← hget, List.getElem?_eq_getElem hj]
    rfl
  rw [evexEA_run_one hU hrip hmod1 hd, hN, krAddrAny_disp8N regs b ix e p hN1 hc1 hc2 hv]

end KrakenRefinement.Manual
