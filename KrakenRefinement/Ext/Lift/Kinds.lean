import KrakenRefinement.Lift.Kinds

/-!
# The extended classifier `rspKindX` and what each new class guarantees

`rspKind` (`Lift/Kinds.lean`) sends `mul`, `imul1`, `mulx`, `rcl`, `rcr`, `movs`, `stos`, every
`jmp` that is not to a label, and every `.avx` instruction to `other`, so a program containing
one of them fails `StackDiscipline`. `rspKindX` (`doc/design/EXTEND-ABC.md` §2.6, decision D-R
(a)) keeps `rspKind`'s answer wherever it is not `other`, and otherwise asks `extraKind`:

* `mul`, `imul1` (write `rax`/`rdx` or `ax`), `mulx` (writes `hi` and `lo`, neither `rsp`-based),
  `rcl`, `rcr` (destination not `rsp`-based), `movs`, `stos` (with or without `rep`; they write
  `rsi`, `rdi`, `rcx` and store into mapped memory) and the AVX operations of `avxKeep` (they
  write vector registers or store): `.old .keep`;
* `jmp` through a register or memory (64-bit operand size): `.jmpInd`, whose guarantee is that
  `rsp` and the data-memory domain are unchanged, with the pc unconstrained.

`safe_kindX` proves `KindPostX`, the guarantee of each class, for every instruction, from Kraken's
own `Operation.interp` and `AvxOperation.interp`. On `.old κ` it is `KindPost κ`, so the old
classes keep exactly their old meaning.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
namespace KrakenRefinement.Ext.Lift

open KrakenRefinement.Sim KrakenRefinement.Lift

/-! ## Specification -/

/-- The kinds of `rspKind`, plus an indirect `jmp` (pc unconstrained, `rsp` and domain kept). -/
inductive RspKindX
  | old (κ : RspKind)
  | jmpInd
  deriving DecidableEq

/-- The AVX operations of the planned sets `S_sse` and `S_C` (EXTEND-ABC §3, §4): they write only
vector registers or memory. -/
def avxKeep {w : AvxWidth} : AvxOperation w → Bool
  | .movups .. | .movaps .. | .movdqu .. | .movdqa .. | .paddd .. | .pshufd ..
  | .vmovups .. | .vmovdqu .. | .vpaddd .. | .vzeroupper => true
  | _ => false

/-- The new operations that `rspKind` sends to `other`. -/
def extraKind : Instr → RspKindX
  | .regular _ _ (.mul _) | .regular _ _ (.imul1 _) => .old .keep
  | .regular _ _ (.mulx hi lo _) =>
    if hi.base != .rsp && lo.base != .rsp then .old .keep else .old .other
  | .regular _ _ (.rcl d _) | .regular _ _ (.rcr d _) => if NoRsp d then .old .keep else .old .other
  | .regular _ _ (.movs _) | .regular _ _ (.stos _) => .old .keep
  | .regular _ .W64 (.jmp (.reg _)) | .regular _ .W64 (.jmp (.mem _)) => .jmpInd
  | .avx _ _ op => if avxKeep op then .old .keep else .old .other
  | _ => .old .other

/-- `rspKind` where it classifies; `extraKind` where it says `other`. -/
def rspKindX (i : Instr) : RspKindX :=
  match rspKind i with
  | .other => extraKind i
  | κ => .old κ

section Post
variable [Host]

/-- What every successful outcome `s'` of an instruction of class `κ` at directive `k`, run from
data `d`, satisfies: `KindPost` on the old classes; `rsp` and the domain kept on `jmpInd`. -/
def KindPostX (k : Nat) (d : MachineData) : RspKindX → MachineState → Prop
  | .old κ, s' => KindPost k d κ s'
  | .jmpInd, s' => Keep d s'.data

end Post

/-! ## How `rspKindX` relates to `rspKind` -/

/-- `rspKindX` is `rspKind` where `rspKind` is not `other`. -/
theorem rspKindX_of_ne {i : Instr} (h : rspKind i ≠ .other) : rspKindX i = .old (rspKind i) := by
  unfold rspKindX; split <;> simp_all

/-- `rspKindX` is `extraKind` where `rspKind` is `other`. -/
theorem rspKindX_of_eq {i : Instr} (h : rspKind i = .other) : rspKindX i = extraKind i := by
  unfold rspKindX; rw [h]

/-- `extraKind` gives `keep`, `other` or `jmpInd`, nothing else. -/
theorem extraKind_cases (i : Instr) :
    extraKind i = .old .keep ∨ extraKind i = .old .other ∨ extraKind i = .jmpInd := by
  unfold extraKind
  split <;> (try split) <;> simp

section Keep
variable [Labels] [AddressSize] {P : MachineState → Prop} {d₀ : MachineData}

/-! ### Private helpers -/

omit [Labels] [AddressSize] in
private theorem ne_rsp_of_bne {r : Reg64} (h : (r != .rsp) = true) : r ≠ .rsp := by
  rintro rfl; exact absurd h (by decide)

omit [Labels] [AddressSize] in
private theorem low_ne_rsp {q : Reg64} (h : q ≠ .rsp) (w : Width) : (Reg.low q w).base ≠ .rsp := h

/-! ## The safe lemmas of the new operations -/

/-- `mul`: writes `rax`/`rdx` (or `ax`) and the flags. -/
theorem safe_mul {w : Width} (src : RegOrMem w) {p : Std.Rco Int64} {d : MachineData}
    (hk : Keep d₀ d) {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}
    (hn : ∀ d', Keep d₀ d' → Safe P (next d')) :
    Safe P (Operation.interp (.mul src) p d next jmp) := by
  dsimp only [Operation.interp]
  refine safe_rm src hk fun b d1 h1 => ?_
  intro _ _ _ _
  split
  · refine hn _ (Keep.regs ?_ rfl rfl)
    exact h1.setReg _ _ (low_ne_rsp (by decide) _)
  · refine hn _ (Keep.regs ?_ rfl rfl)
    exact (h1.setReg _ _ (low_ne_rsp (by decide) _)).setReg _ _ (low_ne_rsp (by decide) _)

/-- `imul1`: writes `rax`/`rdx` (or `ax`) and the flags. -/
theorem safe_imul1 {w : Width} (src : RegOrMem w) {p : Std.Rco Int64} {d : MachineData}
    (hk : Keep d₀ d) {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}
    (hn : ∀ d', Keep d₀ d' → Safe P (next d')) :
    Safe P (Operation.interp (.imul1 src) p d next jmp) := by
  dsimp only [Operation.interp]
  refine safe_rm src hk fun b d1 h1 => ?_
  intro _ _ _ _
  split
  · refine hn _ (Keep.regs ?_ rfl rfl)
    exact h1.setReg _ _ (low_ne_rsp (by decide) _)
  · refine hn _ (Keep.regs ?_ rfl rfl)
    exact (h1.setReg _ _ (low_ne_rsp (by decide) _)).setReg _ _ (low_ne_rsp (by decide) _)

/-- `mulx`: writes `lo`, then `hi`. -/
theorem safe_mulx {w : Width} (hi lo : Reg w) (src : RegOrMem w)
    (h : (hi.base != .rsp && lo.base != .rsp) = true) {p : Std.Rco Int64} {d : MachineData}
    (hk : Keep d₀ d) {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}
    (hn : ∀ d', Keep d₀ d' → Safe P (next d')) :
    Safe P (Operation.interp (.mulx hi lo src) p d next jmp) := by
  obtain ⟨hh, hl⟩ := Bool.and_eq_true_iff.mp h
  dsimp only [Operation.interp]
  exact safe_rm src hk fun a d1 h1 =>
    hn _ ((h1.setReg lo _ (ne_rsp_of_bne hl)).setReg hi _ (ne_rsp_of_bne hh))

/-- `rcl`: writes the destination and the flags. -/
theorem safe_rcl {w : Width} (dst : RegOrMem w) (c : ShiftCountExpr) (hd : NoRsp dst = true)
    {p : Std.Rco Int64} {d : MachineData} (hk : Keep d₀ d) {next : MachineData → Effects}
    {jmp : Int64 → MachineData → Effects} (hn : ∀ d', Keep d₀ d' → Safe P (next d')) :
    Safe P (Operation.interp (.rcl dst c) p d next jmp) := by
  dsimp only [Operation.interp]
  refine safe_rm dst hk fun a d1 h1 => ?_
  split
  · exact safe_set dst hd h1 hn
  · split
    · refine safe_set dst hd ?_ hn
      exact h1.regs rfl rfl
    · intro _
      refine safe_set dst hd ?_ hn
      exact h1.regs rfl rfl

/-- `rcr`: writes the destination and the flags. -/
theorem safe_rcr {w : Width} (dst : RegOrMem w) (c : ShiftCountExpr) (hd : NoRsp dst = true)
    {p : Std.Rco Int64} {d : MachineData} (hk : Keep d₀ d) {next : MachineData → Effects}
    {jmp : Int64 → MachineData → Effects} (hn : ∀ d', Keep d₀ d' → Safe P (next d')) :
    Safe P (Operation.interp (.rcr dst c) p d next jmp) := by
  dsimp only [Operation.interp]
  refine safe_rm dst hk fun a d1 h1 => ?_
  split
  · exact safe_set dst hd h1 hn
  · split
    · refine safe_set dst hd ?_ hn
      exact h1.regs rfl rfl
    · intro _
      refine safe_set dst hd ?_ hn
      exact h1.regs rfl rfl

omit [Labels] in
/-- Moving a string register (`rsi`, `rdi` or `rcx`) keeps `rsp` and the domain. -/
theorem keep_stepString {d : MachineData} (hk : Keep d₀ d) {r : Reg64} (hr : r ≠ .rsp) (n : Int) :
    Keep d₀ (d.stepString r n) :=
  hk.setReg _ _ (low_ne_rsp hr _)

omit [Labels] in
/-- A `rep` loop of steps that each keep `rsp` and the domain. -/
theorem safe_repeatString {step : MachineData → (MachineData → Effects) → Effects}
    (hstep : ∀ d, Keep d₀ d → ∀ next : MachineData → Effects,
      (∀ d', Keep d₀ d' → Safe P (next d')) → Safe P (step d next)) :
    ∀ (count : Nat) (d : MachineData), Keep d₀ d → ∀ next : MachineData → Effects,
      (∀ d', Keep d₀ d' → Safe P (next d')) → Safe P (MachineData.repeatString step count d next)
  | 0, _, hk, _, hn => hn _ hk
  | count + 1, d, hk, next, hn =>
    hstep d hk _ fun d' hk' =>
      safe_repeatString hstep count _ (keep_stepString hk' (by decide) _) next hn

omit [Labels] in
/-- A `rep` prefix, including the address-size-32 count-0 case. -/
theorem safe_repString {step : MachineData → (MachineData → Effects) → Effects}
    (hstep : ∀ d, Keep d₀ d → ∀ next : MachineData → Effects,
      (∀ d', Keep d₀ d' → Safe P (next d')) → Safe P (step d next))
    {rs : List Reg64} (hrs : ∀ r ∈ rs, r ≠ .rsp) {d : MachineData} (hk : Keep d₀ d)
    {next : MachineData → Effects} (hn : ∀ d', Keep d₀ d' → Safe P (next d')) :
    Safe P (MachineData.repString step rs d next) := by
  unfold MachineData.repString
  dsimp only
  split
  · intro clear
    refine hn _ ?_
    split
    · have : ∀ (l : List Reg64), (∀ r ∈ l, r ≠ .rsp) → ∀ d, Keep d₀ d →
          Keep d₀ (l.foldl (fun s r => s.stepString r 0) d) := by
        intro l
        induction l with
        | nil => exact fun _ d hd => hd
        | cons r l ih =>
          intro hl d hd
          exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) _
            (keep_stepString hd (hl r List.mem_cons_self) _)
      exact this _ (fun r hr => by
        rcases List.mem_cons.mp hr with rfl | hr
        · decide
        · exact hrs r hr) _ hk
    · exact hk
  · exact safe_repeatString hstep _ _ hk _ hn

/-- `movs`, with or without `rep`. -/
theorem safe_movs {w : Width} (rep : Bool) {p : Std.Rco Int64} {d : MachineData}
    (hk : Keep d₀ d) {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}
    (hn : ∀ d', Keep d₀ d' → Safe P (next d')) :
    Safe P (Operation.interp (w := w) (.movs rep) p d next jmp) := by
  have hstep : ∀ (δ : Int) d, Keep d₀ d → ∀ next : MachineData → Effects,
      (∀ d', Keep d₀ d' → Safe P (next d')) →
      Safe P (d.load (d.stringPtr .rsi) w (fun v s =>
        s.store (s.stringPtr .rdi) v (fun s =>
          next ((s.stepString .rsi δ).stepString .rdi δ)))) :=
    fun δ d hk next hn => safe_load_keep hk fun v d1 h1 => safe_store_keep h1 fun d2 h2 =>
      hn _ (keep_stepString (keep_stepString h2 (by decide) _) (by decide) _)
  dsimp only [Operation.interp]
  split
  · exact safe_repString (hstep _) (by decide) hk hn
  · exact hstep _ d hk next hn

/-- `stos`, with or without `rep`. -/
theorem safe_stos {w : Width} (rep : Bool) {p : Std.Rco Int64} {d : MachineData}
    (hk : Keep d₀ d) {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}
    (hn : ∀ d', Keep d₀ d' → Safe P (next d')) :
    Safe P (Operation.interp (w := w) (.stos rep) p d next jmp) := by
  have hstep : ∀ (δ : Int) d, Keep d₀ d → ∀ next : MachineData → Effects,
      (∀ d', Keep d₀ d' → Safe P (next d')) →
      Safe P (d.store (d.stringPtr .rdi) (d.regs.get (.low .rax w)) (fun s =>
        next (s.stepString .rdi δ))) :=
    fun δ d hk next hn => safe_store_keep hk fun d2 h2 => hn _ (keep_stepString h2 (by decide) _)
  dsimp only [Operation.interp]
  split
  · exact safe_repString (hstep _) (by decide) hk hn
  · exact hstep _ d hk next hn

/-! ### AVX -/

omit [Labels] [AddressSize] in
/-- An AVX load: on success the continuation sees the same state. -/
theorem safe_loadAvx {d : MachineData} {a : BitVec 64} {w : AvxWidth} {chk : Bool}
    {ret : w.type → MachineData → Effects} (h : ∀ v, Safe P (ret v d)) :
    Safe P (d.loadAvx a w ret chk) := by
  unfold MachineData.loadAvx
  split
  · trivial
  · refine safe_access _ (fun _ _ => safe_rd) ?_
    split
    · exact h _
    · trivial

omit [Labels] [AddressSize] in
/-- An AVX store: on success the registers are the same and the domain is kept. -/
theorem safe_storeAvx {d : MachineData} (hk : Keep d₀ d) {a : BitVec 64} {w : AvxWidth}
    {v : w.type} {chk : Bool} {ret : MachineData → Effects}
    (h : ∀ d', Keep d₀ d' → Safe P (ret d')) : Safe P (d.storeAvx a v ret chk) := by
  unfold MachineData.storeAvx
  split
  · trivial
  · refine safe_access _ (fun _ _ => safe_wr) ?_
    split
    · next hl =>
      exact h _ ⟨hk.1, fun x => (mem_storeInt_iff (mem_of_loadInt hl) x).trans (hk.2 x)⟩
    · trivial

/-- An AVX source operand: on success the continuation sees the same state. -/
theorem safe_avxRm {w : AvxWidth} (o : AvxRegOrMem w) {d : MachineData} (hk : Keep d₀ d)
    {p : Std.Rco Int64} {chk : Bool} {ret : w.type → MachineData → Effects}
    (h : ∀ v d', Keep d₀ d' → Safe P (ret v d')) : Safe P (o.interp d p ret chk) := by
  cases o with
  | avx r => exact h _ d hk
  | mem a => exact safe_loadAvx fun v => h v d hk

/-- A VEX write: a vector register or a store. -/
theorem safe_setAvx {w : AvxWidth} (dst : AvxDst w) {d : MachineData} (hk : Keep d₀ d)
    {v : w.type} {p : Std.Rco Int64} {chk : Bool} {ret : MachineData → Effects}
    (h : ∀ d', Keep d₀ d' → Safe P (ret d')) : Safe P (d.setAvx dst v p ret chk) := by
  cases dst with
  | avx r => exact h _ (hk.regs rfl rfl)
  | mem a => exact safe_storeAvx hk h

/-- A legacy SSE write: a vector register or a store. -/
theorem safe_setAvxLegacy {w : AvxWidth} (dst : AvxDst w) {d : MachineData} (hk : Keep d₀ d)
    {v : w.type} {p : Std.Rco Int64} {chk : Bool} {ret : MachineData → Effects}
    (h : ∀ d', Keep d₀ d' → Safe P (ret d')) : Safe P (d.setAvxLegacy dst v p ret chk) := by
  cases dst with
  | avx r => exact h _ (hk.regs rfl rfl)
  | mem a => exact safe_storeAvx hk h

/-- An `avxKeep` operation calls only `next`, with `rsp` and the domain unchanged. -/
theorem safe_avx {w : AvxWidth} (op : AvxOperation w) (h : avxKeep op = true)
    {p : Std.Rco Int64} {d : MachineData} (hk : Keep d₀ d) {next : MachineData → Effects}
    (hn : ∀ d', Keep d₀ d' → Safe P (next d')) : Safe P (AvxOperation.interp op p d next) := by
  cases op <;> simp only [avxKeep] at h <;> (try exact absurd h (by decide))
  all_goals dsimp only [AvxOperation.interp]
  · exact safe_avxRm _ hk fun _ _ h1 => safe_setAvxLegacy _ h1 hn
  · exact safe_avxRm _ hk fun _ _ h1 => safe_setAvx _ h1 hn
  · exact safe_avxRm _ hk fun _ _ h1 => safe_setAvxLegacy _ h1 hn
  · exact safe_avxRm _ hk fun _ _ h1 => safe_setAvxLegacy _ h1 hn
  · exact safe_avxRm _ hk fun _ _ h1 => safe_setAvxLegacy _ h1 hn
  · exact safe_avxRm _ hk fun _ _ h1 =>
      safe_avxRm _ h1 fun _ _ h2 => safe_setAvxLegacy _ h2 hn
  · exact safe_avxRm _ hk fun _ _ h1 => safe_setAvxLegacy _ h1 hn
  · exact safe_avxRm _ hk fun _ _ h1 => safe_setAvx _ h1 hn
  · exact hn _ (hk.regs rfl rfl)
  · exact safe_avxRm _ hk fun _ _ h1 =>
      safe_avxRm _ h1 fun _ _ h2 => safe_setAvx _ h2 hn

end Keep

/-! ## The new classes -/

section Kinds
variable [Host] {k : Nat} {d : MachineData}

/-- `instrEffect` of an AVX instruction is its `AvxOperation.interp` (definitional). -/
theorem safe_avxInstr (a : Width) (w : AvxWidth) (op : AvxOperation w) (P : MachineState → Prop) :
    Safe P (instrEffect k (.avx a w op) d) =
      Safe P (AvxOperation.interp (address_size := .mk a) op
        ⟨Host.addrOf k, fallOf k⟩ d (fun d' => .done ⟨d', fallOf k⟩)) := rfl

/-- A regular operation that keeps `rsp` and the domain has class `keep`. -/
theorem safe_kindX_keepRegular (a w : Width) (op : Operation w)
    (h : ∀ {P : MachineState → Prop} [AddressSize] {p : Std.Rco Int64} {next}
      {jmp : Int64 → MachineData → Effects},
      (∀ d', Keep d d' → Safe P (next d')) → Safe P (Operation.interp op p d next jmp)) :
    Safe (KindPost k d .keep) (instrEffect k (.regular a w op) d) := by
  rw [safe_regular]
  letI : AddressSize := ⟨a⟩
  exact h fun d' hk => ⟨rfl, hk⟩

/-- An `avxKeep` instruction has class `keep`. -/
theorem safe_kindX_avx (a : Width) (w : AvxWidth) (op : AvxOperation w) (h : avxKeep op = true) :
    Safe (KindPost k d .keep) (instrEffect k (.avx a w op) d) := by
  rw [safe_avxInstr]
  letI : AddressSize := ⟨a⟩
  exact safe_avx op h (Keep.refl d) fun d' hk => ⟨rfl, hk⟩

/-- An indirect `jmp` keeps `rsp` and the domain. -/
theorem safe_kindX_jmpInd (a w : Width) (tgt : RelRegOrMem) :
    Safe (KindPostX k d .jmpInd) (instrEffect k (.regular a w (.jmp tgt)) d) := by
  rw [safe_regular]
  letI : AddressSize := ⟨a⟩
  dsimp only [Operation.interp]
  exact safe_relrm tgt (Keep.refl d) fun _ _ hk => hk

/-- `extraKind`'s guarantee, for every instruction. -/
theorem safe_extraKind (i : Instr) : Safe (KindPostX k d (extraKind i)) (instrEffect k i d) := by
  unfold extraKind
  split
  · exact safe_kindX_keepRegular _ _ _ fun hn => safe_mul _ (Keep.refl d) hn
  · exact safe_kindX_keepRegular _ _ _ fun hn => safe_imul1 _ (Keep.refl d) hn
  · split
    · exact safe_kindX_keepRegular _ _ _ fun hn => safe_mulx _ _ _ ‹_› (Keep.refl d) hn
    · exact safe_other (k := k) (d := d) _
  · split
    · exact safe_kindX_keepRegular _ _ _ fun hn => safe_rcl _ _ ‹_› (Keep.refl d) hn
    · exact safe_other (k := k) (d := d) _
  · split
    · exact safe_kindX_keepRegular _ _ _ fun hn => safe_rcr _ _ ‹_› (Keep.refl d) hn
    · exact safe_other (k := k) (d := d) _
  · exact safe_kindX_keepRegular _ _ _ fun hn => safe_movs _ (Keep.refl d) hn
  · exact safe_kindX_keepRegular _ _ _ fun hn => safe_stos _ (Keep.refl d) hn
  · exact safe_kindX_jmpInd _ _ _
  · exact safe_kindX_jmpInd _ _ _
  · split
    · exact safe_kindX_avx _ _ _ ‹_›
    · exact safe_other (k := k) (d := d) _
  · exact safe_other (k := k) (d := d) _

/-- Every class's guarantee, for every instruction. -/
theorem safe_kindX (i : Instr) : Safe (KindPostX k d (rspKindX i)) (instrEffect k i d) := by
  by_cases h : rspKind i = .other
  · rw [rspKindX_of_eq h]; exact safe_extraKind i
  · rw [rspKindX_of_ne h]; exact safe_kind i

end Kinds

end KrakenRefinement.Ext.Lift
