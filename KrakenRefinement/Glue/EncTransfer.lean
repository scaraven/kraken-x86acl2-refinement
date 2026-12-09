import KrakenRefinement.Glue.Reduction
import KrakenRefinement.Statement.RTotal
import KrakenRefinement.Encoder
import KrakenRefinement.Encoder.Vex

/-!
# Moving results between two encoders (EXTEND-ABC §2.4, decision D-N (a))

`EncExt E E' V` says that the encoder `E'` emits the bytes of `E` on every instruction outside
`V`, up to a map of hints with a section. The concrete instance is `Enc.encExtX`
(end of this file), with `E = Enc.enc`, `E' = Enc.encX` and `V` the VEX instructions.

* `instrSim_transfer`: a per-instruction result `InstrSimFor E S` for `S` outside `V` gives
  `InstrSimFor E' S`. The point is that `InstrSimFor E' S` quantifies over every program,
  including programs with `V` instructions, which `E` cannot encode, so `Encodable E` fails for
  them and the result over `E` does not apply directly.
* `refinementFor_enc_restrict`: a refinement over `E'` restricts to `V`-free programs over `E`.
* `Enc.encX`, the extended encoder of `Encoder/Vex.lean` as an `Encoder`, and
  `Enc.encExtX : EncExt Enc.enc Enc.encX Enc.IsVex`.

**How `instrSim_transfer` is proved (Host substitution).** Fix a program, hints `hints` for
`E'` with `Encodable E' hints`, and the instruction `i ∉ V` at directive `k`. Build a second
`Host` with the same layout and GOT slots whose program is the original one with every
instruction directive other than `k` replaced by the byte array of its `E'` bytes
(`substProg`). Each replaced directive keeps its size (`Encodable E'`), so every address is the
same, and the labels are the same (a byte array is not a label). Under the substituted host the
only instruction is `i`, which `E` encodes as `E'` does (`EncExt.agree`), so `Encodable E` and
`R E` hold there for the hints `X.down ∘ hints`, and the result over `E` applies. Its
conclusion carries back: the registers, flags, pc, data memory and mode clauses of `R` do not
mention the program, and the code bytes of the original program are outside the data memory,
so `Frame` keeps them and `SameDom` keeps them disjoint from it.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out

namespace KrakenRefinement

/-! ## Specification -/

/-- `E'` extends `E`: outside the instructions `V`, `E'` emits what `E` emits, up to a hint map
with a section. -/
structure EncExt (E E' : Encoder) (V : Instr → Prop) where
  down : E'.Hint → E.Hint
  up : E.Hint → E'.Hint
  down_up : ∀ h, down (up h) = h
  agree : ∀ (L : Labels) (c : EncCtx E'.Hint) (i : Instr), ¬ V i →
    E'.encode L c i = E.encode L ⟨c.addr, c.size, down c.hint⟩ i

/-! ## Proof helpers: the substituted host -/

namespace EncTransfer

section Subst
variable [Host] (E' : Encoder) (hints : Nat → E'.Hint) (k : Nat)

/-- Directive `j` of the substituted program: unchanged at `k` and for non-instructions, the
`E'` bytes as a byte array for every other instruction. -/
private def substDir (j : Nat) (d : Directive) : Directive :=
  if j = k then d else
    match d with
    | .instr _ => .byteArray ⟨(codeBytes E' hints j).toArray⟩
    | d => d

/-- The substituted program. -/
private def substProg : Program := Host.prog.mapIdx (substDir E' hints k)

private theorem substProg_getElem? (j : Nat) :
    (substProg E' hints k)[j]? = Host.prog[j]?.map (substDir E' hints k j) := by
  simp [substProg, List.getElem?_mapIdx]

/-- The layout of the substituted program: the start and instruction sizes of `Host.layout`. -/
@[instance_reducible]
private def substLayout : Kraken.Layout (substProg E' hints k) where
  start := Host.layout.start
  instrSize := Host.layout.instrSize
  instrSize_pos := Host.layout.instrSize_pos

omit [Host] in
private theorem filterMap_mapIdx_eq {α β : Type} (g : α → Option β) :
    ∀ (l : List α) (f : Nat → α → α), (∀ j d, g (f j d) = g d) →
      (l.mapIdx f).filterMap g = l.filterMap g
  | [], _, _ => rfl
  | a :: l, f, h => by
    rw [List.mapIdx_cons, List.filterMap_cons, List.filterMap_cons, h,
      filterMap_mapIdx_eq g l _ (fun j d => h (j + 1) d)]

/-- The substituted program has the labels of the original one. -/
private theorem labels_substProg :
    Kraken.Program.labels (substProg E' hints k) = Kraken.Program.labels Host.prog := by
  unfold Kraken.Program.labels substProg
  apply filterMap_mapIdx_eq
  intro j d
  unfold substDir
  by_cases h : j = k
  · simp [h]
  · cases d <;> simp [h]

variable {E' hints}

/-- A substituted directive has its original size. -/
private theorem size_substDir (he : Encodable E' hints) (j : Nat) :
    @Kraken.Layout.size _ _ (substProg E' hints k) (substLayout E' hints k) j = Host.size j := by
  simp only [Host.size, Kraken.Layout.size, substProg_getElem?]
  cases hd : Host.prog[j]? with
  | none => rfl
  | some d =>
    simp only [Option.map_some, substDir]
    by_cases h : j = k
    · subst h
      cases d <;> simp only [ite_true] <;> first | rfl | exact rfl
    · cases d with
      | instr i =>
        obtain ⟨bs, hbs, hl⟩ := he.1 j i hd
        simp [h, ByteArray.size, codeBytes, hd, hbs, hl]
      | _ => simp [h]

private theorem map_size_substProg (he : Encodable E' hints) :
    ((substLayout E' hints k).apply (substProg E' hints k)).program.map (·.size) =
      Host.exe.program.map (·.size) := by
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_map, @Kraken.Layout.apply_getElem? _ _ _ (substLayout E' hints k),
    Host.exe_getElem?, substProg_getElem?, Option.map_map]
  cases hd : Host.prog[j]? with
  | none => rfl
  | some d => simp [size_substDir k he j]

private theorem size_substProg (he : Encodable E' hints) :
    @Kraken.Program.size _ _ (substProg E' hints k) (substLayout E' hints k) =
      Kraken.Program.size Host.prog := by
  rw [← @Kraken.Program.map_size_toExecutable_eq _ _ _ (substLayout E' hints k),
    ← Kraken.Program.map_size_toExecutable_eq Host.prog]
  exact congrArg List.sum (map_size_substProg k he)

private theorem sizeBefore_substProg (he : Encodable E' hints) (n : Nat) :
    ((substLayout E' hints k).apply (substProg E' hints k)).sizeBefore n =
      Host.exe.sizeBefore n := by
  simp only [Kraken.Executable.sizeBefore, List.map_take, map_size_substProg k he]

private theorem addrOf_substProg (he : Encodable E' hints) (j : Nat) :
    ((substLayout E' hints k).apply (substProg E' hints k)).addrOf j = Host.addrOf j := by
  simp only [Host.addrOf, Kraken.Executable.addrOf, sizeBefore_substProg k he]
  rfl

/-- The substituted host: same start, instruction sizes and GOT slots, program `substProg`. -/
@[instance_reducible]
private def substHost (he : Encodable E' hints) : Host where
  prog := substProg E' hints k
  layout :=
    { substLayout E' hints k with
      no_overflow := by
        rw [size_substProg k he]; exact Host.layout.no_overflow
      unique_labels := by
        rw [labels_substProg]; exact Host.layout.unique_labels }
  gotSlot := Host.gotSlot

variable (he : Encodable E' hints)

private theorem substDir_eq_label {j : Nat} {d : Directive} {l : Label} :
    substDir E' hints k j d = .label l ↔ d = .label l := by
  unfold substDir
  split
  · rfl
  · split <;> simp

private theorem substDir_eq_instr {j : Nat} {d : Directive} {i : Instr}
    (h : substDir E' hints k j d = .instr i) : j = k ∧ d = .instr i := by
  unfold substDir at h
  split at h
  · exact ⟨by assumption, h⟩
  · split at h <;> simp_all

private theorem addrOf_substHost (j : Nat) : @Host.addrOf (substHost k he) j = Host.addrOf j :=
  addrOf_substProg k he j

private theorem byteAddr_substHost (j b : Nat) : @byteAddr (substHost k he) j b = byteAddr j b := by
  simp only [byteAddr, addrOf_substHost]

omit [Host] in
private theorem findSome?_eq_of_map_eq {α β : Type} {l₁ l₂ : List α} (f : α → Option β)
    (h : l₁.map f = l₂.map f) : l₁.findSome? f = l₂.findSome? f := by
  have := congrArg (List.findSome? id) h
  simpa [List.findSome?_map] using this

private theorem labels_substHost :
    @instLabelsOfHost (substHost k he) = (instLabelsOfHost : Labels) := by
  show Kraken.Executable.labels ((substLayout E' hints k).apply (substProg E' hints k))
      Host.gotSlot = Kraken.Executable.labels Host.exe Host.gotSlot
  simp only [Kraken.Executable.labels]
  congr 1
  funext l
  apply findSome?_eq_of_map_eq
  apply List.ext_getElem?
  intro n
  have ha := addrOf_substProg k he n
  simp only [Host.addrOf] at ha
  simp only [List.getElem?_map, Kraken.Executable.getElem?_withAddresses_eq,
    @Kraken.Layout.apply_getElem? _ _ _ (substLayout E' hints k),
    substProg_getElem?, Option.map_map, ha, Host.exe_getElem?]
  cases hd : Host.prog[n]? with
  | none => rfl
  | some d =>
    simp [Function.comp, substDir_eq_label]

private theorem instrEffect_substHost (j : Nat) (i : Instr) (d : MachineData) :
    @instrEffect (substHost k he) j i d = instrEffect j i d := by
  unfold instrEffect
  rw [labels_substHost k he, addrOf_substHost k he]
  rfl

private theorem substHost_prog_getElem? (j : Nat) :
    (@Host.prog (substHost k he))[j]? = Host.prog[j]?.map (substDir E' hints k j) :=
  substProg_getElem? E' hints k j

/-- Under the substituted host, `E` encodes an instruction outside `V` as `E'` does under the
original host. -/
private theorem encode_substHost {E : Encoder} {V : Instr → Prop} (X : EncExt E E' V) {j : Nat}
    {i : Instr} (hV : ¬ V i) :
    E.encode (@instLabelsOfHost (substHost k he)) (@ctxAt (substHost k he) E (X.down ∘ hints) j) i
      = E'.encode instLabelsOfHost (ctxAt E' hints j) i := by
  rw [X.agree _ _ _ hV, labels_substHost k he]
  simp only [ctxAt, addrOf_substHost k he, Function.comp]
  rfl

private theorem codeBytes_substHost_ne {E : Encoder} (h' : Nat → E.Hint) {j : Nat}
    (hj : j ≠ k) :
    @codeBytes (substHost k he) E h' j = [] := by
  unfold codeBytes
  rw [substHost_prog_getElem? k he]
  cases hd : Host.prog[j]? with
  | none => rfl
  | some d =>
    simp only [Option.map_some]
    split
    · rename_i i hi
      exact absurd (substDir_eq_instr k (Option.some.inj hi)).1 hj
    · rfl

variable {E : Encoder} {V : Instr → Prop} (X : EncExt E E' V) {i : Instr}
  (hk : Host.prog[k]? = some (.instr i : Directive)) (hV : ¬ V i)
include X hk hV

private theorem codeBytes_substHost_self :
    @codeBytes (substHost k he) E (X.down ∘ hints) k = codeBytes E' hints k := by
  have hk' : (@Host.prog (substHost k he))[k]? = some (.instr i : Directive) := by
    rw [substHost_prog_getElem? k he, hk]
    simp [substDir]
  unfold codeBytes
  simp only [hk', hk, encode_substHost k he X hV]

private theorem codeBytes_substHost (j : Nat) :
    @codeBytes (substHost k he) E (X.down ∘ hints) j = codeBytes E' hints j ∨
      @codeBytes (substHost k he) E (X.down ∘ hints) j = [] := by
  by_cases hjk : j = k
  · subst hjk
    exact .inl (codeBytes_substHost_self _ he X hk hV)
  · exact .inr (codeBytes_substHost_ne k he _ hjk)

private theorem encodable_substHost : @Encodable (substHost k he) E (X.down ∘ hints) := by
  refine ⟨fun j i' hj => ?_, fun j i' hj b hb => ?_⟩ <;>
  · rw [substHost_prog_getElem? k he] at hj
    obtain ⟨d, hd, hdi⟩ := Option.map_eq_some_iff.mp hj
    obtain ⟨hjk, rfl⟩ := substDir_eq_instr k hdi
    subst hjk
    obtain rfl : i' = i := by simpa [hk] using hd.symm
    first
    | (rw [encode_substHost j he X hV]; exact he.1 j i' hd)
    | (rw [byteAddr_substHost j he]; exact he.2 j i' hd b hb)

private theorem R_substHost [SailChoice] {s : MachineState} {σ : XState} (hR : R E' hints s σ) :
    @R _ (substHost k he) E (X.down ∘ hints) s σ := by
  refine @R.mk _ (substHost k he) E (X.down ∘ hints) s σ hR.regs hR.flags hR.pc hR.dmem
    (fun j b hb => ?_) (fun j b hb => ?_) hR.mode <;>
  · rw [byteAddr_substHost k he]
    rcases codeBytes_substHost k he X hk hV j with hc | hc
    · first
      | exact hR.disj j b (hc ▸ hb)
      | simpa [hc] using hR.code j b (hc ▸ hb)
    · simp [hc] at hb

end Subst

/-- The code bytes survive a model run that keeps `Frame`: they are outside the data memory,
and `memKey` separates canonical addresses. -/
theorem codeAt_of_frame [Host] [SailChoice] {E : Encoder} {hints : Nat → E.Hint}
    {s : MachineState} {σ σ' : XState} (he : Encodable E hints) (hR : R E hints s σ)
    (hF : Frame s σ σ') : CodeAt E hints σ' := by
  intro j b hb
  rw [hF.1 _ fun a ha heq => ?_]
  · exact hR.code j b hb
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Std.ExtHashMap.mem_iff_isSome_getElem?.mp ha)
  have hab := memKey_inj (canonical_byteAddr he hb) (hR.dmem a v hv).1 heq
  exact hR.disj j b hb (hab ▸ ha)

end EncTransfer

open EncTransfer in
/-- Lift a per-instruction result from `E` to `E'` for instructions outside `V`, in every
program, including programs that contain `V` instructions. -/
theorem instrSim_transfer {E E' : Encoder} {V S : Instr → Prop} (X : EncExt E E' V)
    (hSV : ∀ i, S i → ¬ V i) (h : InstrSimFor E S) : InstrSimFor E' S := by
  intro _ _ hints k i s σ Q hk hS hpop hpc he hR hstep
  have hV := hSV i hS
  have hk' : (@Host.prog (substHost k he))[k]? = some (.instr i : Directive) := by
    rw [substHost_prog_getElem? k he, hk]
    simp [substDir]
  obtain ⟨n, σ', s', hrun, hQ, hR', hF, hD⟩ :=
    @h (substHost k he) _ (X.down ∘ hints) k i s σ Q hk' hS hpop
      (hpc.trans (addrOf_substHost k he k).symm) (encodable_substHost k he X hk hV)
      (R_substHost k he X hk hV hR) (by rw [instrEffect_substHost k he]; exact hstep)
  exact ⟨n, σ', s', hrun, hQ, ⟨@R.regs _ (substHost k he) _ _ _ _ hR',
    @R.flags _ (substHost k he) _ _ _ _ hR', @R.pc _ (substHost k he) _ _ _ _ hR',
    @R.dmem _ (substHost k he) _ _ _ _ hR', codeAt_of_frame he hR hF,
    fun j b hb hm => hR.disj j b hb ((hD _).1 hm), @R.mode _ (substHost k he) _ _ _ _ hR'⟩,
    hF, hD⟩

/-- Restrict a refinement over `E'` to `V`-free programs over `E`. -/
theorem refinementFor_enc_restrict {E E' : Encoder} {V S T : Instr → Prop} (X : EncExt E E' V)
    (hSV : ∀ i, S i → ¬ V i) (hST : ∀ i, S i → T i) (h : RefinementFor E' T) :
    RefinementFor E S := by
  intro _ _ hints s σ post hp he hR hev
  have hnV : ∀ k i, Host.prog[k]? = some (.instr i : Directive) → ¬ V i :=
    fun k i hk => hSV i (hp k i hk).1
  have henc : ∀ k i, Host.prog[k]? = some (.instr i : Directive) →
      E'.encode inferInstance (ctxAt E' (X.up ∘ hints) k) i =
        E.encode inferInstance (ctxAt E hints k) i := by
    intro k i hk
    rw [X.agree _ _ _ (hnV k i hk)]
    simp [ctxAt, X.down_up]
  have hcb : ∀ k, codeBytes E' (X.up ∘ hints) k = codeBytes E hints k := by
    intro k
    unfold codeBytes
    split
    · next i hk => rw [henc k i hk]
    · rfl
  have hRiff : ∀ s σ, R E' (X.up ∘ hints) s σ ↔ R E hints s σ := by
    intro s σ
    constructor
    · intro h
      exact ⟨h.regs, h.flags, h.pc, h.dmem,
        fun k j hj => by simpa [hcb] using h.code k j (by rw [hcb]; exact hj),
        fun k j hj => h.disj k j (by rw [hcb]; exact hj), h.mode⟩
    · intro h
      exact ⟨h.regs, h.flags, h.pc, h.dmem,
        fun k j hj => by simpa [hcb] using h.code k j (by rw [← hcb]; exact hj),
        fun k j hj => h.disj k j (by rw [← hcb]; exact hj), h.mode⟩
  have he' : Encodable E' (X.up ∘ hints) :=
    ⟨fun k i hk => by rw [henc k i hk]; exact he.1 k i hk, he.2⟩
  obtain ⟨n, σ', s', hrun, hpost, hR', hF, hD⟩ :=
    h (X.up ∘ hints) s σ post (fun k i hk => ⟨hST i (hp k i hk).1, (hp k i hk).2⟩) he'
      ((hRiff s σ).2 hR) hev
  exact ⟨n, σ', s', hrun, hpost, (hRiff s' σ').1 hR', hF, hD⟩

/-! ## The extended encoder -/

namespace Enc

/-- The extended encoder: `Enc.enc` plus legacy SSE and VEX (`Encoder/Vex.lean`). -/
def encX : Encoder where
  Hint := HintX
  encode L c i := encodeX L c.addr c.size c.hint i

/-- The instructions `encX` encodes differently from `enc`: every `.avx` instruction and
`mulx`. -/
def IsVex (i : Instr) : Prop := isVexB i = true

/-- `encX` extends `enc` outside `IsVex`; the scalar hint is the first component. -/
def encExtX : EncExt enc encX IsVex where
  down := Prod.fst
  up h := (h, {})
  down_up _ := rfl
  agree _ _ _ hV := encodeX_of_not_isVexB (by simpa [IsVex] using hV)

/-- `encX` only returns bytes of the layout size. -/
theorem encX_length {L : Labels} {c : EncCtx encX.Hint} {i : Instr} {bs : List UInt8}
    (h : encX.encode L c i = some bs) : bs.length = c.size := by
  simp only [encX, encodeX] at h
  split at h
  · split at h <;> simp_all
  · simp at h

end Enc

end KrakenRefinement
