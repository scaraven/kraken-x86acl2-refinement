import KrakenRefinement.Encoder
import KrakenRefinement.Glue.Fetch

/-!
# Real layouts of the leanXMSS programs, and a checker for `Encodable` at them

An `ElfFn` is one of leanVM's Kraken programs together with the ELF facts of its function
(`vendor/leanxmss/LeanXmssElf/Llvm.lean`): the function's start address, every ELF instruction
(address and bytes), the values of the symbols outside the program, and the GOT slots.

* `place` walks the program over the ELF instructions exactly as
  `test/encoder-vs-elf/Check.lean` does: a label takes no bytes, `.nopalign a _` takes the ELF
  instructions that fill `(-addr) mod a` bytes, any other instruction takes the next ELF
  instruction, which must start at the current address. The result is the ELF bytes of every
  directive.
* `ElfFn.image?` puts the program in a `Host` program that also defines every outside symbol
  at its ELF address: a label for each symbol, with `gap` directives (zero bytes; the ELF
  contents there are not modelled and are never instructions) in between. So the `Labels` the
  `Host` derives give every label the program references its ELF value.
* An `Image` is a host program with its start address, the ELF bytes of every directive and the
  GOT slots; `ElfFn.toImage` is the one above, `SetImage` (`Programs/Six.lean`) one with several
  function bodies. Everything below is stated for an `Image`.
* `Image.layout`: start at the lowest address, each instruction's size its ELF byte count.
  `instrSize` must be positive, so a directive with zero ELF bytes gets size 1 there (issue I-2:
  that layout is then not the ELF's; `Image.allPos` says when this does not happen).
  `Image.WF` (no address wraps, no label is defined twice) makes it a Kraken `WellFormedLayout`.
* GOT slots: `Image.slots` resolves every label, to its ELF GOT slot or to `0` for a label
  without one, as the fork's total `gotSlot` did.
* `checkFrom`: one pass over the laid-out program that runs `Enc.encode` on every instruction
  at its address and size and compares with the ELF bytes. `encodable_of_check`: if it accepts,
  `Encodable Enc.enc (fun _ => {})` holds for the `Host`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
namespace KrakenRefinement.Programs

open KrakenRefinement.Enc

/-! ## Walking a program over the ELF instructions -/

/-- ELF instructions from address `cur` that fill exactly `n` bytes, and the instructions after
them. -/
def takePad (cur : Nat) : Nat → List (Nat × List Nat) → Option (List Nat × List (Nat × List Nat))
  | 0, ins => some ([], ins)
  | _ + 1, [] => none
  | n + 1, (a, bs) :: ins =>
    if a = cur ∧ 0 < bs.length ∧ bs.length ≤ n + 1 then
      (takePad (cur + bs.length) (n + 1 - bs.length) ins).map fun (r, rest) => (bs ++ r, rest)
    else none

/-- The ELF bytes of every directive of a program placed at `cur` over the ELF instructions
`ins`; `none` if the program and the ELF disagree or ELF instructions are left over. -/
def place : Nat → List (Nat × List Nat) → Program → Option (List (List Nat))
  | _, ins, [] => if ins.isEmpty then some [] else none
  | cur, ins, .label _ :: ds => (place cur ins ds).map ([] :: ·)
  | cur, ins, .instr (.regular _ _ (.nopalign a _)) :: ds =>
    match takePad cur ((a - cur % a) % a) ins with
    | some (bs, rest) => (place (cur + bs.length) rest ds).map (bs :: ·)
    | none => none
  | cur, (a, bs) :: ins, .instr _ :: ds =>
    if a = cur ∧ 0 < bs.length then (place (cur + bs.length) ins ds).map (bs :: ·) else none
  | _, _, _ => none

/-! ## The host program: the function and the outside symbols at their ELF addresses -/

/-- `n` bytes whose contents are not modelled (zeros). Never an instruction. For `n > 0` Kraken has
no step at its address (`Directive.interp` of a nonempty `.byteArray` is `.unimplemented`), so a
jump or call to a label followed by a gap ends what Kraken can prove about a run. -/
def gap (n : Nat) : Directive := .byteArray ⟨Array.replicate n 0⟩

/-- Labels at their addresses (ascending) from address `cur`, with gaps; the address after the
last one. `none` if the addresses are not ascending. -/
def anchors : Nat → List (String × Nat) → Option (Program × Nat)
  | cur, [] => some ([], cur)
  | cur, (l, a) :: rest =>
    if cur ≤ a then (anchors a rest).map fun (ds, e) => (gap (a - cur) :: .label l :: ds, e)
    else none

/-! ## Labels without `withAddresses` -/

/-- The address of the first `.label l` of a laid-out program from address `a`, if any. -/
def labelAddr (l : Label) : Int64 → List (Kraken.Sized Directive) → Option Int64
  | _, [] => none
  | a, c :: cs => match c.directive with
    | .label l' => if l' = l then some a else labelAddr l (a + .ofNat c.size) cs
    | _ => labelAddr l (a + .ofNat c.size) cs

theorem labelAddr_eq (l : Label) :
    ∀ (cs : List (Kraken.Sized Directive)) (a : Int64),
      (Kraken.Executable.withAddresses ⟨a, cs⟩).findSome?
        (fun {directive, addr, ..} => if directive.isLabel l then .some addr else .none)
        = labelAddr l a cs
  | [], a => by rw [Kraken.Executable.withAddresses]; rfl
  | c :: cs, a => by
    rw [Kraken.Executable.withAddresses, List.findSome?_cons]
    rcases c with ⟨d, s⟩
    cases d with
    | label l' =>
      by_cases h : l' = l
      · subst h; simp [labelAddr, Kraken.Directive.isLabel]
      · simp only [labelAddr, h, ite_false]
        rw [← labelAddr_eq l cs]
        simp [Kraken.Directive.isLabel, h]
    | instr i =>
      simp only [labelAddr]; rw [← labelAddr_eq l cs]; simp [Kraken.Directive.isLabel]
    | byteArray b =>
      simp only [labelAddr]; rw [← labelAddr_eq l cs]; simp [Kraken.Directive.isLabel]
    | word n e =>
      simp only [labelAddr]; rw [← labelAddr_eq l cs]; simp [Kraken.Directive.isLabel]

/-- Kraken's labels of an executable, computed by `labelAddr`. -/
theorem labels_eq (e : Executable) (slots : Label → Option Int64) :
    e.labels slots = ⟨fun l => labelAddr l e.startAddr e.program, slots⟩ := by
  unfold Kraken.Executable.labels
  congr 1
  funext l
  exact labelAddr_eq l e.program e.startAddr

/-- A host program: its start address, its directives, the ELF bytes of every directive (empty
for labels and gaps) and the GOT slots. `ElfFn` (one function) and `SetImage` (several functions,
`Programs/Six.lean`) build one. -/
structure Image where
  base : Nat
  prog : Program
  bytes : List (List Nat)
  got : List (String × Nat)

namespace Image
variable (f : Image)

/-- Every instruction of the host program has at least one ELF byte (false exactly when the
function has an empty `.nopalign`, issue I-2). -/
def allPos : Bool :=
  (f.prog.zip f.bytes).all fun (d, bs) => match d with
    | .instr _ => 0 < bs.length
    | _ => true

/-- The layout: the ELF start, each instruction's ELF size (1 where it has none, I-2). -/
@[instance_reducible] def layout : Kraken.Layout f.prog where
  start := .ofNat f.base
  instrSize k := max 1 (f.bytes.getD k []).length
  instrSize_pos _ := by omega

/-- The GOT slot of a label (0 for labels without one, so every slot resolves, as under the
fork's total `gotSlot`). -/
def slots (l : Label) : Option Int64 := some (.ofNat ((f.got.lookup l).getD 0))

/-- The size `Image.layout` gives a directive with ELF bytes `bs`. -/
def dirSize : Directive → List Nat → Nat
  | .instr _, bs => max 1 bs.length
  | .label _, _ => 0
  | .byteArray arr, _ => arr.size
  | .word n _, _ => n

/-- A program with each directive's size from its ELF bytes, by structural recursion (the
kernel evaluates this, not `Layout.apply`, whose `mapIdx` is slow to reduce). -/
def sized : List (List Nat) → Program → List (Kraken.Sized Directive)
  | _, [] => []
  | bss, d :: ds => ⟨d, dirSize d (bss.headD [])⟩ :: sized bss.tail ds

theorem sized_getElem? : ∀ (ds : Program) (bss : List (List Nat)) (k : Nat),
    (sized bss ds)[k]? = ds[k]?.map fun d => ⟨d, dirSize d (bss.getD k [])⟩
  | [], _, _ => rfl
  | d :: ds, bss, 0 => by cases bss <;> rfl
  | d :: ds, bss, k + 1 => by
    rw [sized, List.getElem?_cons_succ, sized_getElem? ds, List.getElem?_cons_succ]
    cases bss <;> simp

/-- The laid-out host program, as `sized`. -/
def exeProg : List (Kraken.Sized Directive) := sized f.bytes f.prog

theorem apply_program : (f.layout.apply f.prog).program = f.exeProg := by
  apply List.ext_getElem?
  intro k
  rw [Kraken.Layout.apply_getElem? (l := f.layout), exeProg, sized_getElem?]
  cases h : f.prog[k]? with
  | none => rfl
  | some d =>
    simp only [Option.map_some, Kraken.Layout.size, h]
    cases d <;> rfl

/-- No address wraps: the host program ends below `2^64`. -/
def NoWrap : Prop := f.base + (f.exeProg.map (·.size)).sum < 2 ^ 64

instance : Decidable f.NoWrap := inferInstanceAs (Decidable (_ < _))

/-- No label is defined twice in the host program. -/
def LabelsNodup : Prop := (Kraken.Program.labels f.prog).Nodup

instance : Decidable f.LabelsNodup := inferInstanceAs (Decidable (List.Nodup _))

/-- What Kraken's `WellFormedLayout` asks of the host program: no address wraps, and no label
is defined twice. -/
def WF : Prop := f.NoWrap ∧ f.LabelsNodup

instance : Decidable f.WF := inferInstanceAs (Decidable (_ ∧ _))

/-- The host program's size under `Image.layout` is the sum of the `exeProg` sizes. -/
theorem size_eq : Kraken.Program.size (layout := f.layout) f.prog = (f.exeProg.map (·.size)).sum := by
  rw [← f.apply_program]
  exact (Kraken.Program.map_size_toExecutable_eq (l := f.layout) f.prog).symm

/-- `Image.layout` is well formed when `f.WF` holds. -/
@[instance_reducible] def wfLayout (h : f.WF) : Kraken.WellFormedLayout f.prog :=
  { f.layout with
    no_overflow := by
      have h1 := f.size_eq
      have h2 := h.1
      unfold NoWrap at h2
      show Kraken.Program.size (layout := f.layout) f.prog < _
      omega
    unique_labels := h.2 }

/-- The `Host` of `f`. -/
@[instance_reducible] def host (h : f.WF) : Host where
  prog := f.prog
  layout := f.wfLayout h
  gotSlot := f.slots

/-- The labels `f.check` uses: `labelAddr` over the laid-out host program. -/
@[instance_reducible] def labels : Labels := ⟨fun l => labelAddr l (.ofNat f.base) f.exeProg, f.slots⟩

/-- The address of directive `k` of the host of `f`: the start plus the sizes before it. -/
theorem host_addrOf (h : f.WF) (k : Nat) :
    (letI := f.host h; Host.addrOf k) =
      .ofNat f.base + .ofNat ((f.exeProg.take k).map (·.size)).sum := by
  letI := f.host h
  show (f.layout.apply f.prog).addrOf k = _
  simp only [Kraken.Executable.addrOf, Kraken.Executable.sizeBefore, apply_program]
  rfl

end Image

/-! ## The checker -/

/-- One pass over a laid-out program from address `a`: every instruction encodes, at its address
and size, to its expected bytes (`bss`, one list per directive), and its last byte is below
`2^47`. -/
def checkFrom (L : Labels) (h : Hint) : Int64 → List (Kraken.Sized Directive) → List (List Nat) → Bool
  | _, [], _ => true
  | a, c :: cs, bss =>
    (match c.directive with
     | .instr i =>
       decide (encode L a c.size h i = some ((bss.headD []).map UInt8.ofNat)) &&
         decide (a.toBitVec.toNat + c.size < 2 ^ 47)
     | _ => true) && checkFrom L h (a + .ofNat c.size) cs bss.tail

theorem checkFrom_sound (L : Labels) (h : Hint) :
    ∀ (cs : List (Kraken.Sized Directive)) (a : Int64) (bss : List (List Nat)),
      checkFrom L h a cs bss = true →
      ∀ (k : Nat) (i : Instr) (s : Nat), cs[k]? = some ⟨.instr i, s⟩ →
        let a' := a + .ofNat ((cs.take k).map (·.size)).sum
        encode L a' s h i = some ((bss.getD k []).map UInt8.ofNat) ∧ a'.toBitVec.toNat + s < 2 ^ 47
  | [], _, _, _, k, _, _, hk => by simp at hk
  | c :: cs, a, bss, hc, 0, i, s, hk => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    simp only [checkFrom, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨he, hlt⟩, -⟩ := hc
    refine ⟨?_, by simpa using hlt⟩
    cases bss <;> simpa using he
  | c :: cs, a, bss, hc, k + 1, i, s, hk => by
    simp only [List.getElem?_cons_succ] at hk
    simp only [checkFrom, Bool.and_eq_true] at hc
    have := checkFrom_sound L h cs _ _ hc.2 k i s hk
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, Int64.ofNat_add,
      ← Int64.add_assoc]
    refine ⟨?_, this.2⟩
    rw [this.1]
    cases bss <;> simp

/-! ## Canonical addresses -/

theorem canonical_of_lt {x : BitVec 64} (h : x.toNat < 2 ^ 47) : Canonical x := by
  unfold Canonical
  have hmsb : (x.setWidth 48).msb = false := by
    rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_setWidth, decide_eq_false_iff_not, Nat.not_le]
    omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  omega

/-! ## From the checker to `Encodable` -/

/-- The instruction directives of the host program, laid out by `Host.layout`. -/
theorem exe_getElem?_instr [Host] {k : Nat} {i : Instr}
    (hk : Host.prog[k]? = some (.instr i : Directive)) :
    Host.exe.program[k]? = some ⟨.instr i, Host.layout.instrSize k⟩ := by
  rw [Host.exe_getElem?_of hk, Host.size_instr hk]

/-- If the checker accepts the laid-out host program (with the host's labels), every
instruction encodes, at its address and layout size, to its expected bytes, and its last byte is
below `2^47`. -/
theorem encode_of_check [Host] (bss : List (List Nat))
    (h : checkFrom ⟨fun l => labelAddr l Host.exe.startAddr Host.exe.program, Host.gotSlot⟩ {}
      Host.exe.startAddr Host.exe.program bss = true)
    {k : Nat} {i : Instr} (hk : Host.prog[k]? = some (.instr i : Directive)) :
    enc.encode inferInstance (ctxAt enc (fun _ => {}) k) i =
        some ((bss.getD k []).map UInt8.ofNat) ∧
      (Host.addrOf k).toBitVec.toNat + Host.layout.instrSize k < 2 ^ 47 := by
  have hL : (inferInstance : Labels) =
      ⟨fun l => labelAddr l Host.exe.startAddr Host.exe.program, Host.gotSlot⟩ :=
    labels_eq Host.exe Host.gotSlot
  show encode inferInstance (Host.addrOf k) (Host.layout.instrSize k) {} i = _ ∧ _
  rw [hL]
  exact checkFrom_sound _ _ _ _ _ h k i _ (exe_getElem?_instr hk)

/-- If the checker accepts, `Encodable` holds (default hint). -/
theorem encodable_of_check [Host] (bss : List (List Nat))
    (h : checkFrom ⟨fun l => labelAddr l Host.exe.startAddr Host.exe.program, Host.gotSlot⟩ {}
      Host.exe.startAddr Host.exe.program bss = true) :
    Encodable enc (fun _ => {}) := by
  refine ⟨fun k i hk => ?_, fun k i hk j hj => ?_⟩
  · obtain ⟨he, -⟩ := encode_of_check bss h hk
    exact ⟨_, he, enc_length he⟩
  · obtain ⟨-, hlt⟩ := encode_of_check bss h hk
    apply canonical_of_lt
    simp only [byteAddr, Int64.toBitVec_add, BitVec.toNat_add, Int64.toBitVec_ofNat',
      BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := j) (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-! ## Code bytes do not collide -/

/-- Every offset is at most the size of the whole executable. -/
theorem sizeBefore_le_total (e : Executable) (j : Nat) :
    e.sizeBefore j ≤ e.sizeBefore e.program.length := by
  by_cases h : j ≤ e.program.length
  · exact e.sizeBefore_mono h
  · simp only [Kraken.Executable.sizeBefore,
      List.take_of_length_le (Nat.le_of_lt (Nat.lt_of_not_le h)), List.take_length, Nat.le_refl]

/-- The bytes of a directive with code bytes start at its offset and end within its size. -/
private theorem codeBytes_span [Host] {E : Encoder} {hints : Nat → E.Hint}
    (hE : ∀ k, (codeBytes E hints k).length ≤ Host.layout.instrSize k) {k j : Nat}
    (hj : j < (codeBytes E hints k).length) :
    Host.exe.sizeBefore k + j < Host.exe.sizeBefore (k + 1) := by
  have hne : codeBytes E hints k ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨i, hi⟩ : ∃ i, Host.prog[k]? = some (.instr i : Directive) := by
    unfold codeBytes at hne
    split at hne
    · exact ⟨_, by assumption⟩
    · exact absurd rfl hne
  rw [Kraken.Executable.sizeBefore_succ Host.exe (exe_getElem?_instr hi)]
  have := hE k
  simp only at this ⊢
  omega

/-- If no address wraps and no directive has more code bytes than its size, two code bytes at
one address are the same byte of the same directive (`CodeConsistent`). -/
theorem codeConsistent_of_noWrap [Host] {E : Encoder} {hints : Nat → E.Hint}
    (hE : ∀ k, (codeBytes E hints k).length ≤ Host.layout.instrSize k)
    (hw : Host.exe.startAddr.toBitVec.toNat + Host.exe.sizeBefore Host.exe.program.length < 2 ^ 64) :
    CodeConsistent E hints := by
  intro k j k' j' hj hj' heq
  have hs := codeBytes_span hE hj
  have hs' := codeBytes_span hE hj'
  have ht := sizeBefore_le_total Host.exe (k + 1)
  have ht' := sizeBefore_le_total Host.exe (k' + 1)
  have := congrArg BitVec.toNat heq
  simp only [byteAddr, Host.addrOf, Kraken.Executable.addrOf, Int64.toBitVec_add, BitVec.toNat_add,
    Int64.toBitVec_ofNat', BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (a := Host.exe.sizeBefore k) (by omega),
    Nat.mod_eq_of_lt (a := Host.exe.sizeBefore k') (by omega), Nat.mod_eq_of_lt (a := j) (by omega),
    Nat.mod_eq_of_lt (a := j') (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  rcases Nat.lt_trichotomy k k' with hlt | rfl | hgt
  · have := Kraken.Executable.sizeBefore_mono Host.exe (show k + 1 ≤ k' from hlt)
    omega
  · obtain rfl : j = j' := by omega
    rfl
  · have := Kraken.Executable.sizeBefore_mono Host.exe (show k' + 1 ≤ k from hgt)
    omega

/-- `Enc.enc` never gives a directive more bytes than its size. -/
theorem enc_codeBytes_le [Host] (hints : Nat → enc.Hint) (k : Nat) :
    (codeBytes enc hints k).length ≤ Host.layout.instrSize k := by
  unfold codeBytes
  split
  · cases h : enc.encode inferInstance (ctxAt enc hints k) _ with
    | none => simp
    | some bs => simp only [Option.getD_some]; exact Nat.le_of_eq (enc_length h)
  · simp

namespace Image
variable (f : Image)


/-- The check: every instruction of the host program, laid out by `Image.layout` with the
host's labels, encodes (default hint) to exactly its ELF bytes, below `2^47`. -/
def check : Bool := checkFrom f.labels {} (.ofNat f.base) f.exeProg f.bytes

theorem check_host (hw : f.WF) (h : f.check = true) :
    letI := f.host hw
    checkFrom ⟨fun l => labelAddr l Host.exe.startAddr Host.exe.program, Host.gotSlot⟩ {}
      Host.exe.startAddr Host.exe.program f.bytes = true := by
  letI := f.host hw
  have hp : Host.exe.program = f.exeProg := f.apply_program
  have hs : Host.exe.startAddr = .ofNat f.base := rfl
  rw [hp, hs]
  exact h

/-- The host's `Labels` are `f.labels`. -/
theorem host_labels (hw : f.WF) :
    (letI := f.host hw; (inferInstance : Labels)) = f.labels := by
  letI := f.host hw
  show Host.exe.labels Host.gotSlot = _
  rw [labels_eq]
  have hp : Host.exe.program = f.exeProg := f.apply_program
  rw [hp]
  rfl

/-- `Encodable` at the layout of `f`, from the check. -/
theorem encodable (hw : f.WF) (h : f.check = true) :
    @Encodable (f.host hw) enc (fun _ => {}) :=
  @encodable_of_check (f.host hw) f.bytes (f.check_host hw h)

/-- No two code bytes of the host of `f` collide (any hints). -/
theorem codeConsistent (hw : f.WF) (hints : Nat → enc.Hint) :
    @CodeConsistent (f.host hw) enc hints := by
  letI := f.host hw
  refine codeConsistent_of_noWrap (enc_codeBytes_le hints) ?_
  have hs : Host.exe.startAddr.toBitVec.toNat ≤ f.base := by
    show (Int64.ofNat f.base).toBitVec.toNat ≤ f.base
    rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
    exact Nat.mod_le _ _
  have ht : Host.exe.sizeBefore Host.exe.program.length = (f.exeProg.map (·.size)).sum := by
    simp only [Kraken.Executable.sizeBefore, List.take_length]
    rw [show Host.exe.program = f.exeProg from f.apply_program]
  have hw := hw.1
  unfold NoWrap at hw
  omega

/-- From the check: every instruction of the host program encodes to exactly its ELF bytes. -/
theorem encode_eq_bytes (hw : f.WF) (h : f.check = true) {k : Nat} {i : Instr}
    (hk : f.prog[k]? = some (.instr i : Directive)) :
    letI := f.host hw
    enc.encode inferInstance (ctxAt enc (fun _ => {}) k) i =
      some ((f.bytes.getD k []).map UInt8.ofNat) :=
  (@encode_of_check (f.host hw) f.bytes (f.check_host hw h) k i hk).1

end Image

/-- `IsInfixAt` from a Boolean prefix test (for `decide +kernel`). -/
theorem isInfixAt_of_isPrefixOf {α : Type _} [DecidableEq α] {l₁ l₂ : List α} {k : Nat}
    (h : l₁.isPrefixOf (l₂.drop k) = true) : l₁.IsInfixAt l₂ k :=
  List.isPrefixOf_iff_prefix.mp h

/-- One of leanVM's programs with the ELF facts of its function. -/
structure ElfFn where
  /-- leanVM's program (`NativeRustcX64.*.code`); its first directive is the label `entry`. -/
  code : Program
  /-- The ELF symbol of the function. -/
  entry : String
  /-- Its ELF address. -/
  start : Nat
  /-- The ELF instructions of the function: address and bytes. -/
  insns : List (Nat × List Nat)
  /-- Values of the symbols outside the program (ascending addresses). -/
  symbols : List (String × Nat)
  /-- GOT slots. -/
  got : List (String × Nat)

namespace ElfFn
variable (f : ElfFn)


/-- The outside symbols: every symbol but the function's own. -/
def ext : List (String × Nat) := f.symbols.filter (·.1 != f.entry)

/-- The host program with its start address and the ELF bytes of every directive: the symbols
below the function, a gap, the function, the symbols above it. -/
def image? : Option (Nat × Program × List (List Nat)) := do
  let bytes ← place f.start f.insns f.code
  let codeEnd := f.start + (bytes.map List.length).sum
  let pre := f.ext.filter (·.2 < f.start)
  let post := f.ext.filter (f.start ≤ ·.2)
  let base := (pre.head?.map (·.2)).getD f.start
  let (p, e) ← anchors base pre
  if e ≤ f.start then
    let (q, _) ← anchors codeEnd post
    some (base, p ++ gap (f.start - e) :: f.code ++ q,
      List.replicate (p.length + 1) [] ++ bytes ++ List.replicate q.length [])
  else none

/-- Start address of the host program. -/
def base : Nat := (f.image?.map (·.1)).getD 0

/-- The host program. -/
def prog : Program := (f.image?.map (·.2.1)).getD []

/-- The ELF bytes of every directive of the host program (empty for labels and gaps). -/
def bytes : List (List Nat) := (f.image?.map (·.2.2)).getD []

/-- The host program of `f` as an `Image`. -/
def toImage : Image := ⟨f.base, f.prog, f.bytes, f.got⟩

/-- Every instruction of the host program has at least one ELF byte (false exactly when the
function has an empty `.nopalign`, issue I-2). -/
abbrev allPos : Bool := f.toImage.allPos
/-- The layout of `Image.layout`. -/
abbrev layout : Kraken.Layout f.toImage.prog := f.toImage.layout
/-- The laid-out host program. -/
abbrev exeProg : List (Kraken.Sized Directive) := f.toImage.exeProg
/-- No address wraps. -/
abbrev NoWrap : Prop := f.toImage.NoWrap
/-- No address wraps and no label is defined twice. -/
abbrev WF : Prop := f.toImage.WF
/-- The `Host` of `f`. -/
abbrev host (h : f.WF) : Host := f.toImage.host h
/-- The labels of the host of `f`. -/
abbrev labels : Labels := f.toImage.labels
/-- The `Encodable` check of `Image.check`. -/
abbrev check : Bool := f.toImage.check

/-- The host's program is `f.prog` (a generic `rfl`, so that it can be used on a concrete `f`
without unfolding `f.prog`). -/
theorem host_prog (hw : f.WF) : (letI := f.host hw; Host.prog) = f.prog := rfl

theorem encodable (hw : f.WF) (h : f.check = true) :
    @Encodable (f.host hw) enc (fun _ => {}) :=
  f.toImage.encodable hw h

theorem codeConsistent (hw : f.WF) (hints : Nat → enc.Hint) :
    @CodeConsistent (f.host hw) enc hints :=
  f.toImage.codeConsistent hw hints

theorem encode_eq_bytes (hw : f.WF) (h : f.check = true) {k : Nat} {i : Instr}
    (hk : f.prog[k]? = some (.instr i : Directive)) :
    letI := f.host hw
    enc.encode inferInstance (ctxAt enc (fun _ => {}) k) i =
      some ((f.bytes.getD k []).map UInt8.ofNat) :=
  f.toImage.encode_eq_bytes hw h hk

end ElfFn


end KrakenRefinement.Programs