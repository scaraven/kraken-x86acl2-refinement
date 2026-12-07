import KrakenRefinement.Programs.Defs
import KrakenRefinement.Programs.ProgInHost

/-!
# One host for the six `Encodable` programs

`ElfFn.host` holds the body of one function: every other function is a label followed by a
`gap`, and Kraken's `step1` is `False` at a gap (`Directive.interp` of a nonempty `.byteArray` is
`.unimplemented`). So under `updateHost` a Kraken step at update's `call keccak_f` lands on a gap,
and no run that executes a call gets past it.

`sixImage` puts the bodies of memcpy, memset, keccak_f, Hasher::update, Hasher::finalize and
LayerSignature::read at their ELF addresses in one host program, with every other symbol
(xmss_verify, wots_leaf, the panic stubs, the round-constant table, ...) as a label over a gap.
xmss_verify and wots_leaf are left out because of I-2 (`Programs/I2.lean`): with either one in
the host, `Encodable` is false.

* `SetImage.build` lays out segments (a symbol, or a function body walked over its ELF
  instructions by `place`) in address order, with gaps between them.
* `six_encodable`, `six_codeConsistent`: as for the single-function hosts.
* `six_<p>_infix`, `six_entry`: each body sits in the host program at a known offset, and its
  entry label is at its ELF address.
* `six_progIn`: `ProgIn S` of the six bodies gives `ProgIn S` of the host program.
-/

namespace KrakenRefinement.Programs

/-- A piece of a host program: a symbol at an address, or a function body (program, ELF start,
ELF instructions). -/
inductive Seg where
  | sym (l : String) (a : Nat)
  | fn (code : Program) (start : Nat) (insns : List (Nat × List Nat))

/-- The ELF address of a segment. -/
def Seg.addr : Seg → Nat
  | .sym _ a => a
  | .fn _ s _ => s

/-- Insert a segment by address. -/
def Seg.insert (x : Seg) : List Seg → List Seg
  | [] => [x]
  | y :: ys => if x.addr ≤ y.addr then x :: y :: ys else y :: Seg.insert x ys

/-- Sort segments by address (insertion sort, structural, so the kernel evaluates it). -/
def Seg.sort : List Seg → List Seg
  | [] => []
  | x :: xs => Seg.insert x (Seg.sort xs)

theorem Seg.mem_insert {x y : Seg} :
    ∀ {ys : List Seg}, y ∈ Seg.insert x ys ↔ y = x ∨ y ∈ ys
  | [] => by simp [Seg.insert]
  | z :: zs => by
    unfold Seg.insert
    split
    · simp
    · simp only [List.mem_cons, Seg.mem_insert (ys := zs)]
      constructor <;> rintro (h | h | h) <;> simp [h]

theorem Seg.mem_sort {y : Seg} : ∀ {xs : List Seg}, y ∈ Seg.sort xs ↔ y ∈ xs
  | [] => by simp [Seg.sort]
  | x :: xs => by simp [Seg.sort, Seg.mem_insert, Seg.mem_sort (xs := xs)]

/-- The host program and the ELF bytes of every directive for segments in address order, from
address `cur`: a gap up to each segment, then a label (symbol) or the body with its ELF bytes
(function). `none` if two segments overlap or a body does not match its ELF instructions. -/
def Seg.build : Nat → List Seg → Option (Program × List (List Nat))
  | _, [] => some ([], [])
  | cur, .sym l a :: rest =>
    if cur ≤ a then
      (Seg.build a rest).map fun (p, b) => (gap (a - cur) :: .label l :: p, [] :: [] :: b)
    else none
  | cur, .fn code s ins :: rest =>
    if cur ≤ s then
      match place s ins code with
      | some bs => (Seg.build (s + (bs.map List.length).sum) rest).map fun (p, b) =>
          (gap (s - cur) :: code ++ p, [] :: bs ++ b)
      | none => none
    else none

/-- Every instruction of a built program is an instruction of one of the bodies. -/
theorem Seg.build_instr : ∀ {cur : Nat} {segs : List Seg} {p : Program} {b : List (List Nat)},
    Seg.build cur segs = some (p, b) → ∀ i, (.instr i : Directive) ∈ p →
      ∃ code s ins, Seg.fn code s ins ∈ segs ∧ (.instr i : Directive) ∈ code
  | _, [], p, b, h, i, hi => by
    simp only [Seg.build, Option.some.injEq, Prod.mk.injEq] at h
    simp [← h.1] at hi
  | cur, .sym l a :: rest, p, b, h, i, hi => by
    simp only [Seg.build] at h
    split at h
    · obtain ⟨⟨p', b'⟩, hr, hpb⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at hpb
      rw [← hpb.1] at hi
      simp only [List.mem_cons, gap, reduceCtorEq, false_or] at hi
      obtain ⟨code, s, ins, hm, hc⟩ := Seg.build_instr hr i hi
      exact ⟨code, s, ins, List.mem_cons_of_mem _ hm, hc⟩
    · simp at h
  | cur, .fn code s ins :: rest, p, b, h, i, hi => by
    simp only [Seg.build] at h
    split at h
    · split at h
      · obtain ⟨⟨p', b'⟩, hr, hpb⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at hpb
        rw [← hpb.1] at hi
        simp only [List.mem_cons, gap, reduceCtorEq, false_or, List.mem_append] at hi
        rcases hi with hc | hp
        · exact ⟨code, s, ins, List.mem_cons_self, hc⟩
        · obtain ⟨code', s', ins', hm, hc⟩ := Seg.build_instr hr i hp
          exact ⟨code', s', ins', List.mem_cons_of_mem _ hm, hc⟩
      · simp at h
    · simp at h

/-- Several of leanVM's programs with the ELF symbols and GOT slots. The symbols and GOT slots are
given here; those of the member `ElfFn`s are not read. -/
structure SetImage where
  fns : List ElfFn
  symbols : List (String × Nat)
  got : List (String × Nat)

namespace SetImage
variable (F : SetImage)

/-- The segments: every body, and every symbol that is not a body's entry, by address. -/
def segs : List Seg :=
  Seg.sort (F.fns.map (fun f => .fn f.code f.start f.insns) ++
    (F.symbols.filter fun s => !(F.fns.any (·.entry == s.1))).map fun s => .sym s.1 s.2)

/-- The lowest address. -/
def base : Nat := (F.segs.head?.map Seg.addr).getD 0

/-- The host program of `F` (empty if the bodies do not match the ELF). -/
def toImage : Image :=
  match Seg.build F.base F.segs with
  | some (p, b) => ⟨F.base, p, b, F.got⟩
  | none => ⟨F.base, [], [], F.got⟩

/-- Every instruction of the host program is an instruction of one of the bodies. -/
theorem instr_mem {i : Instr} (h : (.instr i : Directive) ∈ F.toImage.prog) :
    ∃ f ∈ F.fns, (.instr i : Directive) ∈ f.code := by
  unfold toImage at h
  split at h
  · rename_i p b hb
    obtain ⟨code, s, ins, hm, hc⟩ := Seg.build_instr hb i h
    rw [segs, Seg.mem_sort, List.mem_append] at hm
    rcases hm with hm | hm
    · obtain ⟨f, hf, he⟩ := List.mem_map.mp hm
      cases he
      exact ⟨f, hf, hc⟩
    · obtain ⟨_, -, he⟩ := List.mem_map.mp hm
      cases he
  · simp at h

end SetImage

/-- memcpy, memset, keccak_f, Hasher::update, Hasher::finalize and LayerSignature::read in one
host program at their ELF addresses. -/
def sixSet : SetImage :=
  { fns := [memcpyFn, memsetFn, keccakFFn, updateFn, finalizeFn, layerReadFn]
    symbols := LeanXmssElf.Llvm.symbols, got := LeanXmssElf.Llvm.gotSlots }

/-- The host program of `sixSet`. -/
def sixImage : Image := sixSet.toImage

theorem six_noWrap : sixImage.NoWrap := by decide +kernel

/-- The `Host` holding the six bodies at their ELF layout. -/
@[instance_reducible] def sixHost : Host := sixImage.host six_noWrap

/-- Every instruction has ELF bytes, so the layout sizes are the ELF sizes. -/
theorem six_allPos : sixImage.allPos = true := by decide +kernel

theorem six_check : sixImage.check = true := by decide +kernel

theorem six_encodable : @Encodable sixHost Enc.enc (fun _ => {}) :=
  sixImage.encodable six_noWrap six_check

/-- No two code bytes collide, for any hints. -/
theorem six_codeConsistent (hints : Nat → Enc.enc.Hint) :
    @CodeConsistent sixHost Enc.enc hints :=
  sixImage.codeConsistent six_noWrap hints

/-! Where each body sits in the host program, and its entry label's address. -/

theorem six_memcpy_infix : memcpyFn.code.IsInfixAt sixImage.prog 7 :=
  isInfixAt_of_isPrefixOf (by decide +kernel)
theorem six_memset_infix : memsetFn.code.IsInfixAt sixImage.prog 40 :=
  isInfixAt_of_isPrefixOf (by decide +kernel)
theorem six_keccakF_infix : keccakFFn.code.IsInfixAt sixImage.prog 84 :=
  isInfixAt_of_isPrefixOf (by decide +kernel)
theorem six_update_infix : updateFn.code.IsInfixAt sixImage.prog 702 :=
  isInfixAt_of_isPrefixOf (by decide +kernel)
theorem six_finalize_infix : finalizeFn.code.IsInfixAt sixImage.prog 811 :=
  isInfixAt_of_isPrefixOf (by decide +kernel)
theorem six_layerRead_infix : layerReadFn.code.IsInfixAt sixImage.prog 897 :=
  isInfixAt_of_isPrefixOf (by decide +kernel)

/-- No label is defined twice in the host program. Kraken resolves a label to its first
definition, so a label repeated across two bodies would send the later body's jumps into the
earlier one. -/
theorem six_labels_nodup :
    (sixImage.prog.filterMap fun d => match d with | .label l => some l | _ => none).Nodup := by
  decide +kernel

theorem six_entry : ∀ f ∈ sixSet.fns, sixImage.labels.label f.entry = .ofNat f.start := by
  decide +kernel

/-- `ProgIn` for the host program from `ProgIn` for the six bodies. -/
theorem six_progIn {S : Instr → Prop} (h : ∀ f ∈ sixSet.fns, ProgIn S f.code) :
    ProgIn S sixImage.prog := by
  rw [progIn_iff_mem]
  intro i hi
  obtain ⟨f, hf, hc⟩ := sixSet.instr_mem hi
  exact (progIn_iff_mem.mp (h f hf)) i hc

end KrakenRefinement.Programs
