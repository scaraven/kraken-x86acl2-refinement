import KrakenRefinement.Programs.Defs

/-!
# Issue I-2: xmss_verify and wots_leaf are not `Encodable` at their ELF layout

Each of the two programs has a `.nopalign 16` (no fill byte) that sits at an address that is
already a multiple of 16 in the ELF, so it is 0 bytes long there: xmss_verify's directive 52 at
`0x204b40`, wots_leaf's directive 447 at `0x2067f0` (`xmssVerify_empty`, `wotsLeaf_empty`, from
the ELF walk `place`). Kraken's `Layout` requires every instruction size to be at least 1
(`instrSize_pos`), so:

* no `Layout` gives every instruction of these programs its ELF size (`xmssVerify_noLayout`,
  `wotsLeaf_noLayout`);
* `not_encodable_of_align`: under ANY `Host` whose program has an alignment directive at an
  address that is a multiple of its alignment, `Encodable Enc.enc hints` is false, for every
  hint function. The encoder gives the empty padding 0 bytes, which is not the layout size.
  Hence `xmssVerify_not_encodable`/`wotsLeaf_not_encodable`: any `Host` that contains the program
  and puts that directive at its ELF address is not `Encodable`. These hypotheses are
  satisfiable: `xmssVerify_host_not_encodable`/`wotsLeaf_host_not_encodable` apply them to
  `ElfFn.host`, whose layout gives the directive size 1 (so it is not the ELF's layout).

A host can make these programs `Encodable` only by placing the directive at an address that is
not a multiple of 16, which changes the code that follows (and is not the ELF), or by changing
the program. `xmssVerifyDroppedFn`/`wotsLeafDroppedFn` do the latter, and are NOT leanVM's
programs: the program with the empty directive removed (`List.eraseIdx`), which at the ELF
layout encodes to exactly the ELF bytes (`xmssVerifyDropped_encodable`,
`wotsLeafDropped_encodable`). They exist to show that I-2 is the only obstacle, nothing else.
-/

namespace KrakenRefinement.Programs

open KrakenRefinement.Enc

/-- At an address that is a multiple of the alignment, the padding is empty (or the encoder
rejects the directive). -/
theorem alignBytes_aligned (s : NopStyle) (pad : Option Nat) {addr : Int64} {a : Nat}
    (ha : addr.toBitVec.toNat % a = 0) :
    alignBytes s addr a pad = none ∨ alignBytes s addr a pad = some [] := by
  have h0 : nops s 0 = [] := by cases s <;> rfl
  unfold alignBytes
  rw [ha, Nat.sub_zero, Nat.mod_self]
  split
  · exact .inl rfl
  · split
    · exact .inr (by simp only [h0])
    · exact .inr rfl
    · split
      · exact .inr (by simp)
      · exact .inl rfl

/-- An alignment directive at an address that is a multiple of its alignment makes `Encodable`
false, whatever the hints. -/
theorem not_encodable_of_align [Host] (hints : Nat → enc.Hint) {k : Nat} {aw w : Width}
    {a : Nat} {pad : Option Nat}
    (hk : Host.prog[k]? = some (.instr (.regular aw w (.nopalign a pad)) : Directive))
    (ha : (Host.addrOf k).toBitVec.toNat % a = 0) :
    ¬ Encodable enc hints := by
  rintro ⟨henc, -⟩
  obtain ⟨bs, he, hlen⟩ := henc k _ hk
  have hpos := Host.layout.instrSize_pos k
  have hA := alignBytes_aligned (hints k).nops pad ha
  change encode _ (Host.addrOf k) (Host.layout.instrSize k) (hints k)
    (.regular aw w (.nopalign a pad)) = some bs at he
  simp only [encode, encodeAt] at he
  rcases hA with hA | hA <;> rw [hA] at he
  · exact absurd he (by simp)
  · exact absurd he (by simp; omega)

/-- The ELF bytes of each directive of a program (the ELF walk `place`; `[]` for a label). -/
def ElfFn.codeBytes (f : ElfFn) : List (List Nat) := (place f.start f.insns f.code).getD []

/-- The ELF address of directive `k` of a program. -/
def ElfFn.elfAddr (f : ElfFn) (k : Nat) : Nat := f.start + ((f.codeBytes.take k).map List.length).sum

/-- The instruction at directive `k` of `f.code` has no ELF bytes. -/
def ElfFn.EmptyAt (f : ElfFn) (k : Nat) : Prop :=
  (∃ i, f.code[k]? = some (.instr i : Directive)) ∧ f.codeBytes.getD k [] = []

/-- No layout gives every instruction its ELF size if one has none. -/
theorem ElfFn.noLayout (f : ElfFn) {k : Nat} (h : f.EmptyAt k) :
    ¬ ∃ L : Layout, ∀ k i, f.code[k]? = some (.instr i : Directive) →
      L.instrSize k = (f.codeBytes.getD k []).length := by
  rintro ⟨L, hL⟩
  obtain ⟨⟨i, hi⟩, h0⟩ := h
  have := hL k i hi
  rw [h0] at this
  exact absurd this (Nat.ne_of_gt (L.instrSize_pos k))

/-- Any host containing `f.code` that puts directive `k`, an alignment directive whose ELF
address is a multiple of `a`, at its ELF address, is not `Encodable`. -/
theorem ElfFn.not_encodable (f : ElfFn) [Host] (hints : Nat → enc.Hint) {k off : Nat}
    {aw w : Width} {a : Nat} {pad : Option Nat}
    (hk : f.code[k]? = some (.instr (.regular aw w (.nopalign a pad)) : Directive))
    (hmod : f.elfAddr k % a = 0) (hsmall : f.elfAddr k < 2 ^ 64)
    (hin : f.code.IsInfixAt Host.prog off) (haddr : Host.addrOf (off + k) = .ofNat (f.elfAddr k)) :
    ¬ Encodable enc hints := by
  refine not_encodable_of_align hints (k := off + k) (aw := aw) (w := w) (a := a) (pad := pad) ?_ ?_
  · obtain ⟨t, ht⟩ := hin
    rw [← List.getElem?_drop, ← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1]
    exact hk
  · rw [haddr, Int64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsmall]
    exact hmod

/-! ## xmss_verify -/

theorem xmssVerify_code_52 : xmssVerifyFn.code[52]? =
    some (.instr (.regular .W64 .W64 (.nopalign 16 none)) : Directive) := by decide +kernel

theorem xmssVerify_empty : xmssVerifyFn.EmptyAt 52 ∧ xmssVerifyFn.elfAddr 52 = 0x204b40 :=
  ⟨⟨⟨_, xmssVerify_code_52⟩, by decide +kernel⟩, by decide +kernel⟩

theorem xmssVerify_noLayout :
    ¬ ∃ L : Layout, ∀ k i, xmssVerifyFn.code[k]? = some (.instr i : Directive) →
      L.instrSize k = (xmssVerifyFn.codeBytes.getD k []).length :=
  xmssVerifyFn.noLayout xmssVerify_empty.1

/-- Any `Host` that contains xmss_verify's code and puts its directive 52 at its ELF address
`0x204b40` is not `Encodable`, for any hints. -/
theorem xmssVerify_not_encodable [Host] (hints : Nat → enc.Hint) {off : Nat}
    (hin : xmssVerifyFn.code.IsInfixAt Host.prog off)
    (haddr : Host.addrOf (off + 52) = 0x204b40) : ¬ Encodable enc hints :=
  xmssVerifyFn.not_encodable hints xmssVerify_code_52 (by rw [xmssVerify_empty.2])
    (by rw [xmssVerify_empty.2]; omega) hin (by rw [haddr, xmssVerify_empty.2]; rfl)

/-! ## wots_leaf -/

theorem wotsLeaf_code_447 : wotsLeafFn.code[447]? =
    some (.instr (.regular .W64 .W64 (.nopalign 16 none)) : Directive) := by decide +kernel

theorem wotsLeaf_empty : wotsLeafFn.EmptyAt 447 ∧ wotsLeafFn.elfAddr 447 = 0x2067f0 :=
  ⟨⟨⟨_, wotsLeaf_code_447⟩, by decide +kernel⟩, by decide +kernel⟩

theorem wotsLeaf_noLayout :
    ¬ ∃ L : Layout, ∀ k i, wotsLeafFn.code[k]? = some (.instr i : Directive) →
      L.instrSize k = (wotsLeafFn.codeBytes.getD k []).length :=
  wotsLeafFn.noLayout wotsLeaf_empty.1

/-- Any `Host` that contains wots_leaf's code and puts its directive 447 at its ELF address
`0x2067f0` is not `Encodable`, for any hints. -/
theorem wotsLeaf_not_encodable [Host] (hints : Nat → enc.Hint) {off : Nat}
    (hin : wotsLeafFn.code.IsInfixAt Host.prog off)
    (haddr : Host.addrOf (off + 447) = 0x2067f0) : ¬ Encodable enc hints :=
  wotsLeafFn.not_encodable hints wotsLeaf_code_447 (by rw [wotsLeaf_empty.2])
    (by rw [wotsLeaf_empty.2]; omega) hin (by rw [haddr, wotsLeaf_empty.2]; rfl)

/-! ## The hypotheses are satisfiable

`ElfFn.host` gives the empty directive size 1 (`max 1`), so this host is NOT the ELF's layout
(everything after the directive is one byte off). It contains the program and puts the directive
at its ELF address, so the theorems above apply to it. -/

theorem xmssVerify_noWrap : xmssVerifyFn.NoWrap := by decide +kernel

theorem xmssVerify_code_infix : xmssVerifyFn.code.IsInfixAt xmssVerifyFn.prog 13 :=
  isInfixAt_of_isPrefixOf (by decide +kernel)

/-- The size-1 host of xmss_verify (not the ELF's layout) is not `Encodable`, for any hints. -/
theorem xmssVerify_host_not_encodable (hints : Nat → enc.Hint) :
    ¬ @Encodable (xmssVerifyFn.host xmssVerify_noWrap) enc hints :=
  letI := xmssVerifyFn.host xmssVerify_noWrap
  have hsum : Int64.ofNat xmssVerifyFn.toImage.base +
      .ofNat ((xmssVerifyFn.toImage.exeProg.take (13 + 52)).map (·.size)).sum = 0x204b40 := by
    decide +kernel
  have hin : xmssVerifyFn.code.IsInfixAt Host.prog 13 :=
    (xmssVerifyFn.host_prog xmssVerify_noWrap).symm ▸ xmssVerify_code_infix
  xmssVerify_not_encodable hints hin
    ((xmssVerifyFn.toImage.host_addrOf xmssVerify_noWrap _).trans hsum)

theorem wotsLeaf_noWrap : wotsLeafFn.NoWrap := by decide +kernel

theorem wotsLeaf_code_infix : wotsLeafFn.code.IsInfixAt wotsLeafFn.prog 31 :=
  isInfixAt_of_isPrefixOf (by decide +kernel)

/-- The size-1 host of wots_leaf (not the ELF's layout) is not `Encodable`, for any hints. -/
theorem wotsLeaf_host_not_encodable (hints : Nat → enc.Hint) :
    ¬ @Encodable (wotsLeafFn.host wotsLeaf_noWrap) enc hints :=
  letI := wotsLeafFn.host wotsLeaf_noWrap
  have hsum : Int64.ofNat wotsLeafFn.toImage.base +
      .ofNat ((wotsLeafFn.toImage.exeProg.take (31 + 447)).map (·.size)).sum = 0x2067f0 := by
    decide +kernel
  have hin : wotsLeafFn.code.IsInfixAt Host.prog 31 :=
    (wotsLeafFn.host_prog wotsLeaf_noWrap).symm ▸ wotsLeaf_code_infix
  wotsLeaf_not_encodable hints hin
    ((wotsLeafFn.toImage.host_addrOf wotsLeaf_noWrap _).trans hsum)

/-! ## NOT the real programs: the empty directive removed -/

/-- xmss_verify with its empty directive 52 removed. NOT leanVM's program. -/
def xmssVerifyDroppedFn : ElfFn := { xmssVerifyFn with code := xmssVerifyFn.code.eraseIdx 52 }

/-- wots_leaf with its empty directive 447 removed. NOT leanVM's program. -/
def wotsLeafDroppedFn : ElfFn := { wotsLeafFn with code := wotsLeafFn.code.eraseIdx 447 }

theorem xmssVerifyDropped_noWrap : xmssVerifyDroppedFn.NoWrap := by decide +kernel
theorem xmssVerifyDropped_allPos : xmssVerifyDroppedFn.allPos = true := by decide +kernel
theorem xmssVerifyDropped_check : xmssVerifyDroppedFn.check = true := by decide +kernel

/-- NOT leanVM's xmss_verify: `Encodable` for the program without its empty directive. -/
theorem xmssVerifyDropped_encodable :
    @Encodable (xmssVerifyDroppedFn.host xmssVerifyDropped_noWrap) enc (fun _ => {}) :=
  xmssVerifyDroppedFn.encodable _ xmssVerifyDropped_check

theorem wotsLeafDropped_noWrap : wotsLeafDroppedFn.NoWrap := by decide +kernel
theorem wotsLeafDropped_allPos : wotsLeafDroppedFn.allPos = true := by decide +kernel
theorem wotsLeafDropped_check : wotsLeafDroppedFn.check = true := by decide +kernel

/-- NOT leanVM's wots_leaf: `Encodable` for the program without its empty directive. -/
theorem wotsLeafDropped_encodable :
    @Encodable (wotsLeafDroppedFn.host wotsLeafDropped_noWrap) enc (fun _ => {}) :=
  wotsLeafDroppedFn.encodable _ wotsLeafDropped_check

end KrakenRefinement.Programs
