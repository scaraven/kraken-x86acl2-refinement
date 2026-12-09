import KrakenRefinement.Programs.Layout
import KrakenRefinement.Glue.EncTransfer

/-!
# The layout checker under `Enc.encX` (EXTEND-ABC §2.3 (5))

`Programs/Layout.lean` checks a laid-out program against its expected bytes under `Enc.enc`. The
witnesses of E10 contain SSE instructions, which only `Enc.encX` encodes, so this file repeats
the checker for `Enc.encX` at the default hint `hintX0`: `checkFromX` (a Boolean pass for
`decide +kernel`), its soundness `checkFromX_sound`, and for an `Image` `f`: `f.checkX`,
`f.encodableX` (`Encodable Enc.encX`) and `f.codeConsistentX`.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
namespace KrakenRefinement.Programs

open KrakenRefinement.Enc

/-- The default hint of `Enc.encX`: the default scalar hint and the default VEX hint. -/
def hintX0 : Enc.encX.Hint := (({} : Enc.Hint), ({} : Enc.VexHint))

/-- `checkFrom` with `encodeX`. -/
def checkFromX (L : Labels) (h : HintX) : Int64 → List (Kraken.Sized Directive) →
    List (List Nat) → Bool
  | _, [], _ => true
  | a, c :: cs, bss =>
    (match c.directive with
     | .instr i =>
       decide (encodeX L a c.size h i = some ((bss.headD []).map UInt8.ofNat)) &&
         decide (a.toBitVec.toNat + c.size < 2 ^ 47)
     | _ => true) && checkFromX L h (a + .ofNat c.size) cs bss.tail

theorem checkFromX_sound (L : Labels) (h : HintX) :
    ∀ (cs : List (Kraken.Sized Directive)) (a : Int64) (bss : List (List Nat)),
      checkFromX L h a cs bss = true →
      ∀ (k : Nat) (i : Instr) (s : Nat), cs[k]? = some ⟨.instr i, s⟩ →
        let a' := a + .ofNat ((cs.take k).map (·.size)).sum
        encodeX L a' s h i = some ((bss.getD k []).map UInt8.ofNat) ∧
          a'.toBitVec.toNat + s < 2 ^ 47
  | [], _, _, _, k, _, _, hk => by simp at hk
  | c :: cs, a, bss, hc, 0, i, s, hk => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    simp only [checkFromX, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨he, hlt⟩, -⟩ := hc
    refine ⟨?_, by simpa using hlt⟩
    cases bss <;> simpa using he
  | c :: cs, a, bss, hc, k + 1, i, s, hk => by
    simp only [List.getElem?_cons_succ] at hk
    simp only [checkFromX, Bool.and_eq_true] at hc
    have := checkFromX_sound L h cs _ _ hc.2 k i s hk
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, Int64.ofNat_add,
      ← Int64.add_assoc]
    refine ⟨?_, this.2⟩
    rw [this.1]
    cases bss <;> simp

theorem encodeX_of_check [Host] (bss : List (List Nat))
    (h : checkFromX ⟨fun l => labelAddr l Host.exe.startAddr Host.exe.program, Host.gotSlot⟩
      hintX0 Host.exe.startAddr Host.exe.program bss = true)
    {k : Nat} {i : Instr} (hk : Host.prog[k]? = some (.instr i : Directive)) :
    encX.encode inferInstance (ctxAt encX (fun _ => hintX0) k) i =
        some ((bss.getD k []).map UInt8.ofNat) ∧
      (Host.addrOf k).toBitVec.toNat + Host.layout.instrSize k < 2 ^ 47 := by
  have hL : (inferInstance : Labels) =
      ⟨fun l => labelAddr l Host.exe.startAddr Host.exe.program, Host.gotSlot⟩ :=
    labels_eq Host.exe Host.gotSlot
  show encodeX inferInstance (Host.addrOf k) (Host.layout.instrSize k) hintX0 i = _ ∧ _
  rw [hL]
  exact checkFromX_sound _ _ _ _ _ h k i _ (exe_getElem?_instr hk)

theorem encodableX_of_check [Host] (bss : List (List Nat))
    (h : checkFromX ⟨fun l => labelAddr l Host.exe.startAddr Host.exe.program, Host.gotSlot⟩
      hintX0 Host.exe.startAddr Host.exe.program bss = true) :
    Encodable encX (fun _ => hintX0) := by
  refine ⟨fun k i hk => ?_, fun k i hk j hj => ?_⟩
  · obtain ⟨he, -⟩ := encodeX_of_check bss h hk
    exact ⟨_, he, encX_length he⟩
  · obtain ⟨-, hlt⟩ := encodeX_of_check bss h hk
    apply canonical_of_lt
    simp only [byteAddr, Int64.toBitVec_add, BitVec.toNat_add, Int64.toBitVec_ofNat',
      BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := j) (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem encX_codeBytes_le [Host] (hints : Nat → encX.Hint) (k : Nat) :
    (codeBytes encX hints k).length ≤ Host.layout.instrSize k := by
  unfold codeBytes
  split
  · cases h : encX.encode inferInstance (ctxAt encX hints k) _ with
    | none => simp
    | some bs => simp only [Option.getD_some]; exact Nat.le_of_eq (encX_length h)
  · simp

namespace Image
variable (f : Image)

/-- `f.check` under `Enc.encX` and `hintX0`. -/
def checkX : Bool := checkFromX f.labels hintX0 (.ofNat f.base) f.exeProg f.bytes

theorem checkX_host (hw : f.WF) (h : f.checkX = true) :
    letI := f.host hw
    checkFromX ⟨fun l => labelAddr l Host.exe.startAddr Host.exe.program, Host.gotSlot⟩ hintX0
      Host.exe.startAddr Host.exe.program f.bytes = true := by
  letI := f.host hw
  have hp : Host.exe.program = f.exeProg := f.apply_program
  have hs : Host.exe.startAddr = .ofNat f.base := rfl
  rw [hp, hs]
  exact h

/-- `Encodable Enc.encX` at the layout of `f`, from `f.checkX`. -/
theorem encodableX (hw : f.WF) (h : f.checkX = true) :
    @Encodable (f.host hw) encX (fun _ => hintX0) :=
  @encodableX_of_check (f.host hw) f.bytes (f.checkX_host hw h)

/-- No two code bytes of the host of `f` collide under `Enc.encX` (any hints). -/
theorem codeConsistentX (hw : f.WF) (hints : Nat → encX.Hint) :
    @CodeConsistent (f.host hw) encX hints := by
  letI := f.host hw
  refine codeConsistent_of_noWrap (encX_codeBytes_le hints) ?_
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

end Image

end KrakenRefinement.Programs
