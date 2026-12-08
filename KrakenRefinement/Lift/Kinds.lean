import KrakenRefinement.Lift.Safe
import KrakenRefinement.Sim.Bridge.Mov

/-!
# How a Kraken instruction moves `rsp` and the pc, read off its syntax

`rspKind i` classifies an instruction by its effect on `rsp`, the pc and the data-memory domain.
`safe_kind` proves, for every class but `other`, what every successful outcome of the instruction
satisfies (`KindPost`), from Kraken's own `Operation.interp`:

* `keep`: falls through; `rsp` and the domain are unchanged (no destination is `rsp`-based);
* `branch l` (`jcc`): as `keep`, but the pc may also be label `l`;
* `jmp l` (`jmp` to a label): `rsp` and domain unchanged, pc is label `l`;
* `push`, `call`: the new `rsp` is the old one minus 8 and is mapped;
* `pop` (not into `rsp`), `ret`: the old `rsp` is mapped and the new one is the old one plus 8;
* `subRsp n`, `addRsp n`: `sub`/`add` of an immediate to `rsp`, falling through;
* `access j`: a `mov` to or from `j(%rsp)`, or a `cmp` of `j(%rsp)` (64-bit address size): as
  `keep`, and `rsp + j` is mapped.

The classifier is conservative: anything it does not recognise is `other`, and the lifting theorem
(`Lift/Step1.lean`) requires no `other` instruction in the program.
-/

namespace KrakenRefinement.Lift

open Sim

/-! ## The classifier -/

/-- An instruction's effect on `rsp` and the pc. -/
inductive RspKind
  | keep
  | branch (l : Kraken.Label)
  | jmp (l : Kraken.Label)
  | push
  | pop
  | call
  | ret
  | subRsp (n : Int64)
  | addRsp (n : Int64)
  | access (j : Int64)
  | other
  deriving DecidableEq

/-- Operations that fall through and write no `rsp`-based register. -/
def keepOp {w : Width} : Operation w → Bool
  | .mov d _ | .movzx d _ | .movsx d _ | .setcc _ d | .add d _ | .adc d _ | .sub d _
  | .sbb d _ | .and d _ | .or d _ | .xor d _ | .not d | .neg d | .inc d | .dec d
  | .shl d _ | .shr d _ | .sar d _ | .rol d _ | .ror d _ | .shrd d _ _ | .shld d _ _ => NoRsp d
  | .cmovcc _ r _ | .lea r _ | .bswap r | .bts r _ => r.base != .rsp
  | .imul (some d) _ _ => NoRsp d
  | .imul none s _ => NoRsp s
  | .cmp _ _ | .test _ _ | .bt _ _ | .nop _ | .nopalign _ _ | .cld | .std => true
  | _ => false

/-- The memory operand `j(%rsp)`. -/
def rspMem (j : Int64) : AddrExpr := ⟨some (.reg .rsp), none, .int64 j⟩

/-- The classifier (conservative). -/
def rspKind : Instr → RspKind
  | .regular _ .W64 (.push _) => .push
  | .regular _ .W64 (.pop (.reg r)) => if r.base = .rsp then .other else .pop
  | .regular _ _ (.call _) => .call
  | .regular _ _ .ret => .ret
  | .regular _ _ (.jcc _ l) => .branch l
  | .regular _ _ (.jmp (.rel (.sub (.label l) .after_current_instruction))) => .jmp l
  | .regular _ .W64 (.sub (.reg (.low .rsp .W64)) (.imm (.int64 n))) => .subRsp n
  | .regular _ .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 n))) => .addRsp n
  | .regular .W64 _ (.mov (.mem a) _) =>
    match a with
    | ⟨some (.reg .rsp), none, .int64 j⟩ => .access j
    | _ => .keep
  | .regular .W64 _ (.mov d (.regOrMem (.mem a))) =>
    match a with
    | ⟨some (.reg .rsp), none, .int64 j⟩ => if NoRsp d then .access j else .other
    | _ => if NoRsp d then .keep else .other
  | .regular .W64 _ (.cmp (.mem a) _) =>
    match a with
    | ⟨some (.reg .rsp), none, .int64 j⟩ => .access j
    | _ => .keep
  | .regular _ _ op => if keepOp op then .keep else .other
  | .avx .. => .other

/-! ## What each class guarantees -/

section Post
variable [Host]

/-- The address after directive `k`. -/
def fallOf (k : Nat) : Int64 := Host.addrOf k + .ofNat (Host.layout.instrSize k)

/-- Same data-memory domain. -/
def DomEq (d d' : MachineData) : Prop := ∀ a, a ∈ d'.dmem ↔ a ∈ d.dmem

/-- What every successful outcome `s'` of an instruction of class `κ` at directive `k`, run from
data `d`, satisfies. -/
def KindPost (k : Nat) (d : MachineData) : RspKind → MachineState → Prop
  | .keep, s' => s'.pc = fallOf k ∧ Keep d s'.data
  | .branch l, s' => (s'.pc = fallOf k ∨ s'.pc = Labels.label l) ∧ Keep d s'.data
  | .jmp l, s' => s'.pc = Labels.label l ∧ Keep d s'.data
  | .push, s' => s'.pc = fallOf k ∧ DomEq d s'.data ∧
      rspOf s'.data = rspOf d - 8 ∧ rspOf s'.data ∈ d.dmem
  | .pop, s' => s'.pc = fallOf k ∧ DomEq d s'.data ∧
      rspOf d ∈ d.dmem ∧ rspOf s'.data = rspOf d + 8
  | .call, s' => DomEq d s'.data ∧ rspOf s'.data = rspOf d - 8 ∧ rspOf s'.data ∈ d.dmem
  | .ret, s' => DomEq d s'.data ∧ rspOf d ∈ d.dmem ∧ rspOf s'.data = rspOf d + 8
  | .subRsp n, s' => s'.pc = fallOf k ∧ DomEq d s'.data ∧ rspOf s'.data = rspOf d - n.toBitVec
  | .addRsp n, s' => s'.pc = fallOf k ∧ DomEq d s'.data ∧ rspOf s'.data = rspOf d + n.toBitVec
  | .access j, s' => s'.pc = fallOf k ∧ Keep d s'.data ∧ rspOf d + j.toBitVec ∈ d.dmem
  | .other, _ => True

end Post

/-! ## Operations that keep `rsp` -/

section Keep
variable [Labels] [AddressSize] {P : MachineState → Prop} {d₀ : MachineData}

omit [Labels] [AddressSize] in
theorem ne_of_bne {r : Reg64} (h : (r != .rsp) = true) : r ≠ .rsp := by
  rintro rfl; exact absurd h (by decide)

omit [Labels] [AddressSize] in
theorem safe_reg {w : Width} (r : Reg w) {d : MachineData} (hk : Keep d₀ d) {q : Std.Rco Int64}
    {ret : w.type → MachineData → Effects} (h : ∀ v d', Keep d₀ d' → Safe P (ret v d')) :
    Safe P (r.interp d q ret) := h _ d hk

omit [AddressSize] in
theorem safe_bitOffset {w : Width} (o : BitOffset w) {d : MachineData} {q : Std.Rco Int64}
    {ret : Nat → Effects} (h : ∀ n, Safe P (ret n)) : Safe P (o.interp d q ret) := by
  cases o <;> exact h _

-- One step of the `keepOp` proof: peel one reader, writer, nondeterministic choice or branch.
set_option hygiene false in
macro "keep_step" : tactic => `(tactic| first
  | (exact hn _ (by assumption))
  | (exact hn _ (Keep.regs (by assumption) rfl rfl))
  | (exact hn _ (Keep.setReg (by assumption) _ _ (ne_of_bne (by assumption))))
  | (refine safe_rm _ (by assumption) fun _ _ _ => ?_)
  | (refine safe_operand _ (by assumption) fun _ _ _ => ?_)
  | (refine safe_set _ (by assumption) (by assumption) hn)
  | (refine safe_set _ (by assumption) (Keep.regs (by assumption) rfl rfl) hn)
  | (refine safe_set _ (by assumption) (by assumption) fun _ _ => ?_)
  | (refine safe_set _ (by assumption) (Keep.regs (by assumption) rfl rfl) fun _ _ => ?_)
  | (refine safe_reg _ (by assumption) fun _ _ _ => ?_)
  | (refine safe_bitOffset _ fun _ => ?_)
  | trivial
  | (refine safe_undef fun _ => ?_)
  | (split)
  | (dsimp only))

/-- A `keepOp` operation calls only `next`, with `rsp` and the domain unchanged. -/
theorem safe_keepOp {w : Width} (op : Operation w) (h : keepOp op = true) {p : Std.Rco Int64}
    {d : MachineData} (hk : Keep d₀ d) {next : MachineData → Effects}
    {jmp : Int64 → MachineData → Effects} (hn : ∀ d', Keep d₀ d' → Safe P (next d')) :
    Safe P (Operation.interp op p d next jmp) := by
  cases op
  case imul dst _ _ =>
    cases dst <;> simp only [keepOp] at h <;> dsimp only [Operation.interp] <;> repeat keep_step
  all_goals simp only [keepOp] at h <;> (try exact absurd h (by decide))
  all_goals (dsimp only [Operation.interp]; repeat keep_step)

end Keep

/-! ## The other classes -/

section Kinds
variable [Host] {k : Nat} {d : MachineData}

omit [Host] in
theorem get64_set64_self' (m : Reg64s) (r : Reg64) (v : BitVec 64) :
    (m.set64 r v).get64 r = v := by
  cases r <;> simp [Reg64s.set64, Reg64s.get64]

omit [Host] in
theorem get_low64' (m : Reg64s) (r : Reg64) : m.get (.low r .W64) = m.get64 r := by
  simp [Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop]

omit [Host] in
theorem int64_add_sub_cancel (a b : Int64) : a + (b - a) = b := by
  apply Int64.toBitVec_inj.mp
  simp only [Int64.toBitVec_add, Int64.toBitVec_sub]
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

/-- `instrEffect` of a regular instruction is its `Operation.interp` (definitional). -/
theorem safe_regular (a w : Width) (op : Operation w) (P : MachineState → Prop) :
    Safe P (instrEffect k (.regular a w op) d) =
      Safe P (Operation.interp (address_size := .mk a) op
        ⟨Host.addrOf k, fallOf k⟩ d (fun d' => .done ⟨d', fallOf k⟩)
        (fun pc d' => .done ⟨d', pc⟩)) := rfl

theorem safe_kind_keep (a w : Width) (op : Operation w) (h : keepOp op = true) :
    Safe (KindPost k d .keep) (instrEffect k (.regular a w op) d) := by
  rw [safe_regular]
  letI : AddressSize := ⟨a⟩
  exact safe_keepOp op h (Keep.refl d) fun d' hk => ⟨rfl, hk⟩

theorem safe_kind_push (a : Width) (src : Operand .W64) :
    Safe (KindPost k d .push) (instrEffect k (.regular a .W64 (.push src)) d) := by
  rw [safe_regular]
  letI : AddressSize := ⟨a⟩
  dsimp only [Operation.interp]
  refine safe_operand src (Keep.refl d) fun v d1 h1 => safe_store fun d' hr hm hw => ?_
  have hr' : rspOf d' = rspOf d - 8 := by
    simp only [rspOf, hr, get64_set64_self', h1.1]; rfl
  have h2 : d1.regs.get64 .rsp - 8 ∈ d1.dmem := by simpa [rspOf] using hw 0 (by decide)
  rw [h1.1] at h2
  exact ⟨rfl, fun x => (hm x).trans (h1.2 x), hr', hr' ▸ (h1.2 _).mp h2⟩

theorem safe_kind_pop (a : Width) (r : Reg .W64) (hr : r.base ≠ .rsp) :
    Safe (KindPost k d .pop) (instrEffect k (.regular a .W64 (.pop (.reg r))) d) := by
  rw [safe_regular]
  letI : AddressSize := ⟨a⟩
  dsimp only [Operation.interp]
  refine safe_load fun v hw => ?_
  refine ⟨rfl, fun _ => Iff.rfl, ?_, ?_⟩
  · simpa [rspOf] using hw 0 (by decide)
  · show (((d.regs.set64 .rsp (d.regs.get64 .rsp + _)).set r v).get64 .rsp) = _
    rw [get64_rsp_set _ r v hr, get64_set64_self']; rfl

theorem safe_kind_call (a w : Width) (tgt : RelRegOrMem) :
    Safe (KindPost k d .call) (instrEffect k (.regular a w (.call tgt)) d) := by
  rw [safe_regular]
  letI : AddressSize := ⟨a⟩
  dsimp only [Operation.interp]
  refine safe_relrm tgt (Keep.refl d) fun v d1 h1 => safe_store fun d' hr hm hw => ?_
  have hr' : rspOf d' = rspOf d - 8 := by
    simp only [rspOf, hr, get64_set64_self', h1.1]; rfl
  have h2 : d1.regs.get64 .rsp - 8 ∈ d1.dmem := by simpa [rspOf] using hw 0 (by decide)
  rw [h1.1] at h2
  exact ⟨fun x => (hm x).trans (h1.2 x), hr', hr' ▸ (h1.2 _).mp h2⟩

theorem safe_kind_ret (a w : Width) :
    Safe (KindPost k d .ret) (instrEffect k (.regular a w .ret) d) := by
  rw [safe_regular]
  letI : AddressSize := ⟨a⟩
  dsimp only [Operation.interp]
  refine safe_load fun v hw => ?_
  refine ⟨fun _ => Iff.rfl, by simpa [rspOf] using hw 0 (by decide), ?_⟩
  show (d.regs.set64 .rsp (d.regs.get64 .rsp + 8)).get64 .rsp = _
  rw [get64_set64_self']; rfl

theorem safe_kind_branch (a w : Width) (cc : CondCode) (l : Kraken.Label) :
    Safe (KindPost k d (.branch l)) (instrEffect k (.regular a w (.jcc cc l)) d) := by
  rw [safe_regular]
  show Safe _ (if cc.interp d.status then _ else _)
  split
  · exact ⟨Or.inr rfl, Keep.refl d⟩
  · exact ⟨Or.inl rfl, Keep.refl d⟩

theorem safe_kind_jmp (a w : Width) (l : Kraken.Label) :
    Safe (KindPost k d (.jmp l))
      (instrEffect k (.regular a w (.jmp (.rel (.sub (.label l) .after_current_instruction)))) d) := by
  rw [safe_regular]
  refine ⟨?_, Keep.refl d⟩
  show Int64.ofBitVec (fallOf k + (Labels.label l - fallOf k)).toBitVec = _
  rw [int64_add_sub_cancel, Int64.ofBitVec_toBitVec]

theorem safe_kind_subRsp (a : Width) (n : Int64) :
    Safe (KindPost k d (.subRsp n))
      (instrEffect k (.regular a .W64 (.sub (.reg (.low .rsp .W64)) (.imm (.int64 n)))) d) := by
  rw [safe_regular]
  refine ⟨rfl, fun _ => Iff.rfl, ?_⟩
  show ((d.regs.set (.low .rsp .W64) _).get64 .rsp) = _
  simp only [Reg64s.set, get64_set64_self', get_low64', rspOf, BitVec.truncate_eq_setWidth,
    BitVec.setWidth_eq]
  rfl

theorem safe_kind_addRsp (a : Width) (n : Int64) :
    Safe (KindPost k d (.addRsp n))
      (instrEffect k (.regular a .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 n)))) d) := by
  rw [safe_regular]
  refine ⟨rfl, fun _ => Iff.rfl, ?_⟩
  show ((d.regs.set (.low .rsp .W64) _).get64 .rsp) = _
  simp only [Reg64s.set, get64_set64_self', get_low64', rspOf, BitVec.truncate_eq_setWidth,
    BitVec.setWidth_eq]
  rw [BitVec.add_comm]
  rfl

omit [Host] in
theorem pos_bytes (w : Width) : 0 < w.bytes := by cases w <;> decide

theorem safe_kind_accessSt (w : Width) (j : Int64) (src : Operand w) :
    Safe (KindPost k d (.access j)) (instrEffect k (.regular .W64 w (.mov (.mem (rspMem j)) src)) d) := by
  rw [safe_regular]
  letI : AddressSize := ⟨.W64⟩
  dsimp only [Operation.interp]
  refine safe_operand src (Keep.refl d) fun v d1 h1 => ?_
  dsimp only [MachineData.set]
  refine safe_store fun d' hr hm hw => ⟨rfl, ⟨hr ▸ h1.1, fun x => (hm x).trans (h1.2 x)⟩, ?_⟩
  have h2 := hw 0 (pos_bytes w)
  have ha := krAddr_eq d1.regs .rsp (.int64 j) ⟨Host.addrOf k, fallOf k⟩
  simp only [krAddr] at ha
  rw [rspMem, ha, h1.1, BitVec.add_zero] at h2
  exact (h1.2 _).mp h2

theorem safe_kind_accessLd (w : Width) (j : Int64) (dst : RegOrMem w) (hd : NoRsp dst = true) :
    Safe (KindPost k d (.access j))
      (instrEffect k (.regular .W64 w (.mov dst (.regOrMem (.mem (rspMem j))))) d) := by
  rw [safe_regular]
  dsimp only [Operation.interp, Operand.interp, RegOrMem.interp]
  refine safe_load fun v hw => ?_
  letI : AddressSize := ⟨.W64⟩
  refine safe_set dst hd (Keep.refl d) fun d' hk => ⟨rfl, hk, ?_⟩
  have h2 := hw 0 (pos_bytes w)
  have ha := krAddr_eq d.regs .rsp (.int64 j) ⟨Host.addrOf k, fallOf k⟩
  simp only [krAddr] at ha
  rw [rspMem, ha, BitVec.add_zero] at h2
  exact h2

theorem safe_kind_accessCmp (w : Width) (j : Int64) (b : Operand w) :
    Safe (KindPost k d (.access j)) (instrEffect k (.regular .W64 w (.cmp (.mem (rspMem j)) b)) d) := by
  rw [safe_regular]
  letI : AddressSize := ⟨.W64⟩
  dsimp only [Operation.interp, RegOrMem.interp]
  refine safe_load fun v hw => ?_
  refine safe_operand b (Keep.refl d) fun v' d1 h1 => ⟨rfl, h1.regs rfl rfl, ?_⟩
  have h2 := hw 0 (pos_bytes w)
  have ha := krAddr_eq d.regs .rsp (.int64 j) ⟨Host.addrOf k, fallOf k⟩
  simp only [krAddr] at ha
  rw [rspMem, ha, BitVec.add_zero] at h2
  exact h2

theorem safe_other (e : Effects) : Safe (KindPost k d .other) e := by
  induction e with
  | done => trivial
  | unimplemented | gp_unaligned | nonmem_load | nonmem_store => trivial
  | undefined _ ih => exact ih
  | require_read_access _ _ ih => exact ih ()
  | require_write_access _ _ ih => exact ih ()
  | require_exec_access _ _ ih => exact ih ()

/-- Every class's guarantee, for every instruction. -/
theorem safe_kind (i : Instr) : Safe (KindPost k d (rspKind i)) (instrEffect k i d) := by
  unfold rspKind
  repeat' split
  · exact safe_kind_push _ _
  · exact safe_other _
  · exact safe_kind_pop _ _ ‹_›
  · exact safe_kind_call _ _ _
  · exact safe_kind_ret _ _
  · exact safe_kind_branch _ _ _ _
  · exact safe_kind_jmp _ _ _
  · exact safe_kind_subRsp _ _
  · exact safe_kind_addRsp _ _
  · exact safe_kind_accessSt _ _ _
  · exact safe_kind_keep _ _ _ rfl
  · exact safe_kind_accessLd _ _ _ ‹_›
  · exact safe_other _
  · exact safe_kind_keep _ _ _ ‹_›
  · exact safe_other _
  · exact safe_kind_accessCmp _ _ _
  · exact safe_kind_keep _ _ _ rfl
  · exact safe_kind_keep _ _ _ ‹_›
  · exact safe_other _
  · exact safe_other _

end Kinds

end KrakenRefinement.Lift
