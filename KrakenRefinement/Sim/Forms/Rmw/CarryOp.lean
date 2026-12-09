import KrakenRefinement.Sim.Forms.Rmw.ImmMI
import KrakenRefinement.Model.Forms.AluCarry.Dispatch

/-!
# Stage S4: `adc`/`sbb` with a memory operand, Kraken side, encoder and opcode facts

`COp` is the carry twin of `BOp` (`adc`, `sbb`): `COp.res x y c` and `COp.kst x y c` are Kraken's
result and status of `op dst, src` with destination value `x`, source value `y` and carry-in `c`
(Kraken's `.adc`/`.sbb` arms: `adc` computes `src + dst + c`, `sbb` `dst - src - c`). Neither
reports an undefined flag, so Kraken's successor is unique.

* `cop_mr_all`, `cop_mi_all`: Kraken's step of `op [m], src` loads `w.bytes` bytes at
  `A = kA k regs b ix e`, then sets the status and stores the result at the same `A`
  (`memNextC`); `cop_rm_all`: `op r, [m]` loads and writes the register (`copNextR`).
* `enc_cop_mr`, `enc_cop_rm`, `enc_cop_mi`: the encoder emits `aluOp 2|3`, i.e. the E-G opcode
  `10`/`11`, `18`/`19`, the G-E opcode `12`/`13`, `1A`/`1B`, and the E-I opcodes `80`/`81`/`83`
  with `/2` or `/3`; the immediate forms are those of `add` (`MiOk .add`).
* `dispatch_ceg`, `dispatch_cge`, `gi_dispatch_memC`, `dispatch83_memC`: the model runs the
  E-G, G-E and E-I handlers with operation number `COp.n` (2 for `adc`, 6 for `sbb`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Narrow KrakenRefinement.Model.AluImm
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.Rmw

/-- The carry-consuming binary operations. -/
inductive COp | adc | sbb
  deriving DecidableEq, Repr

/-- The Kraken operation `op dst, src`. -/
def COp.mk {w : Width} : COp → RegOrMem w → Operand w → Operation w
  | .adc, d, s => .adc d s
  | .sbb, d, s => .sbb d s

/-- The model's operation number (`gpr_arith_logic_spec`). -/
def COp.n : COp → Nat | .adc => 2 | .sbb => 6

/-- The ALU-group `/digit` (`aluOp 2`, `aluOp 3`). -/
def COp.digit : COp → Nat | .adc => 2 | .sbb => 3

/-- Kraken's result from the destination value `x`, the source `y` and the carry-in `c`. -/
def COp.res {k : Nat} : COp → BitVec k → BitVec k → Bool → BitVec k
  | .adc, x, y, c => y + x + BitVec.ofNat k c.toNat
  | .sbb, x, y, c => x - y - BitVec.ofNat k c.toNat

/-- Kraken's status after the operation. -/
def COp.kst {k : Nat} : COp → BitVec k → BitVec k → Bool → StatusFlags
  | .adc, x, y, c => .from_result (y + x + BitVec.ofNat k c.toNat) {
      cf := (y + x + BitVec.ofNat k c.toNat).unsigned != y.unsigned + x.unsigned + (c.toNat : Int)
      af := ((y + x + BitVec.ofNat k c.toNat).take 4).unsigned !=
        (y.take 4).unsigned + (x.take 4).unsigned + (c.toNat : Int),
      of := (y + x + BitVec.ofNat k c.toNat).signed != y.signed + x.signed + (c.toNat : Int) }
  | .sbb, x, y, c => .from_result (x - y - BitVec.ofNat k c.toNat) {
      cf := (x - y - BitVec.ofNat k c.toNat).unsigned != x.unsigned - y.unsigned - (c.toNat : Int)
      af := ((x - y - BitVec.ofNat k c.toNat).take 4).unsigned !=
        (x.take 4).unsigned - (y.take 4).unsigned - (c.toNat : Int),
      of := (x - y - BitVec.ofNat k c.toNat).signed != x.signed - y.signed - (c.toNat : Int) }

/-- The E-G opcode (`op r/m, reg`): `10 11 18 19`. -/
def cegOpc (o : COp) (w : Width) : UInt8 :=
  UInt8.ofNat (o.digit * 8 + if w = .W8 then 0 else 1)

/-- The G-E opcode (`op reg, r/m`): `12 13 1A 1B`. -/
def cgeOpc (o : COp) (w : Width) : UInt8 :=
  UInt8.ofNat (o.digit * 8 + if w = .W8 then 2 else 3)

/-! ## Kraken -/

section Kraken
variable [Host]

/-- Kraken's continuation of `op [A], src` after loading `x`: status, store at the same `A`,
next directive. -/
def memNextC {w : Width} (k : Nat) (o : COp) (A : BitVec 64) (x y : BitVec w.bits) (c : Bool)
    (d : MachineData) : Effects :=
  { d with status := o.kst x y c }.store A (w := w) (o.res x y c) fun d' => .done ⟨d', nxt k⟩

/-- Kraken's successor of `op d, src` with source value `y`. -/
def copNextR {w : Width} (k : Nat) (o : COp) (d : Reg w) (y : BitVec w.bits)
    (dat : MachineData) : MachineState :=
  ⟨{ dat with
      status := o.kst (dat.regs.get d) y dat.status.cf
      regs := dat.regs.set d (o.res (dat.regs.get d) y dat.status.cf) }, nxt k⟩

theorem cop_mr_all (k : Nat) {w : Width} (o : COp) (b : Reg64) (ix : Option AddrIndex)
    (e : ConstExpr) (r : Reg w) (dat : MachineData) (P : MachineState → Prop)
    (h : (instrEffect k (.regular .W64 w (o.mk (.mem ⟨some (.reg b), ix, e⟩)
      (.regOrMem (.reg r)))) dat).All P) :
    ∃ bs, Mem.loadBytes dat.dmem (kA k dat.regs b ix e) w.bytes = some bs ∧
      (memNextC k o (kA k dat.regs b ix e) (BitVec.ofInt w.bits (Int.ofBytes bs))
        (dat.regs.get r) dat.status.cf dat).All P := by
  cases o
  all_goals
    replace h := instrEffect_op h
    simp only [Operation.interp, COp.mk, Operand.interp, RegOrMem.interp] at h
    obtain ⟨bs, hl, h⟩ := loadW_all h
    exact ⟨bs, hl, h⟩

/-- The converse of `cop_mr_all`: Kraken's step of `op [m], r` from the loaded bytes. -/
theorem cop_mr_intro (k : Nat) {w : Width} (o : COp) (b : Reg64) (ix : Option AddrIndex)
    (e : ConstExpr) (r : Reg w) (dat : MachineData) (P : MachineState → Prop) {bs : List UInt8}
    (hl : Mem.loadBytes dat.dmem (kA k dat.regs b ix e) w.bytes = some bs)
    (h : (memNextC k o (kA k dat.regs b ix e) (BitVec.ofInt w.bits (Int.ofBytes bs))
        (dat.regs.get r) dat.status.cf dat).All P) :
    (instrEffect k (.regular .W64 w (o.mk (.mem ⟨some (.reg b), ix, e⟩)
      (.regOrMem (.reg r)))) dat).All P := by
  cases o
  all_goals
    apply instrEffect_op_intro
    simp only [Operation.interp, COp.mk, Operand.interp, RegOrMem.interp]
    exact loadW_intro hl h

theorem cop_mi_all (k : Nat) {w : Width} (o : COp) (b : Reg64) (ix : Option AddrIndex)
    (e c : ConstExpr) (dat : MachineData) (P : MachineState → Prop)
    (h : (instrEffect k (.regular .W64 w (o.mk (.mem ⟨some (.reg b), ix, e⟩) (.imm c))) dat).All
      P) :
    ∃ bs, Mem.loadBytes dat.dmem (kA k dat.regs b ix e) w.bytes = some bs ∧
      (memNextC k o (kA k dat.regs b ix e) (BitVec.ofInt w.bits (Int.ofBytes bs))
        (immW k w c) dat.status.cf dat).All P := by
  cases o
  all_goals
    replace h := instrEffect_op h
    simp only [Operation.interp, COp.mk, Operand.interp, RegOrMem.interp] at h
    obtain ⟨bs, hl, h⟩ := loadW_all h
    exact ⟨bs, hl, h⟩

theorem cop_rm_all (k : Nat) {w : Width} (o : COp) (d : Reg w) (b : Reg64)
    (ix : Option AddrIndex) (e : ConstExpr) (dat : MachineData) (P : MachineState → Prop)
    (h : (instrEffect k (.regular .W64 w (o.mk (.reg d) (.regOrMem (.mem ⟨some (.reg b), ix, e⟩))))
      dat).All P) :
    ∃ bs, Mem.loadBytes dat.dmem (kA k dat.regs b ix e) w.bytes = some bs ∧
      P (copNextR k o d (BitVec.ofInt w.bits (Int.ofBytes bs)) dat) := by
  cases o
  all_goals
    replace h := instrEffect_op h
    simp only [Operation.interp, COp.mk, Operand.interp, RegOrMem.interp] at h
    obtain ⟨bs, hl, h⟩ := loadW_all h
    exact ⟨bs, hl, h⟩

end Kraken

/-! ## Encoder -/

theorem enc_cop_mr {L : Labels} {a : Int64} {h : Enc.Hint} (o : COp) (w : Width) (b : Reg64)
    (ix : Option AddrIndex) (e : ConstExpr) (r : Reg w) :
    Enc.encodeAt L a h (.regular .W64 w (o.mk (.mem ⟨some (.reg b), ix, e⟩) (.regOrMem (.reg r)))) =
      (Enc.memMod .W64 h.disp ⟨some (.reg b), ix, e⟩ >>= fun m =>
        Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.regCode r) m [cegOpc o w] [[]]) >>=
        Enc.firstFit L a := by
  cases o <;> cases w <;>
    simp [Enc.encodeAt, Enc.operationForms, COp.mk, Enc.aluOp, Enc.opsz, Enc.byteOr, cegOpc,
      COp.digit]

theorem enc_cop_rm {L : Labels} {a : Int64} {h : Enc.Hint} (o : COp) (w : Width) (r : Reg w)
    (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr) :
    Enc.encodeAt L a h (.regular .W64 w (o.mk (.reg r) (.regOrMem (.mem ⟨some (.reg b), ix, e⟩)))) =
      (Enc.memMod .W64 h.disp ⟨some (.reg b), ix, e⟩ >>= fun m =>
        Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.regCode r) m [cgeOpc o w] [[]]) >>=
        Enc.firstFit L a := by
  cases o <;> cases w <;>
    simp [Enc.encodeAt, Enc.operationForms, COp.mk, Enc.aluOp, Enc.opsz, Enc.byteOr, cgeOpc,
      COp.digit]

/-- The candidate lists of `op [m], imm` after the operand's `Mod` (`aluOp`'s immediate arm). -/
def miGC (o : COp) (w : Width) (ch : Enc.Choice) (m : Enc.Mod) (c : ConstExpr) :
    Option (List (List Enc.Piece)) :=
  if w = .W8 then
    Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.digit o.digit) m [giOpc .add w]
      [[Enc.immFull w c]]
  else do
    let s ← Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.digit o.digit) m [0x83]
      [[Enc.immS8 w c]]
    let l ← Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.digit o.digit) m [0x81]
      [[Enc.immFull w c]]
    Enc.immChoice ch (some s) (some l)

theorem forms_miC {L : Labels} {a : Int64} {h : Enc.Hint} (o : COp) (w : Width) (b : Reg64)
    (ix : Option AddrIndex) (e c : ConstExpr) :
    Enc.encodeAt L a h (.regular .W64 w (o.mk (.mem ⟨some (.reg b), ix, e⟩) (.imm c))) =
      (Enc.memMod .W64 h.disp ⟨some (.reg b), ix, e⟩ >>= fun m => miGC o w h.imm m c) >>=
        Enc.firstFit L a := by
  cases o <;> cases w <;>
    simp [Enc.encodeAt, Enc.operationForms, COp.mk, Enc.aluOp, Enc.opsz,
      Enc.rmMod, miGC, giOpc, COp.digit]

/-- The two immediate forms, as candidate lists. -/
theorem enc_cop_mi_ff {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} (o : COp) (w : Width)
    (b : Reg64) (ix : Option AddrIndex) (e c : ConstExpr) {bs : List UInt8}
    (he : Enc.encode L a n h (.regular .W64 w (o.mk (.mem ⟨some (.reg b), ix, e⟩) (.imm c))) =
      some bs) :
    n = bs.length ∧ ∃ opc tl,
      ((opc = giOpc .add w ∧ tl = Enc.immFull w c) ∨
        (w ≠ .W8 ∧ opc = 0x83 ∧ tl = Enc.immS8 w c)) ∧
      (Enc.memMod .W64 h.disp ⟨some (.reg b), ix, e⟩ >>= fun m =>
        Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.digit o.digit) m [opc] [[tl]]) >>=
          Enc.firstFit L a = some bs := by
  simp only [Enc.encode, forms_miC] at he
  split at he
  · rename_i bs' hE
    split at he
    · rename_i hl
      cases he
      refine ⟨hl.symm, ?_⟩
      cases hm : Enc.memMod .W64 h.disp ⟨some (.reg b), ix, e⟩ with
      | none => simp [hm] at hE
      | some m =>
        simp only [hm, Option.bind_eq_bind, Option.bind_some] at hE ⊢
        unfold miGC at hE
        split at hE
        · exact ⟨_, _, .inl ⟨rfl, rfl⟩, hE⟩
        · rename_i hw
          cases hs : Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.digit o.digit) m [0x83]
            [[Enc.immS8 w c]] with
          | none => simp [hs] at hE
          | some sl =>
            cases hl : Enc.withModRM (Enc.opsz w).1 (Enc.opsz w).2 (Enc.digit o.digit) m [0x81]
              [[Enc.immFull w c]] with
            | none => simp [hs, hl] at hE
            | some ll =>
              simp only [hs, hl, Option.bind_eq_bind, Option.bind_some] at hE
              have hg : giOpc .add w = 0x81 := by simp [giOpc, hw]
              cases hch : h.imm <;> rw [hch] at hE <;>
                simp only [Enc.immChoice, Option.bind_some] at hE
              · rw [firstFit_append] at hE
                simp only [Option.getD_some] at hE
                cases hfs : Enc.firstFit L a sl with
                | some x =>
                  rw [hfs] at hE
                  exact ⟨_, _, .inr ⟨hw, rfl, rfl⟩, by simpa [hs] using hfs.trans hE⟩
                | none =>
                  rw [hfs, Option.none_or] at hE
                  exact ⟨0x81, _, .inl ⟨hg.symm, rfl⟩, by simpa [hl] using hE⟩
              · exact ⟨_, _, .inr ⟨hw, rfl, rfl⟩, by simpa [hs] using hE⟩
              · exact ⟨0x81, _, .inl ⟨hg.symm, rfl⟩, by simpa [hl] using hE⟩
    · cases he
  · cases he

/-! ## Opcode facts and dispatch -/

theorem cegOpc_facts (o : COp) (w : Width) :
    OpFacts (cegOpc o w) ∧ ByteFlag (cegOpc o w) w := by
  cases w <;> cases o <;>
    exact ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by unfold ByteFlag; decide⟩

theorem cgeOpc_facts (o : COp) (w : Width) :
    OpFacts (cgeOpc o w) ∧ ByteFlag (cgeOpc o w) w := by
  cases w <;> cases o <;>
    exact ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by unfold ByteFlag; decide⟩

variable [SailChoice]

set_option maxRecDepth 4000 in
theorem dispatch_ceg (o : COp) (w : Width) (sr tr pf rex modrm sib)
    (hlck : _get_prefixes_lck pf = 0) :
    one_byte_opcode_execute .Mode_64bit sr tr pf rex (cegOpc o w).toBitVec modrm sib =
      x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g o.n .Mode_64bit sr tr pf rex
        (cegOpc o w).toBitVec modrm sib := by
  cases o <;> cases w <;>
  · show (do if _ then x86_fault "(:UD)" else pure (); _) = _
    simp [hlck, COp.n]

set_option maxRecDepth 4000 in
theorem dispatch_cge (o : COp) (w : Width) (sr tr pf rex modrm sib)
    (hlck : _get_prefixes_lck pf = 0) :
    one_byte_opcode_execute .Mode_64bit sr tr pf rex (cgeOpc o w).toBitVec modrm sib =
      x86_add_adc_sub_sbb_or_and_xor_cmp_g_e o.n .Mode_64bit sr tr pf rex
        (cgeOpc o w).toBitVec modrm sib := by
  cases o <;> cases w <;>
  · show (do if _ then x86_fault "(:UD)" else pure (); _) = _
    simp [hlck, COp.n]

theorem gi_dispatch_memC (o : COp) (w : Width) (pf : BitVec 52) (rex modrm sib : BitVec 8)
    (hlck : _get_prefixes_lck pf = 0) (hreg : _get_modr_m_reg modrm = BitVec.ofNat 3 o.digit)
    (sr tr : BitVec 48) :
    one_byte_opcode_execute .Mode_64bit sr tr pf rex (giOpc .add w).toBitVec modrm sib =
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i o.n .Mode_64bit sr tr pf rex
        (giOpc .add w).toBitVec modrm sib := by
  cases w
  · rw [show (giOpc .add .W8).toBitVec = 0x80#8 from rfl, dispatch_80_raw,
      grp1Chain_eq _ _ _ _ _ _ _ _ hlck, hreg]
    cases o <;> rfl
  all_goals
    rw [show (giOpc .add _).toBitVec = 0x81#8 from rfl, dispatch_81_raw,
      grp1Chain_eq _ _ _ _ _ _ _ _ hlck, hreg]
    cases o <;> rfl

set_option maxRecDepth 4000 in
theorem dispatch83_memC (o : COp) (pf : BitVec 52) (rex modrm sib : BitVec 8)
    (hlck : _get_prefixes_lck pf = 0) (hreg : _get_modr_m_reg modrm = BitVec.ofNat 3 o.digit)
    (sr tr : BitVec 48) :
    one_byte_opcode_execute .Mode_64bit sr tr pf rex (0x83 : UInt8).toBitVec modrm sib =
      x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i o.n .Mode_64bit sr tr pf rex
        (0x83 : UInt8).toBitVec modrm sib := by
  rw [show (0x83 : UInt8).toBitVec = 0x83#8 from rfl, dispatch_83_raw,
    grp1Chain_eq _ _ _ _ _ _ _ _ hlck, hreg]
  cases o <;> rfl

end KrakenRefinement.Sim.Rmw
