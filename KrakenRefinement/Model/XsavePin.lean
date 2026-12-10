import KrakenRefinement.Model.Forms.Sse.Decode

/-!
# Round 4 stage S: the pinned control registers before and after (DESIGN §3.3)

Stage S changed two entries of the pinned `ctrs` (`userInitVal .ctrs`, `Statement/Defs.lean`):
CR4 (`ctrs[4]`) from `0x620` to `0x40620` (CR4.OSXSAVE, bit 18, set) and XCR0 (`ctrs[16]`) from
0 to `0x2E7`, the value `xgetbv` reads on the reference host. `ctrsR3` is the round-3 value and
`ctrs_pin_diff` the exact difference.

Of the model's `ctrs` readers (`test/hw/r4-S/ctrs_census.out`), two are on the paths of the
proved forms: `chk_exc_fn` (CR0.TS, CR0.EM, CR4.OSFXSR) and `alignment_checking_enabled_p`
(CR0.AM). Both give the same value or exception under the two pins (`chk_exc_fn_pin_agree`,
`alignment_checking_enabled_p_pin_agree`); this is why every per-form proof of rounds 1-3 carried
over unchanged. That no other reader is on a proved path (the x87 escapes and the inline checks
of `two_byte_opcode_execute` are not), and hence that the model step of every proved form is the
same under both pins, rests on the census (a regex scan) and on execution
(`test/hw/r4-S/PinCheck.lean`); it is not a theorem here. The model reads CR4.OSXSAVE only for
XSAVE-family opcodes and XCR0 never at a literal index, so its VEX/EVEX paths raise no #UD for
CR4.OSXSAVE = 0 or XCR0 (issue I-160; `chk_exc_legacy_run_r3`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model.XsavePin

/-- The round-3 pin of `ctrs`: CR0 = `0x80050033`, CR4 = `0x620` (OSXSAVE = 0), XCR0 = 0. -/
def ctrsR3 : Vector (BitVec 64) 17 :=
  #v[0x8005_0033, 0, 0, 0, 0x620, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The exact change of stage S: CR4 bit 18 set and XCR0 := `0x2E7`, every other entry kept. -/
theorem ctrs_pin_diff :
    userInitVal .ctrs = (ctrsR3.set 4 (ctrsR3[4] ||| 1 <<< 18)).set 16 0x2E7 := by decide

variable [SailChoice]

/-- `σ` with `ctrs` replaced by `c`. -/
def withCtrs (σ : XState) (c : Vector (BitVec 64) 17) : XState :=
  { σ with regs := σ.regs.insert .ctrs c }

/-- The value or exception of a run, without its final state. -/
def outcome {ε σ α : Type} : EStateM.Result ε σ α → Except ε α
  | .ok a _ => .ok a
  | .error e _ => .error e

theorem get?_withCtrs (σ : XState) (c : Vector (BitVec 64) 17) :
    (withCtrs σ c).regs.get? .ctrs = some c := by
  simp [withCtrs]

/-- `chk_exc_fn`, for every decode context, exception type, feature list and instruction, has the
same outcome under the round-3 and the current pin. -/
theorem chk_exc_fn_pin_agree (σ : XState) (ctx ty : String) (ff : List String) (pm : proc_mode)
    (pf : BitVec 52) (rex op modrm sib : BitVec 8) :
    outcome ((chk_exc_fn ctx ty ff pm pf rex op modrm sib).run (withCtrs σ ctrsR3)) =
      outcome ((chk_exc_fn ctx ty ff pm pf rex op modrm sib).run
        (withCtrs σ (userInitVal .ctrs))) := by
  have h0 : ctrsR3[0]! = (userInitVal .ctrs)[0]! := by decide
  have h4 : _get_cr4bits_osfxsr (Mk_cr4bits (Sail.BitVec.zeroExtend (loghead_bits 22
      ctrsR3[4]!) 33)) = _get_cr4bits_osfxsr (Mk_cr4bits (Sail.BitVec.zeroExtend (loghead_bits 22
      (userInitVal .ctrs)[4]!) 33)) := by decide
  simp only [chk_exc_fn]
  split
  · rfl
  · split
    · split <;> rfl
    · repeat' (first | rfl | split |
        simp only [run_bind, readReg_run (get?_withCtrs _ _), h0, h4])

/-- `alignment_checking_enabled_p` has the same outcome under the round-3 and the current pin. -/
theorem alignment_checking_enabled_p_pin_agree (σ : XState) :
    outcome ((alignment_checking_enabled_p ()).run (withCtrs σ ctrsR3)) =
      outcome ((alignment_checking_enabled_p ()).run (withCtrs σ (userInitVal .ctrs))) := by
  have h0 : ctrsR3[0]! = (userInitVal .ctrs)[0]! := by decide
  have hf : (withCtrs σ ctrsR3).regs.get? .rflags = σ.regs.get? .rflags := by
    simp [withCtrs, get?_insert_ne]
  have hf' : (withCtrs σ (userInitVal .ctrs)).regs.get? .rflags = σ.regs.get? .rflags := by
    simp [withCtrs, get?_insert_ne]
  have hv : (withCtrs σ ctrsR3).regs.get? .seg_visibles = σ.regs.get? .seg_visibles := by
    simp [withCtrs, get?_insert_ne]
  have hv' : (withCtrs σ (userInitVal .ctrs)).regs.get? .seg_visibles =
      σ.regs.get? .seg_visibles := by
    simp [withCtrs, get?_insert_ne]
  simp only [alignment_checking_enabled_p, run_bind, run_pure, readReg_run (get?_withCtrs _ _),
    h0, readReg_run' Register.rflags, readReg_run' Register.seg_visibles, hf, hf']
  cases σ.regs.get? .rflags <;> cases hs : σ.regs.get? .seg_visibles <;>
    simp [hv, hv', hs, outcome]

/-- The model's VEX/EVEX exception check passes with CR4.OSXSAVE = 0 and XCR0 = 0 (the round-3
pin): it consults neither (issue I-160). Every VEX and EVEX handler of the model calls
`chk_exc_fn ":LEGACY"` (`test/hw/r4-S/ctrs_census.out`). -/
theorem chk_exc_legacy_run_r3 {σ : XState} (hc : σ.regs.get? .ctrs = some ctrsR3) (ty : String)
    (hty : (ty == ":TYPE-VEX-GPR" || ty == ":TYPE-13") = false) (ff : List String)
    {pf : BitVec 52} (hlck : _get_prefixes_lck pf = 0) (rex op modrm sib : BitVec 8) :
    (chk_exc_fn ":LEGACY" ty ff .Mode_64bit pf rex op modrm sib).run σ = .ok () σ :=
  Sse.chk_exc_legacy_run_of_ctrs hc rfl (by decide) ty hty ff hlck rex op modrm sib

end KrakenRefinement.Model.XsavePin
