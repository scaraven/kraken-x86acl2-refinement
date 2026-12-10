# Issue 131 (I-131): the VEX/EVEX manual handlers omit the SDM's #UD for CR4.OSXSAVE = 0 / XCR0

Status: **CLOSED** (round 4 stage S, user decision 2026-12-10: option (c) of D-K, pin the state
Linux sets; see "Resolution" at the end). Was: OPEN, DECISION NEEDED (user). A deviation of the hand-written semantics (`Manual/`) from
the Intel SDM, and from task Design item 2 of stage U2 ("every fault the SDM lists for the form
must be modelled or the pattern must not be intercepted"). Found by the round-1 review of U2
(findings R1-1, R1-2-1). Not a Kraken defect and not a model defect: a choice in hand code.

## What the SDM says

Every VEX-encoded page of the stage cites an exception class of SDM Vol. 2 §2.5 (e.g. Type 5,
Table 2-22, for `vmovd`/`vmovq`; Type 7, Table 2-24, for `vpsrld` by an immediate), whose VEX
column lists **#UD if XCR0[2:1] != 11b or CR4.OSXSAVE[bit 18] = 0**; every EVEX page
cites an EVEX class of §2.8 (e.g. E1, Table 2-46, for `vmovdqa32`; E4, Table 2-51, for
`vpternlogd` and `vpsrld zmm`; rev. 093 numbering, Tables 2-44 and 2-49 in rev. 084), which lists #UD if CR4.OSXSAVE = 0 and if the EVEX state
requirement of §2.7 is not met (XCR0[2:1] = 11b and XCR0[7:5] = 111b: SSE, AVX, opmask,
ZMM_Hi256, Hi16_ZMM state).

For `vmovq xmm, xmm` (the `F3 0F 7E` / `66 0F D6` cell) the MOVQ page, as reproduced on
felixcloutier.com/x86/movq, lists only "Other Exceptions: See Table 23-8" (the MMX table); the
#UD for CR4.OSXSAVE = 0 / XCR0 on its VEX encodings comes from the general VEX rules of SDM Vol. 2
§2.5 and Vol. 1 §14.3 (an AVX instruction requires OSXSAVE = 1 and XCR0[2:1] = 11b), not from a
class table on that page. The Type 5 / Table 2-22 citation above is the MOVD/MOVQ page.

## What the model state and the statements fix

The state has both registers: CR4 is `ctrs[4]` (OSXSAVE is bit 18) and XCR0 is `ctrs[16]`
(`vendor/x86isa/Out/Defs.lean:344`, a 17-entry `ctrs`; `xcr0bits` at Defs.lean:160). The
vendored Lean names no entry of `ctrs`; the index is ACL2 x86isa's: `define-control-registers` in
`books/projects/x86isa/portcullis/sharp-dot-defuns.lisp` at 78cd95e binds `*CR0*` .. `*CR15*`
and then `*XCR0*` to `(increasing-list 0 1 17)`, so `*XCR0*` = 16.
`R`/`UserMode64` pins the literal `userInitVal` (`KrakenRefinement/Statement/Defs.lean:223-224`):
`ctrs[4] = 0x620` (PAE, OSFXSR, OSXMMEXCPT; **OSXSAVE = 0**) and `ctrs[16] = 0` (**XCR0 = 0**).
So in every state `headline_extM` speaks about, the SDM mandates #UD for each of the 20 VEX and
EVEX cells of `S_D`, while `faultM` (`KrakenRefinement/Manual/Exec.lean`) checks only CR0.TS,
(legacy only) CR0.EM and CR4.OSFXSR, and the CPUID flags, and the handler executes.
`osxsave_gap` (`KrakenRefinement/Manual/Sim/Common.lean`) pins this in Lean: bit 18 of
`userInitVal .ctrs[4]` is clear, `userInitVal .ctrs[16] = 0`, and `faultM` is `false` there for
every decoded instruction.

Cells that depend on the omission (20): VEX `vpsrld` xmm/ymm, `vmovq xmm, xmm`, `vmovd`/`vmovq`
xmm <- r32/r64, `vmovd`/`vmovq` r32/r64 <- xmm (7); EVEX `vmovdqu32`, `vmovdqa32`, `vprord`,
`vpternlogd` at 128/256/512 and `vpsrld zmm` (13). Cells that do not (6): the legacy SSE
`pshufb`, `palignr`, `pblendw`, `sha256rnds2`, `sha256msg1`, `sha256msg2` (Type 4: #UD on
CR4.OSFXSR = 0, which is set; no OSXSAVE condition).

This is decision D-K (a) (DESIGN §8: "the model's VEX path reads neither CR4.OSXSAVE nor XCR0;
the gap is documented"), which was taken for the vendored model's own VEX handlers. Stage U2
extends it, without a new decision, to hand-written code and to EVEX (XCR0 bits 1, 2, 5, 6, 7).

## Why the hardware comparison cannot see it

The CPU runs under Linux with CR4.OSXSAVE = 1 and XCR0 = 0x2E7 (measured with `xgetbv`; x87, SSE, AVX, opmask,
ZMM_Hi256, Hi16_ZMM, PKRU); user code cannot clear either. The hardware vectors (`test/hw/u2/`)
therefore compare the handlers with a CPU whose state differs from `buildσ`'s in exactly these
bits.

## Options (for the user)

(a) Accept: keep `faultM` as is, record the deviation (done: Exec.lean docstring, DESIGN §3.8
    and §4.1, EXTEND-3, this issue). The 20 cells are proved in states where a real CPU would
    raise #UD; the statement abstracts CR4.OSXSAVE and XCR0 for these cells (it does not assume
    an OS that enabled the state; DESIGN §3.8).
(b) D-K (b)/(c): model the check in `faultM` (`!cr4.getLsbD 18 || xcr0 &&& mask != mask` for
    `.vex`/`.evex`, reading `ctrs[16]`) and prove the 20 cells under a separate statement whose
    pin has OSXSAVE = 1 and XCR0 = 0xE7 (a new `UserMode64X` / `RX`; the existing `R` and every
    existing statement unchanged). Cost: a twin of `UserMode64`/`R`/`buildσ` with the two
    entries changed and the `*_user` lemmas re-proved for it; the per-form proofs use only
    `faultM_user`, so they carry over (estimate 1 day).
(c) Stop intercepting VEX/EVEX: drops the 20 cells from `S_D` (only the 6 legacy cells remain).

## Resolution (round 4 stage S)

The user chose to switch the fixed state to what Linux sets (a variant of option (b) without a
twin statement: the existing statements keep their form, only `userInitVal .ctrs` changes).

* `userInitVal .ctrs` (`KrakenRefinement/Statement/Defs.lean`): CR4 `0x620` -> `0x40620`
  (OSXSAVE set) and XCR0 `0` -> `0x2E7`, the value `xgetbv` (ECX = 0) returns on the reference
  host (`test/hw/r4-S/run.out`). `Model.XsavePin.ctrs_pin_diff` states the exact change.
* `faultM` (`KrakenRefinement/Manual/Exec.lean`) takes XCR0 as a fourth argument and raises #UD
  for VEX/EVEX when CR4.OSXSAVE = 0 or `xcr0 &&& xcr0Need d != xcr0Need d` (`xcr0Need`: `0x06`
  for VEX, from the Type 4/5/7 tables of SDM Vol. 2A §2.5 (bits 2:1; Table 2-39's bit 0 is
  architecturally 1); `0xE7` for EVEX, from the classes of §2.8 and Table 2-39 of §2.7.11.1;
  rev. 093).
* `faultM_user` (CR0 `0x80050033`, CR4 `0x40620`, XCR0 `0x2E7`) shows no form faults under the
  pin; `pinned_xsave_enabled` replaces `osxsave_gap`; `faultM_osxsave0`, `faultM_xcr0`,
  `execM_osxsave0`, `xstepM_osxsave0` and `vmovdqu32_xsave_faults` show the check is live,
  and `Manual.OldPin.headline_extM_e_old_pin` shows it on a concrete state (the EVEX witness's
  start state steps under the pin and has no `xstepM` step with the round-3 `ctrs`);
  `faultM_old_pin` shows that under the round-3 pin every VEX/EVEX cell would now fault and the
  legacy cells would not.
* Tested: `test/u2/ref/faults.py` (the fault table of the independent reference's README) agrees
  with `faultM` on all 131,584 points of a CR0/CR4/XCR0 grid; `test/hw/r4-S/PinCheck.lean`
  runs `xstepM` on 33 byte strings covering all 26 cells (both opcodes of `vmovq` xmm <- xmm, and
  the 6F and 7F encodings of the six EVEX move cells) under four CR4/XCR0 values, 200 states each:
  0 deviations from the SDM's expectation (`test/hw/r4-S/run.out`).

The model's own VEX/EVEX paths still omit the check: issue I-160.
