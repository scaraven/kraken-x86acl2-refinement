# Issue 160 (I-160): the x86isa model raises no #UD for VEX/EVEX when CR4.OSXSAVE = 0 or XCR0 lacks the state

Status: FOUND BY READING AND EXECUTION (round 4 stage S). A model defect (a deviation of the
vendored model from the SDM), present in ACL2 x86isa itself at 7b6e9d0703; not a Kraken defect.
**Harmless for every proved statement** since stage S: the pinned state has CR4.OSXSAVE = 1 and
XCR0 = 0x2E7, where the SDM's condition is satisfied, so a model with the check would take the
same step. Not filed upstream (upstream reports wait, user decision).

## What the SDM says

Every VEX exception class of SDM Vol. 2A §2.8 (Types 1-8, 11, 12; e.g. Table 2-22, Type 5) lists
"#UD If XCR0[2:1] ≠ '11b'. If CR4.OSXSAVE[bit 18]=0."; every EVEX class (E1 ... E12NP) lists
"#UD If CR4.OSXSAVE[bit 18]=0. If ... State requirement, Table 2-39 not met", and Table 2-39
("OS XSAVE Enabling Requirements of Instruction Categories", §2.7.11.1) requires XCR0[7:0] =
111xx111b for EVEX (rev. 093; the text extract of `sdm.pdf` prints these tables as 1-39, 1-46).

## What the model does

`chk_exc_fn` (`vendor/x86isa/Out/DispatchMacros.lean:36`, ACL2 `chk-exc-fn` in
`machine/dispatch-macros.lisp`) checks CR0.TS, CR4.OSFXSR, CR0.EM, LOCK and the CPUID flags; it
reads no CR4.OSXSAVE and no XCR0, for any decode context. Moreover every call site in the VEX
and EVEX dispatchers passes the context `":LEGACY"` (`VexOpcodesDispatch.lean`: 126 calls,
`EvexOpcodesDispatch.lean`: 130; `test/hw/r4-S/ctrs_census.out`). The only reads of CR4.OSXSAVE
in the model are five XSAVE-family opcodes of `two_byte_opcode_execute` (0F 01, 0F AE), and
`ctrs[16]` (XCR0) is never read at a literal index (only by `mov from CRn`, with a computed
index). So the model executes `vmovdqu xmm0, xmm1` (`c5 fa 6f c1`) with CR4.OSXSAVE = 0 and
XCR0 = 0, where the CPU raises #UD.

## Counterexample

* Lean: `Model.XsavePin.chk_exc_legacy_run_r3` (`KrakenRefinement/Model/XsavePin.lean`): the
  model's exception check passes in any state whose `ctrs` is the round-3 pin (CR4 = 0x620,
  OSXSAVE = 0; XCR0 = 0), for every exception type except TYPE-VEX-GPR/TYPE-13 (which check only
  CPUID flags). This is the check every proved VEX form goes through (e.g. `VexA/Move.lean`).
* Execution: `test/hw/r4-S/PinCheck.lean` (run by `test/hw/r4-S/run.sh`) runs the model on 13
  VEX forms it executes (moves, `vpaddd`, BMI1/BMI2, `vzeroupper`) with CR4.OSXSAVE = 0 / XCR0 = 0,
  with XCR0 = 0x3 and with XCR0 = 0x7: in every case the model completes and reaches the same
  state as under the pinned CR4/XCR0 (`run.out`).
* Hardware: not observable, a Linux user process cannot clear CR4.OSXSAVE or XCR0 bits.

## Handling

None needed for the proofs: the pinned state enables the state the SDM requires, and the
statement (`UserMode64`) fixes it. The hand-written semantics (`Manual/Exec.lean` `faultM`) does
model the check (issue I-131, closed by stage S), so `xstepM` raises #UD on the 20 VEX/EVEX
cells it intercepts when CR4.OSXSAVE = 0 (`Manual.xstepM_osxsave0`), but not on the VEX forms
the model executes (it prefers the model's step). A fix belongs in ACL2 x86isa's `chk-exc-fn`
(a `:vex`/`:evex` branch reading CR4.OSXSAVE and XCR0, and the dispatchers passing the right
context); it would make an instance with another CR4/XCR0 provable.
