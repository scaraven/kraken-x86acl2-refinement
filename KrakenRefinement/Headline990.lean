import KrakenRefinement.Headline
import KrakenRefinement.Programs3a20.EncMemcpy
import KrakenRefinement.Programs3a20.EncMemset
import KrakenRefinement.Programs3a20.EncXmssVerify
import KrakenRefinement.Programs3a20.EncKeccakF
import KrakenRefinement.Programs3a20.EncUpdate
import KrakenRefinement.Programs3a20.EncFinalize
import KrakenRefinement.Programs3a20.Start
import KrakenRefinement.Programs3a20.Census

/-!
# The headline at leanVM PR #990's head 3a2085219b, on the ELF leanVM's own recipe links

`headline` (`Headline.lean`) holds for every host whose program is in `S_xmss` and which is
`Encodable`. This module discharges those two side conditions for the programs of leanVM PR
#990 at its head 3a2085219b (`vendor/leanxmss3a20`), laid out as in the ELF that leanVM's own
link recipe builds (`scripts/leanvm-elf.sh`: `link_xmss_elf` of `run/xmss-check.sh`, with
clang, llvm-objcopy and rust-lld; `vendor/leanxmss3a20/LeanXmss3a20Elf/`). That ELF, not one this
project links by its own recipe, is the one these theorems are about (Claim E). What stays
trusted is that `scripts/leanvm-elf.sh` runs leanVM's recipe (`doc/evidence/claimE.md`).

At this head xmss_verify (with wots_leaf and LayerSignature::read inlined) has two instructions
that the classifier `xmssB` (sound for `S_xmss`, not complete) does not accept, both of one form,
`movl $imm32, disp(%rsp)` (`MovMI32`); by inspection no `S_xmss` form is a 32-bit store of an
immediate, but that non-membership is not proved. So for a host that contains xmss_verify the
instruction set used is `S_xmss3a20 = S_xmss ∨ MovMI32`
(`Programs3a20/Set.lean`), whose refinement theorem `headline_990` comes from the same
reductions as `headline`; the five callees are in `S_xmss`, and their hosts use `headline` itself.

* `headline_990`: `RefinementFor Enc.enc S_xmss3a20`, for every host.
* `headline_990_verify`: `ProgIn` and `Encodable` discharged on `verifyHost`, the host shape of
  leanVM's `verify_correct`: xmss_verify, memcpy, memset, keccak_f, Hasher::update and
  Hasher::finalize at their ELF addresses, the GOT slots of the ELF.
* `headline_990_<p>Host`: the same for each function in its own host.
* `headline_990_start`: on six synthetic start states at the functions' entries on
  `verifyHost` (stack, GOT, argument buffers, `.rodata`), the remaining `R` premise is satisfiable.
  No run of any function is proved in this module; what is left here is `Eventually step1C`
  (leanVM proves `Eventually (step1 Host.exe Host.gotSlot)`; the gap is issue I-1, `Headline.lean`). Later
  stages close both: `headline_990_step1` and `headline_990_ret` (`Headline990/Step1.lean`) take
  Kraken's plain `step1` premise, and `compose/` (`doc/evidence/compose.md`) composes
  `headline_990_ret` with leanVM's `verify_correct` and callee contracts and proves model runs to
  the return from four of these start states (`memcpy_reached`, `memset_reached`,
  `keccakF_reached`, `verify_reached`).
* `headline_990_layout`: issue I-2 does not arise at this head: every instruction of xmss_verify
  and of `verifyHost` has at least one ELF byte (no `.align` is empty at its ELF address), so the
  layouts above give every instruction its ELF size.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Programs3a20

namespace KrakenRefinement

/-- Kraken's semantics refines the x86isa model on every program over `S_xmss3a20`. -/
theorem headline_990 : RefinementFor Enc.enc S_xmss3a20 := refinement_xmss3a20

/-- `headline_990` at one host whose program is in `S_xmss3a20` and which is `Encodable`. -/
theorem headline_990_at (H : Host) {hints : Nat → Enc.enc.Hint}
    (hp : ProgIn S_xmss3a20 (letI := H; Host.prog)) (he : @Encodable H Enc.enc hints) :
    letI := H
    ∀ [SailChoice] (s : MachineState) (σ : XState) (post : MachineState → Prop),
      R Enc.enc hints s σ → Eventually step1C post s →
      ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧
        SameDom s s' :=
  fun s σ post hR hev => @headline_990 H _ hints s σ post hp he hR hev

/-- xmss_verify with its five callees in one host at their ELF addresses, default hints. -/
theorem headline_990_verify :
    letI := verifyHost
    ∀ [SailChoice] (s : MachineState) (σ : XState) (post : MachineState → Prop),
      R Enc.enc (fun _ => {}) s σ → Eventually step1C post s →
      ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R Enc.enc (fun _ => {}) s' σ' ∧
        Frame s σ σ' ∧ SameDom s s' :=
  headline_990_at verifyHost verifyHost_progIn verify_encodable

/-- xmss_verify in its own host (covers a run up to its first call: Kraken has no step at the gap a
call to another function lands on). -/
theorem headline_990_xmssVerifyHost :
    letI := Programs3a20.xmssVerifyHost
    ∀ [SailChoice] (s : MachineState) (σ : XState) (post : MachineState → Prop),
      R Enc.enc (fun _ => {}) s σ → Eventually step1C post s →
      ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R Enc.enc (fun _ => {}) s' σ' ∧
        Frame s σ σ' ∧ SameDom s s' :=
  headline_990_at _ Programs3a20.xmssVerifyHost_progIn Programs3a20.xmssVerify_encodable

/-- memcpy in its own host (`headline`, `S_xmss`). -/
theorem headline_990_memcpyHost :
    letI := Programs3a20.memcpyHost
    ∀ [SailChoice] (s : MachineState) (σ : XState) (post : MachineState → Prop),
      R Enc.enc (fun _ => {}) s σ → Eventually step1C post s →
      ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R Enc.enc (fun _ => {}) s' σ' ∧
        Frame s σ σ' ∧ SameDom s s' :=
  headline_at _ Programs3a20.memcpyHost_progIn Programs3a20.memcpy_encodable

/-- memset in its own host (`headline`, `S_xmss`). -/
theorem headline_990_memsetHost :
    letI := Programs3a20.memsetHost
    ∀ [SailChoice] (s : MachineState) (σ : XState) (post : MachineState → Prop),
      R Enc.enc (fun _ => {}) s σ → Eventually step1C post s →
      ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R Enc.enc (fun _ => {}) s' σ' ∧
        Frame s σ σ' ∧ SameDom s s' :=
  headline_at _ Programs3a20.memsetHost_progIn Programs3a20.memset_encodable

/-- keccak_f in its own host (`headline`, `S_xmss`). -/
theorem headline_990_keccakFHost :
    letI := Programs3a20.keccakFHost
    ∀ [SailChoice] (s : MachineState) (σ : XState) (post : MachineState → Prop),
      R Enc.enc (fun _ => {}) s σ → Eventually step1C post s →
      ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R Enc.enc (fun _ => {}) s' σ' ∧
        Frame s σ σ' ∧ SameDom s s' :=
  headline_at _ Programs3a20.keccakFHost_progIn Programs3a20.keccakF_encodable

/-- Hasher::update in its own host (`headline`, `S_xmss`; up to its first call). -/
theorem headline_990_updateHost :
    letI := Programs3a20.updateHost
    ∀ [SailChoice] (s : MachineState) (σ : XState) (post : MachineState → Prop),
      R Enc.enc (fun _ => {}) s σ → Eventually step1C post s →
      ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R Enc.enc (fun _ => {}) s' σ' ∧
        Frame s σ σ' ∧ SameDom s s' :=
  headline_at _ Programs3a20.updateHost_progIn Programs3a20.update_encodable

/-- Hasher::finalize in its own host (`headline`, `S_xmss`; up to its first call). -/
theorem headline_990_finalizeHost :
    letI := Programs3a20.finalizeHost
    ∀ [SailChoice] (s : MachineState) (σ : XState) (post : MachineState → Prop),
      R Enc.enc (fun _ => {}) s σ → Eventually step1C post s →
      ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R Enc.enc (fun _ => {}) s' σ' ∧
        Frame s σ σ' ∧ SameDom s s' :=
  headline_at _ Programs3a20.finalizeHost_progIn Programs3a20.finalize_encodable

/-- On `verifyHost`, each of the six start states (`Programs3a20/Start.lean`: the function's
entry, a stack with a return address, the GOT words, argument buffers, `.rodata`) has an
`R`-partner, and `headline_990_verify` applies to it. The states are synthetic. -/
theorem headline_990_start [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := verifyHost
    ∀ s ∈ starts,
      (∃ σ, R Enc.enc (fun _ => {}) s σ) ∧
      ∀ (σ : XState) (post : MachineState → Prop),
        R Enc.enc (fun _ => {}) s σ → Eventually step1C post s →
        ∃ n σ' s', runN n σ = some σ' ∧ post s' ∧ R Enc.enc (fun _ => {}) s' σ' ∧
          Frame s σ σ' ∧ SameDom s s' :=
  fun s hs => ⟨start_R hne s hs, fun σ post => headline_990_verify s σ post⟩

/-- Issue I-2 does not arise at 3a2085219b on the leanVM-built ELF: every instruction of
xmss_verify's own host and of `verifyHost` has at least one ELF byte, xmss_verify's entry label
is at its ELF symbol in both, and the code sits in both host programs. -/
theorem headline_990_layout :
    Programs3a20.xmssVerifyFn.allPos = true ∧ verifyImage.allPos = true ∧
      Programs3a20.xmssVerifyFn.labels.label? Programs3a20.xmssVerifyFn.entry =
        some (.ofNat Programs3a20.xmssVerifyFn.start) ∧
      verifyImage.labels.label? Programs3a20.xmssVerifyFn.entry =
        some (.ofNat Programs3a20.xmssVerifyFn.start) ∧
      Programs3a20.xmssVerifyFn.code.IsInfixAt Programs3a20.xmssVerifyFn.prog 13 ∧
      Programs3a20.xmssVerifyFn.code.IsInfixAt verifyImage.prog 74 :=
  ⟨Programs3a20.xmssVerify_allPos, verify_allPos, Programs3a20.xmssVerify_entry,
    verify_entry _ (by simp [verifySet, fns]), Programs3a20.xmssVerify_code_infix,
    verify_xmssVerify_infix⟩

end KrakenRefinement
