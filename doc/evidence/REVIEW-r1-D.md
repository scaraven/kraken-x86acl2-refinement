# REVIEW r1-D: feasibility, engineering plan, risks (DESIGN.md §5-§7 and cost implications)

Reviewer D, round 1. Read-only, except for probe files in `<run>/probe-D/` (A.lean, A2.lean, B.lean, C.lean).
Every probe ran against the built v4.29.0 model in `/home/devops/riscv-fuzz/sail-x86-from-acl2/lean`
with `timeout`, and C under `ulimit -v 60000000`.

## Probe evidence (summary)

| Probe | What | Result |
|---|---|---|
| B | Term size of the definitions a step unfolds (`Expr.sizeWithoutSharing`) | `x86_fetch_decode_execute` 4,373 nodes; **`one_byte_opcode_execute` 381,796 nodes, depth 255** (a linear chain of `if eq_bits_nat opcode k`); `x86_add_xadd_…_e_g` 1,902; `rb` 2,268; `get_prefixes_fuel` 303 (a well-founded `WellFounded.fix` wrapper, `termination_by fuel.toNat`, `GetPrefixes.lean:38-121`) |
| A | `decide +kernel` of a fully concrete run: `setup [48 01 d8]; x86_fetch_decode_execute; rgfi 0` = 5 | **Did not finish: >145 s and 76 GB RSS when I killed it** (`ps`: `lean … A.lean` etimes 145, rss 76354768 kB) |
| A2 | The same run by compiled `#eval` | `5` in 1.0 s wall, file included |
| C1 | Opcode-dispatch lemma `one_byte_opcode_execute … 0x01#8 modrm sib = …` with modrm, sib and prefixes symbolic, by `rw [one_byte_opcode_execute]; simp only [eq_bits_nat]; rfl` | Proved, but **simp took 58.2 s**, plus 1.9 s pre-definitions and 2.1 s type checking, and it **needs `maxRecDepth` raised** (it fails at the default with "maximum recursion depth has been reached") |
| C2 | The same for opcode 0x8B (`mov r64, r/m64`) | **simp took 54.7 s** and needs the same `maxRecDepth` raise |
| C3 | `(rgfi 0).run σ = .ok v σ` from `σ.regs.get? rax = some v`, symbolic σ | One `simp` call gets to a residual `match assert true "…" σ with …`; it needs an `assert` lemma. The register map's `get?` itself rewrote fine |

```json
{
  "clean": false,
  "summary": "Reviewed DESIGN.md §5-§7 and the cost of decisions elsewhere, against the generated model, with timed probes. The plan's shape (decode lemmas, per-family lemmas, lockstep testing before proofs) is sound, but it underestimates and leaves unmeasured the proof and kernel costs. Its testing and satisfiability plans are under-specified in ways that would let vacuity or wasted proof effort through. The risk list is mis-ranked and misses toolchain/regeneration churn and kernel-check cost.",
  "claims_checked": [
    {"claim": "§6.3: decode lemmas per opcode family; 'case-split on the 16 registers'", "verdict": "partly holds", "how": "Probe C: a dispatch lemma with symbolic modrm closes, but costs ~55-58 s simp per opcode and needs a raised maxRecDepth. A 16-way (or 256-way, for two registers) case split multiplies that cost and is unnecessary (see D-2)."},
    {"claim": "§5.1 steps 4-5: byte check and R satisfiable 'by decide'", "verdict": "unverified, likely infeasible as written", "how": "Probe A: the kernel cannot even evaluate one concrete model step (>145 s, 76 GB). R and the byte check do not run the model, but they do evaluate ExtHashMap/ExtDHashMap lookups and the quadratic `addrOf` over a 4,718-line program in the kernel. Nothing has been measured."},
    {"claim": "§6.4 M4: refinement from step_sim is 'cheap'", "verdict": "holds", "how": "Eventually (Kraken/OmniSemantics.lean:13-21) is inductive with constructor step (mid_p, trans initial mid_p, ∀ mid, mid_p mid → …). Induction with Q := mid_p and IH at s' works, and runN composes. Cheap, but only once step_sim holds for all of Supported (D-6)."},
    {"claim": "§4.1 E1 / D3: univChoice one-line edit", "verdict": "drift with the actual M1 work", "how": "kraken-refinement/scripts/postprocess_model.py T2 already makes SailM generic through `@[nospecialize] class SailChoice` + `variable [SailChoice]` in every module, the settled decision. Q2 and §4.1's E1 row describe a design that is no longer the one being built."},
    {"claim": "§1.2: 83 modules", "verdict": "minor drift", "how": "postprocess_model.py asserts len(files) == 76 (Out/*.lean). 83 presumably counted something else."},
    {"claim": "R1 is the top risk, PENDING TOOLCHAIN", "verdict": "mostly resolved", "how": "kraken-refinement/lakefile.toml already requires kevaundray/kraken@6930e39c and lean-toolchain = v4.36.0; vendor/x86isa has been ported (PROVENANCE)."}
  ],
  "findings": [
    {
      "id": "D-1",
      "severity": "important",
      "kind": "spec",
      "location": "DESIGN.md §6.3, §7 R2, §6.4 M5",
      "claim": "R2: 'Possibly the dominant cost. Mitigation §6.3. Measure on M5 before committing to M6.'",
      "issue": "The plan has no cost model and no go/no-go criterion. The probes already give the first numbers. Dispatch alone costs ~55-58 s of simp per opcode (C1, C2), about 1 CPU-hour for ~60 corpus opcodes before any fetch or semantics work, and it needs a raised maxRecDepth, which the project rules count as a symptom. The rest of one step, all through monadic code, is: get_prefixes_fuel, well-founded over Int fuel, unfolded per prefix byte only by equation lemmas; add_to_iptr after every fetched byte (Int arithmetic plus canonical_address_p on a symbolic rip); rme08 per byte, whose nested `(← do readReg seg_hidden_attrs …)` the do-notation lifts so it runs unconditionally; rb's IntRange.forIn'.loop, again well-founded; read_gpr's match on a symbolic Nat index; write_user_rflags with 6 read/write pairs on rflags; write_iptr. Then come R and Frame re-establishment over ExtDHashMap with about 40 Register constructors.",
      "evidence": "probe-D/B.lean output (one_byte_opcode_execute 381,796 nodes, depth 255); probe-D/C.lean: 'simp took 58.2s', 'simp took 54.7s'; GetPrefixes.lean:38-121 termination_by; Sail/IntRange.lean forIn' loop termination_by; TopLevelMemory.lean:41-52; RegisterReadersAndWriters.lean:362-374.",
      "suggested_fix": "Add §6.3a 'Cost model and pilot'. Make M5 a measured pilot: `add r64,r64`, `mov r64,[base+disp]`, `mov [base+disp],r64`, `jcc rel32`, `call`/`ret`. Record CPU-s, peak RSS and proof lines per lemma layer (fetch, dispatch, operand, semantics, R/Frame). Set explicit go/no-go thresholds, e.g. under 2 min CPU and 8 GB per form, and at most a fixed number of hand lines per new form. Do this before M6 and before freezing Supported. Reason: the user should not commit to a 100+-form campaign on an unmeasured cost."
    },
    {
      "id": "D-2",
      "severity": "important",
      "kind": "defect",
      "location": "DESIGN.md §6.3 bullet 1",
      "claim": "'The bytes are concrete up to register fields; case-split on the 16 registers.'",
      "issue": "Case-splitting registers is the most expensive way to handle them. A two-register form such as `add r/m64, r64` would split 256 ways, and each case re-runs fetch, dispatch and semantics. The model computes register indices arithmetically: reg_index reg rex_byte, then rgfi (toNatInt …), then read_gpr (Nat match). One finite lemma, `rgfi (toNatInt (reg_index r rex b)) = readReg (gpr (regOf rex r))`, proved once over Fin 16, removes the split from every instruction.",
      "evidence": "ArithAndLogic.lean:56 rgfi_size (… (reg_index reg rex_byte 0b10#2)); Registers.lean:34-50 read_gpr match; Registers.lean:54-56 rgfi.",
      "suggested_fix": "Proof strategy: (1) decode lemmas keep ModRM.reg/rm, REX.R/B and SIB fields as symbolic BitVec 3/1 and express bytes as `0xC0 ||| r<<<3 ||| m`; (2) state register-access lemmas once, over symbolic indices; (3) case-split only where the model really branches (mod=11 vs memory, operand size)."
    },
    {
      "id": "D-3",
      "severity": "important",
      "kind": "spec",
      "location": "DESIGN.md §6.3 (whole), §4.1",
      "claim": "",
      "issue": "The doc gives no layering that shields proofs from churn in the model's term shape. Every per-family lemma unfolds generated do-code directly. A regenerated model (translator fix, ACL2 bump, a T1-T4-style port edit) or a toolchain bump changes the elaborated terms and breaks every proof. Evidence that this is real: the v4.36 port already had to switch Out.Logging to the legacy do elaborator, and v4.36 parses `(← do …)` differently (postprocess_model.py T4). The doc also never says which proof technique is cheapest. Reflection is not available: probe A shows the kernel cannot evaluate a model step, and well-founded recursion (get_prefixes_fuel, IntRange loops) blocks kernel reduction. bv_decide is banned.",
      "evidence": "scripts/postprocess_model.py docstring T4 (exponential do elaboration in v4.36; legacy-do workaround; 18 modules use `(← do …)`); probe A.",
      "suggested_fix": "Prescribe two layers. (a) Model bridge: for each encoding form F, `x86_fetch_decode_execute` run on σ with `FetchAt σ rip (bytes F fields)` ∧ UserMode64 σ equals `.ok (F.clean fields σ)` (or `.error`), where `F.clean` is a small hand-written function over a few register reads and writes and `writeMem`. Prove it by controlled symbolic execution with a dedicated `@[x86_simp]` set: EStateM bind/run lemmas, readReg/writeReg over ExtDHashMap insert, an `assert true` lemma, and equation lemmas for get_prefixes_fuel and IntRange.forIn'.loop. Add generic, once-proved loop lemmas `rb n addr = ok (bytesLE …)` and `wb n …` by induction on n, not unrolled per width. (b) Kraken bridge: Kraken's step for F agrees with `F.clean` through R, which is pure BitVec reasoning. Only (a) is regenerated when the model changes, and only (b) when Kraken changes. Put the dispatch lemmas in their own modules, generated by a script, one per opcode."
    },
    {
      "id": "D-4",
      "severity": "important",
      "kind": "performance",
      "location": "DESIGN.md §5.1 steps 3-5, §4.4 'Data check', §6.5 'guard theorem'",
      "claim": "'check R by decide'; 'a second decide-able check over the image'",
      "issue": "Nothing in the doc measures the kernel cost of the per-binary checks, and several ingredients are known-bad in kernel evaluation. Std.ExtHashMap/ExtDHashMap (quotients over hashed arrays) carry tens of thousands of code bytes plus stack and rodata. Executable.addrOf n is `start + Σ sizes before n` (Layout.lean:173-174), so evaluating it for each of about 5k instructions is quadratic. Running the encoder over a 4,718-line program in the kernel adds more. Probe A is the warning sign: one concrete model step did not finish in 145 s / 76 GB. A guard theorem that fails to build or runs out of memory leaves the non-vacuity rule unmet.",
      "evidence": "probe A; signatures-x86_64.s is 4,718 lines; Kraken/Layout.lean:173-174.",
      "suggested_fix": "Specify: (1) checks run over List/Array-backed images with a lemma connecting them to the ExtHashMap view, keeping hashing out of the kernel; (2) the address prefix sums are built once, with one lemma `prefixSums[k] = addrOf k` ('index once, prove equal to the scan'); (3) `Encodable`/`Supported` are Bool functions with soundness lemmas, decided once per program as one conjunction, since the kernel caches nothing across `decide` calls; (4) a timing budget for the guard modules, measured on the XMSS program in M2, not M7."
    },
    {
      "id": "D-5",
      "severity": "important",
      "kind": "test-gap",
      "location": "DESIGN.md §5.1 step 6, §6.4 M3",
      "claim": "'run Kraken step by step (concrete undefined choices) and runN on the model; check R and Frame after each Kraken step, with several oracles'",
      "issue": "As specified, the lockstep test either produces false alarms or is not implementable. (a) step1 is a Prop (Effects.All), and Executable.eval resolves `undefined` from a register hash (Semantics.lean:1101-1118). If Kraken picks its undefined values and the model's oracle picks its own independently, R fails on every undefined flag (e.g. AF after AND) although the theorem holds, because Kraken's ∀ v includes the model's value. The test must resolve each Kraken `undefined` to the value the model produced, or compare modulo Kraken's undefined positions. (b) The doc gives no instruction budget or coverage measure. xmss_verify runs far more instructions than can be stepped exhaustively. (c) Nothing says the test runs compiled (`#eval`/exe, 1 s in probe A2) rather than in the kernel, which is infeasible (probe A).",
      "evidence": "OmniSemantics.lean:80-93 Effects.All undefined = ∀ v; probe A vs A2.",
      "suggested_fix": "Specify the harness. A Kraken Effects-tree walker resolves `undefined k` by search: enumerate Bool, and for words take the value from the model's σ' at the corresponding location; it reports 'no v works' as a soundness bug. It runs compiled. Coverage is per (encoding form × operand size × flag-relevant input class), with a minimum count per form, plus the full XMSS KAT run (or a bounded prefix with a stated length). Add a mutation self-test: flip one Kraken flag rule in a copy and check that lockstep catches it."
    },
    {
      "id": "D-6",
      "severity": "important",
      "kind": "spec",
      "location": "DESIGN.md §2.3 'Supported is defined once, as the target intersection, and frozen', §6.4 M0",
      "claim": "'Partial progress is theorem step_sim_family (F) … assembled at the end.'",
      "issue": "Two plan problems. (1) With Supported frozen as the full target set, `refinement` and every end-to-end/guard theorem are unprovable until the last family lands (M6). No program-level result exists before then, and if one form proves impractical (D-1), the frozen statement can never be proved. (2) M0 freezes the statements before M3 (lockstep) and M5 (pilot) have exercised them. Frame, the exact UserMode64 pin and the code clause are exactly the parts a pilot is likely to force changes in, and the rules make every later change a visible exception.",
      "evidence": "§2.3, §6.4 ordering M0 → M5.",
      "suggested_fix": "Freeze a parametric statement: `StepSimFor (S : Instr → Prop) := ∀ p, (∀ i ∈ p, S i) → …`, `refinement_of : StepSimFor S → RefinementFor S`, with `Supported` as the frozen target S. Program-level results then use the S proved so far, and if a form is dropped the frozen statement does not change; only S shrinks, recorded. Move the freeze to after M3 and the M5 pilot: M0 lands Statement/ as a draft, and the freeze happens after the pilot."
    },
    {
      "id": "D-7",
      "severity": "important",
      "kind": "spec",
      "location": "DESIGN.md §5.1, §5.2",
      "claim": "'R satisfiable: build s from leanVM's witness …, σ := toX s, check R by decide.'",
      "issue": "Step 5 is close to a tautology: toX is built to satisfy R, so it re-proves R_total at one point. The vacuity the user cares about is whether the hypotheses can hold together with leanVM's actual theorem hypotheses for the real program. The theorem needs Supported p ∧ Encodable p hints at the real ELF layout, and ∃ s σ, leanVM_pre s ∧ Host/Placed facts ∧ R p hints s σ. For the end-to-end claim it also needs R (project σ0) σ0 for the loaded image σ0. CodeDisjoint against the stack/rodata domain of leanVM's precondition, canonical dmem, and one-past-end canonicity are the clauses most likely to fail there. §5 lists none of these as a deliverable, and every result is PENDING.",
      "evidence": "§5.1 steps 5 and 7; §3.8 'R_of_project (sketch only, M7)'.",
      "suggested_fix": "Name three guard theorems per corpus program, each a deliverable with a milestone: G1 `Supported p ∧ Encodable p hints` (M2); G2 `∃ s σ, XmssPre s ∧ R p hints s σ` using leanVM's own precondition and Host instance (M2/M3); G3 `R (project σ0) σ0` for the loaded ELF image (M7, but prototype on a small Kraken example in M2). Mark §5 as the gate for freezing."
    },
    {
      "id": "D-8",
      "severity": "important",
      "kind": "process",
      "location": "DESIGN.md §7",
      "claim": "Risks ranked R1..R10",
      "issue": "The ranking is wrong, and risks are missing. R1 is largely settled: kraken-refinement already pins the fork on v4.36.0, so the residual risk is the fork moving. R2 (proof cost) should be first. Missing: (a) model regeneration or toolchain churn invalidating proofs (T4 evidence, D-3); (b) the kevaundray fork being a personal, moving rev, with leanVM bumping it, upstream merging differently, or the fork being force-pushed; (c) kernel cost of the per-binary checks (D-4); (d) the lockstep harness producing false alarms on undefined values (D-5); (e) freeze before pilot (D-6); (f) ExtDHashMap dependent `get?` reasoning, with casts on `RegisterType r` and `assert`/`Unreachable` residues (probe C3), which every step pays; (g) Frame's proof cost for the memory footprint of `rep`/stores; (h) no effort or schedule estimate anywhere; (i) the model build itself (112k lines, 40,840-line EvexOpcodesDispatch.lean) on the critical path of every module, with no build time or peak RSS recorded.",
      "evidence": "lakefile.toml rev 6930e39c, lean-toolchain v4.36.0; postprocess_model.py T4; wc -l Out/EvexOpcodesDispatch.lean = 40840.",
      "suggested_fix": "Re-rank: R2 proof cost, then the new 'churn' risk, then R3 slice, D-4 kernel checks, R5, R4, D-5, R1-residual (fork drift), R6-R10. Give each a trigger, an owner milestone and a mitigation."
    },
    {
      "id": "D-9",
      "severity": "important",
      "kind": "claim-not-in-code",
      "location": "DESIGN.md §4.1 E1 row and 'E1 in detail'; §7 Q2; DEFENCE D3",
      "claim": "'univChoice (one-line edit of SailM) instead of making SailM generic … Rejected: generic c'",
      "issue": "The M1 port in the same repository does the opposite. T2 makes SailM generic through a type class `SailChoice` added as `variable [SailChoice]` to every module, with `@[nospecialize]` to avoid compiler blowup. The doc's rejection reasons ('112k-line signature change, slower elaboration') are contradicted by a mechanical script that already runs. Q2 asks the user about a choice already overtaken. Cost implication: every model constant now takes an instance argument, which simp lemmas must be stated over, and harnesses must use `⟨trivialChoiceSource⟩` or `univChoice` as an instance.",
      "evidence": "kraken-refinement/scripts/postprocess_model.py lines describing T2; vendor/x86isa/PROVENANCE 'T2 choice-generic'.",
      "suggested_fix": "Update §4.1, D3 and Q2 to the class-generic model. Keep univChoice only as the instance used for the ∀-oracle statement, or state step_sim ∀ [SailChoice] directly. Either way, record the decision once."
    },
    {
      "id": "D-10",
      "severity": "nit",
      "kind": "performance",
      "location": "DESIGN.md §6.1, §6.3",
      "claim": "'keep each family in its own module so edits rebuild small cones'",
      "issue": "Every first-party module imports `Out` (all 76 modules) through Model.lean, and Statement/ does too. Any edit to the vendored model or its patches rebuilds the whole model and everything downstream. The doc records no cold build time or peak RSS for the model, and no cache plan for vendor/x86isa (it is a path dependency, so it is rebuilt in every fresh checkout or CI job and never fetched).",
      "evidence": "lakefile.toml `[[require]] name = \"out\" path = \"vendor/x86isa\"`; Out.lean imports all modules.",
      "suggested_fix": "Record the model's cold build (CPU-s, wall, peak GB per top module) in §6.3. Import only the needed Out modules where possible (Step.lean pulls in everything, but Decode/semantic lemmas for one family can import just their module plus Prelude). Add a CI cache keyed on the PROVENANCE hash plus the patch hash."
    },
    {
      "id": "D-11",
      "severity": "nit",
      "kind": "process",
      "location": "DESIGN.md §7 Q1-Q4",
      "claim": "",
      "issue": "Each question has a recommendation in the body, but the list at §7 states none, and none gives its cost or a default. Q2 is moot (D-9). Q3 is answered in the lakefile. Missing questions the user must decide: freeze timing (D-6), the M5 go/no-go thresholds (D-1), and whether program-level results may use a partial S (D-6).",
      "evidence": "§7 last paragraph.",
      "suggested_fix": "Rewrite as a table: question, options, recommendation, cost of each, default if no answer. Drop or restate Q2, mark Q3 as decided (fork + v4.36.0, pending user confirmation), and add Q5 freeze timing, Q6 pilot thresholds, Q7 parametric S."
    },
    {
      "id": "D-12",
      "severity": "nit",
      "kind": "spec",
      "location": "DESIGN.md §6.3 bullet 4, §6.5",
      "claim": "'Use bv_omega, simp with BitVec lemmas, and decide on small finite cases.'",
      "issue": "Without bv_decide, flag and BitVec equalities between the two semantics have to be proved by hand: the model's PF via a parity table, AF via bit 4 of a xor, OF via sign formulas, and the rb byte assembly via updateSubrange chains against Kraken's loadInt little-endian concatenation. The doc does not budget for a library of such lemmas. It is also silent on whether `decide` over BitVec 8 inputs (256 cases, e.g. parity) is acceptable in kernel cost.",
      "evidence": "RegisterReadersAndWriters.lean:362-374 per-flag updates; Prelude.lean:1057-1078 rb assembles bytes with updateSubrange.",
      "suggested_fix": "Add a 'BitVec bridge library' work item to M5. List the needed lemmas (parity8, af, of_add/sub, bytes-to-word LE for widths 1/2/4/8/16/32/64 by one generic lemma) and prove them once."
    }
  ]
}
```

## Prose

**Verdict: not clean.** The design's overall direction is credible: decode lemmas, then per-family lemmas, with refinement derived from step_sim. M4 really is cheap, since `Eventually` (`Kraken/OmniSemantics.lean:13-21`) supports the obvious induction. But §5-§7 underestimate how hard symbolic execution through this generated model is, and they never measure it.

**What symbolic execution of one instruction costs.** For `add rax, rbx` (`48 01 d8`) the proof goes through these stages:
- `x86_fetch_decode_execute` (4.4k nodes);
- the ms/fault reads and the operation mode (EFER and CS attributes);
- `read_iptr`;
- `get_prefixes_fuel`: well-founded recursion on `Int` fuel 1024, so equation lemmas only. It reads the REX byte, recurses, reads the opcode and stops;
- three `rme08` byte fetches. Each one unconditionally reads `seg_hidden_attrs` (a lifted `(← do …)`), then calls `ea_to_la` and `rml08`, then `rb 1`, whose `IntRange.forIn'.loop` is again well-founded, then `canonical_address_p` and `memi`;
- an `add_to_iptr` with an Int canonicity check after every byte;
- the dispatch through `one_byte_opcode_execute`, a 382k-node chain 255 deep. Naive `simp` takes 55-58 s per opcode and needs a raised `maxRecDepth`;
- `x86_add_xadd_…_e_g` → `x86_operand_from_modr_m_and_sib_bytes` (shared by the register and memory forms, branching on mod) → `rgfi_size` → `rr64` → `rgfi` (with an `assert`) → `read_gpr` (a Nat match);
- `gpr_add_spec_8`, then `write_user_rflags` (six read/write pairs), `write_rgfi_size` and `write_iptr`;
- re-establishing R and Frame over an `ExtDHashMap` with about 40 keys.

`mov r64, [mem]` adds `x86_effective_addr` and an 8-iteration `rb` on a symbolic address. Each iteration needs the canonicity of `toInt addr + offset` from R, a key lemma `zeroExtend (addInt (mask_signed 48 addr) offset) 52 = memKey (a+offset)`, and an `updateSubrange` assembly equal to Kraken's `loadInt`.

`decide`/`rfl` are out even for fully concrete bytes and state: the kernel run did not finish in 145 s / 76 GB. Proof by reflection is therefore out too, and `bv_decide` is banned.

**The cheapest credible strategy** (D-2, D-3) has five parts:
- generated, per-opcode dispatch lemmas in separate modules. Try a cheaper dispatch tactic than plain simp first; even plain simp costs about 1 CPU-hour for 60 opcodes, in parallel;
- once-proved generic lemmas for the fetch and memory loops (`rb`/`wb` over n by induction), for register-index access over symbolic fields, and for `assert true`;
- per-form "model step = clean function" bridge lemmas;
- pure BitVec lemmas from the clean functions to Kraken;
- a BitVec flag library.

This layering also confines model or toolchain churn to the bridge layer. The v4.36 port already showed that the do-elaborator changes term shapes.

**Testing and satisfiability.** Lockstep testing must run compiled and must resolve Kraken's `undefined` values to the model's values, or it raises false alarms. It needs coverage targets and a mutation self-test (D-5). §5's "check R by decide" re-proves R_total at one point. The guards that actually rule out vacuity are leanVM's own precondition together with R, Supported and Encodable at the real layout, and R of the loaded image. Name them as deliverables with milestones (D-7), and measure their kernel cost early (D-4).

**Plan.** Freeze after the pilot and lockstep, not at M0. Make the frozen statement parametric in the instruction set S, so that program-level results exist before M6 and dropping a form never touches the frozen file (D-6). Re-rank the risks, add the missing ones (D-8), sync §4.1 and Q2 with the T2 class-generic port that already exists (D-9), and turn Q1-Q4 into a decision table with defaults (D-11).
