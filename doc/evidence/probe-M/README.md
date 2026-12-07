# probe-M: dispatch-cost probes on the vendored v4.36 model (DESIGN §6.3 "First pilot step")

Machine: 48 cores, shared with other jobs. Toolchain v4.36.0. Each file was run twice with
`/usr/bin/time -f "user=%U sys=%S rss=%MkB wall=%e" timeout 1800 lake env lean <file>` from the
worktree root; both runs agreed to within 0.1 s. "Marginal" subtracts P0 (loading `Out.Step`).

| File | What | user CPU-s | marginal CPU-s | peak RSS |
|---|---|---|---|---|
| P0_import_only | `import Out.Step` only | 0.36 | — | 1.62 GB |
| P1_rfl_dispatch | 0x01 and 0x8B dispatch by `rfl` | 0.47 | 0.11 | 1.64 GB |
| P2_simp_dispatch | 0x8B dispatch by `simp only [one_byte_opcode_execute, eq_bits_nat, …]` + `rfl` (the v4.29 probe-C recipe) | 1.38 | 1.02 | 1.67 GB |
| P3_rfl_dispatch_all | 0x8B (maxRecDepth 1000), 0x89, 0xC3, 0xE8, 0x0F escape, two-byte jcc 0x80..0x8F for a symbolic opcode (16-way split + `rfl`) | 2.1 | 1.7 | 1.69 GB |

Findings:
- `rfl` closes every dispatch lemma with ModRM, SIB, prefixes, REX and both rips symbolic. The
  default `maxRecDepth` 512 is too small for 0x8B (error "maximum recursion depth has been
  reached"); 1000 suffices for 0x8B, 4000 is used for the deeper opcodes (not minimised).
- On the v4.29 model the `simp` recipe took 54.7–58.2 s (probe-D). On v4.36 the same recipe takes
  about 1 s. The cause was not investigated (candidates: T4's different `do` elaboration,
  kernel/simp changes between v4.29 and v4.36).
- `#print axioms` on every probe lemma: `[propext, Classical.choice, Quot.sound]`.
- Tactics tried in order of cost: `rfl` (cheapest, used in the library), `simp only` with the
  equation lemma (about 10x the `rfl` cost, still cheap). `decide` does not apply (the goal is an
  equation between monadic programs, not a decidable proposition). Rewriting with `if_neg` 139
  times was not tried, since `rfl` already costs 0.1 s.
