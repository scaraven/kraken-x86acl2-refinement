# B4 `NarrowMem`: classifier count on the leanXMSS programs

`run.sh LEANVM_FORMAL_DIR WORKDIR` sets up the census project (`test/census/setup.sh`: leanVM's
eight elaborated Kraken programs, the encoder, `Sim/Lib/Classify.lean`), adds
`Sim/Forms/NarrowMem/Classify.lean` as a library and checks `NarrowMemCount.lean`: kernel-checked
(`decide +kernel`) counts of `narrowMemB` per program and per form, its disjointness from
`pilotB || lib7B`, and the combined count of `S_pilot ∨ S_lib7 ∨ S_narrowMem`. The expected
numbers and their comparison with the plan are in `doc/evidence/c2-narrowMem.md`.
