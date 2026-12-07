# B3 `MemAlu`: classifier count on the leanXMSS programs

`run.sh LEANVM_FORMAL_DIR WORKDIR` sets up the census project (`test/census/setup.sh`: leanVM's
eight elaborated Kraken programs, the encoder, `Sim/Lib/Classify.lean`), adds
`Sim/Forms/MemAlu/Classify.lean` as a library and checks `MemAluCount.lean`: kernel-checked
(`decide +kernel`) counts of `memAluB` per program and per form, its disjointness from
`pilotB || lib7B`, and the combined count of `S_pilot ∨ S_lib7 ∨ S_memAlu`. The expected numbers
and their comparison with the plan are in `doc/evidence/c2-memAlu.md`.
