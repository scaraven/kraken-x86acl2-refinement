# Independent values for the stage T4 witnesses

One directory per witness theorem; each holds the assembly text (`w.s`), the bytes GNU `as --64`
emits for it (`w.objdump`: `as --64 -o w.o w.s && objdump -d -M intel w.o`), and the register or
memory values computed in Python from the x86 definitions (`w.py`, output `w.out`:
`python3 -I w.py > w.out`). The Lean witnesses check the encoder's bytes against these and use
these values as Kraken's run.

| dir | witness | file |
|---|---|---|
| `wit1` | `headline_ext_t4Mul_witness` | `KrakenRefinement/Ext/T4MulWitness.lean` |
| `wit2` | `headline_ext_t4Shxd16_witness` | `KrakenRefinement/Ext/T4Shxd16Witness.lean` |
| `wit3` | `headline_ext_t4Shxd16M_witness` | `KrakenRefinement/Ext/T4Shxd16MWitness.lean` |
| `wit4` | `headline_ext_t4BtcM_witness` | `KrakenRefinement/Ext/T4BtcMWitness.lean` |
