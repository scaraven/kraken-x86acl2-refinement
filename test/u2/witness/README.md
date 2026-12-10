# Stage U2: CPU values for the legacy and EVEX witnesses

* `lw.c` runs the six legacy instructions of `lProg` (`KrakenRefinement/Manual/WitnessLegacy.lean`)
  on this CPU (AMD EPYC 9254) with the start values of `lZmms0` and prints the low 128 bits of
  each destination; `lw.out` is its output, the literals of `lPost`. Reproduce:
  `gcc -O1 -msse4.1 -msha lw.c -o lw && ./lw | diff - lw.out`.
* `ew.c` runs the thirteen EVEX instructions of `eProg` (`KrakenRefinement/Manual/WitnessEvex.lean`,
  source `e.s`) with the start values printed as `in zmmN` (the literals of `eZmms0`) and prints
  each destination's 512 bits (the literals of `ePost`). Reproduce:
  `gcc -O1 -mavx512f -mavx512vl ew.c -o ew && ./ew | diff - ew.out`;
  `as e.s -o e.o && objdump -d e.o` gives the bytes of `eBytes`.
* `dw.c` runs the eight VEX instructions of `dProg` (`KrakenRefinement/Manual/Witness.lean`; the
  bytes are `dBytes`, emitted with `.byte`) with the start values of `dZmms0`/`dRegs0` and prints
  each destination's 512 bits, `r11` and `r10`; `dw.out` is its output, the literals of `dPost`.
  Reproduce: `gcc -O1 -mavx512f dw.c -o dw && ./dw | diff - dw.out`.
