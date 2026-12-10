# Stage U2: CPU values for the legacy witness

`lw.c` runs the six legacy instructions of `lProg` (`KrakenRefinement/Manual/WitnessLegacy.lean`)
on this CPU (AMD EPYC 9254) with the start values of `lZmms0` and prints the low 128 bits of each
destination; `lw.out` is its output, the literals of `lPost`. Reproduce:
`gcc -O1 -msse4.1 -msha lw.c -o lw && ./lw | diff - lw.out`.
