#!/usr/bin/env python3
"""Round 4 stage S: the SDM fault conditions of the intercepted register-operand forms, from the
fault table of the independent reference (sdm-ref/README.md, "Fault table (from the SDM; not
implemented)", written without the Lean), compared with the Lean `faultM` grid (FaultGrid.lean).

  python3 -I test/u2/ref/faults.py grid.tsv [--mutate]

Conditions (register operands only; real/virtual-8086 mode, LOCK, REX/66/F2/F3 before VEX/EVEX
and the encoding #UDs are excluded by the intercepted patterns; every CPUID flag is 1, the model's
assumption):
* legacy SSE (Type 4): #NM if CR0.TS = 1; #UD if CR0.EM = 1 or CR4.OSFXSR = 0;
* VEX (Types 4, 5, 7 common #UD): #NM if CR0.TS = 1; #UD if XCR0[2:1] != 11b or
  CR4.OSXSAVE = 0;
* EVEX (E1, E4, E4NF, E9NF): #NM if CR0.TS = 1; #UD if CR4.OSXSAVE = 0 or the state
  requirement of the XCR0 table is not met (XCR0 must be 111xx111b).
`--mutate` drops the XCR0 condition for EVEX (the comparison must then report disagreements).
Exit status 1 on any disagreement."""
import sys
from collections import Counter

CR0_EM, CR0_TS = 1 << 2, 1 << 3
CR4_OSFXSR, CR4_OSXSAVE = 1 << 9, 1 << 18


def fault(enc, cr0, cr4, xcr0, mutate=False):
    if cr0 & CR0_TS:
        return True  # #NM
    if enc == "legacy":
        return bool(cr0 & CR0_EM) or not (cr4 & CR4_OSFXSR)
    if not (cr4 & CR4_OSXSAVE):
        return True
    if enc == "vex":
        return (xcr0 >> 1) & 0b11 != 0b11
    # evex: XCR0[7:0] = 111xx111b
    return False if mutate else (xcr0 & 0b11100111) != 0b11100111


def main():
    mutate = "--mutate" in sys.argv
    total, bad = Counter(), Counter()
    shown = 0
    for line in open(sys.argv[1]):
        f = line.rstrip("\n").split("\t")
        if len(f) != 7:
            continue
        op, enc, kl, cr0, cr4, xcr0, got = f
        key = f"{op}/{enc}/{kl}"
        total[key] += 1
        want = fault(enc, int(cr0, 16), int(cr4, 16), int(xcr0, 16), mutate)
        if want != (got == "1"):
            bad[key] += 1
            if shown < 20:
                shown += 1
                print(f"MISMATCH {key} cr0={cr0} cr4={cr4} xcr0={xcr0} lean={got} ref={int(want)}")
    for k in sorted(total):
        print(f"{k}\t{total[k]}\t{bad[k]} disagreements")
    print(f"TOTAL\t{sum(total.values())}\t{sum(bad.values())} disagreements")
    sys.exit(1 if sum(bad.values()) else 0)


main()
