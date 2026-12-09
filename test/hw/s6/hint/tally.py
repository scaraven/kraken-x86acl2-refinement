#!/usr/bin/env python3
"""Tally of the opcode bytes run per hint cell, from `case<TAB>instruction bytes` lines on stdin
(run.sh's codes.tsv). The key is the case's cell and hint (`adc8rr-swap`); the value counts the
prefixes (66, REX) and the first opcode byte."""
import sys
from collections import Counter, defaultdict
t = defaultdict(Counter)
for l in sys.stdin:
    case, b = l.rstrip("\n").split("\t")
    i = 0
    while b[i:i+2] == "66" or b[i] == "4": i += 2
    p = case.split("-")
    t[p[0] + "-" + p[1]][b[:i] + " " + b[i:i+2]] += 1
for k in sorted(t): print(f"  {k:16} {dict(t[k])}")
