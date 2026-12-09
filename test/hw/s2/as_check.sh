#!/usr/bin/env bash
# Stage S2: the encoder bytes of the hw vectors (run.out, `bytes` column) against GNU as on the
# same AT&T text (cases.tsv, column 2). Prints one line per case and a summary.
#   test/hw/s2/as_check.sh WORKDIR > test/hw/s2/as_check.out
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
d=test/hw/s2
python3 -I - "$d/cases.tsv" "$d/run.out" "$W" <<'PY'
import subprocess, sys, os
cases = [l.split("\t") for l in open(sys.argv[1]) if l.strip() and not l.startswith("#")]
enc = {}
for l in open(sys.argv[2]):
    f = l.split()
    if "bytes" in f:
        enc[f[0]] = f[f.index("bytes") + 1]
W = sys.argv[3]
src = os.path.join(W, "s2.s"); obj = os.path.join(W, "s2.o")
with open(src, "w") as h:
    for c in cases:
        h.write(f"{c[0]}:\n\t{c[1]}\n")
subprocess.run(["as", "--64", "-o", obj, src], check=True)
dump = subprocess.run(["objdump", "-d", "-z", "-w", obj],
                      capture_output=True, text=True, check=True).stdout
gas, cur = {}, None
for l in dump.splitlines():
    if l.endswith(">:"):
        cur = l.split("<")[1][:-2]; gas[cur] = ""
    elif cur and "\t" in l and ":" in l.split("\t")[0]:
        gas[cur] += l.split("\t")[1].replace(" ", "")
ok = 0
for c in cases:
    n = c[0]; e = enc.get(n); g = gas.get(n)
    same = e == g
    ok += same
    print(f"{n:18} encode {e:26} as {g:26} {'same' if same else 'DIFF'}")
print(f"{ok}/{len(cases)} same")
PY
