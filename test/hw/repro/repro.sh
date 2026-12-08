#!/usr/bin/env bash
# The I-6 reproducers (doc/evidence/hw-model.md): model, Kraken and the CPU through the
# ptrace runner (RunCases.lean, runner.c, hw.py), then natively (native.c, no ptrace).
# From the repository root: test/hw/repro/repro.sh WORKDIR > test/hw/repro/repro.out
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
d=test/hw
gcc -O2 -Wall -Wextra -o "$W/runner" $d/runner.c
gcc -O1 -Wall -o "$W/native" $d/repro/native.c
HW_CASES=$d/repro/cases.tsv HW_OUT=$W/repro.jsonl timeout 900 lake env lean $d/RunCases.lean 2>&1 | tail -1
python3 -I $d/hw.py mkinput repro "$W/repro.jsonl" 2>/dev/null | "$W/runner" > "$W/repro-res.txt" 2>/dev/null
python3 -I $d/hw.py compare "$W/repro-cmp.jsonl" repro "$W/repro.jsonl" "$W/repro-res.txt"
python3 -I - "$W/repro.jsonl" "$W/repro-cmp.jsonl" <<'PY'
import json, sys
V = [json.loads(l) for l in open(sys.argv[1])]
R = {json.loads(l)["id"]: json.loads(l) for l in open(sys.argv[2])}
for v in V:
    r = R[f"repro/{v['id']}"]
    m = v["model"]
    ks = sorted({(k["regs"].get("rax", v["pre"]["regs"]["rax"]), int(k["rflags"], 16) & 1) for k in v["kraken"]["leaves"]})
    print(f"{v['case']:8} {v['text']:16} model (rax, rflags) per source: "
          f"{ {c: (m[c]['regs'].get('rax', v['pre']['regs']['rax']), m[c]['rflags']) for c in m} }  "
          f"Kraken (rax, CF): {ks}  class: {r['class']}  model differs on: {r['model_diff']}")
PY
rc=0; "$W/native" || rc=$?; echo "native exit status: $rc"
