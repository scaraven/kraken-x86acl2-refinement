#!/usr/bin/env bash
# The I-6 reproducers (doc/evidence/hw-model.md): model, Kraken and the CPU through the
# ptrace runner (RunCases.lean, runner.c, hw.py), then natively (native.c, no ptrace).
# Then faults.tsv: the COMMON-MODE reproducer and the fault-path vectors, through the runner.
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
echo "--- faults.tsv"
HW_CASES=$d/repro/faults.tsv HW_OUT=$W/faults.jsonl timeout 900 lake env lean $d/RunCases.lean 2>&1 | tail -1
python3 -I $d/hw.py mkinput faults "$W/faults.jsonl" 2>/dev/null | "$W/runner" > "$W/faults-res.txt" 2>/dev/null
python3 -I $d/hw.py compare "$W/faults-cmp.jsonl" faults "$W/faults.jsonl" "$W/faults-res.txt"
python3 -I - "$W/faults-cmp.jsonl" <<'PY'
import json, sys
for l in open(sys.argv[1]):
    r = json.loads(l)
    print(f"{r['case']:9} {r['text']:26} hw: {r['hw']:36} model: {r['model']:5} Kraken: {r['kraken']:5} "
          f"class: {r['class']:11} model frameB false under: {r.get('model_frame_false', [])}")
PY
