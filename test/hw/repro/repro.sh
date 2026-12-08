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
echo "--- hw.py self-check on synthetic inputs (derived from the faults.tsv files above)"
# No real vector reaches these paths, so they are shown on edited copies: an X line (unreadable
# page) added to faults/0, faults/1's record replaced by a runner setup line, and the frame field
# removed from faults/2's model result under one source.
python3 -I - "$W/faults.jsonl" "$W/faults-res.txt" "$W/synth" <<'PY'
import json, os, sys
vec, res, out = sys.argv[1:]
os.makedirs(out, exist_ok=True)
lines, cur = [], None
for l in open(res):
    p = l.split()
    if p[0] == "R":
        cur = p[1]
        if cur == "faults/1":
            lines.append("R faults/1 setup 0 0 0 0 0 ptrace-setregs-errno-3\n")
            continue
    if cur == "faults/1" and p[0] != "E":
        continue
    if cur == "faults/0" and p[0] == "E":
        lines.append("X 7ffecafed000 unreadable\n")
    lines.append(l)
open(f"{out}/res.txt", "w").writelines(lines)
V = [json.loads(l) for l in open(vec)]
for v in V:
    if v["id"] == 2:
        src = sorted(v["model"])[0]
        del v["model"][src]["frame"]
open(f"{out}/noframe.jsonl", "w").writelines(json.dumps(v) + "\n" for v in V)
PY
python3 -I $d/hw.py compare "$W/synth/cmp.jsonl" faults "$W/faults.jsonl" "$W/synth/res.txt" > /dev/null
python3 -I - "$W/synth/cmp.jsonl" <<'PY'
import json, sys
for l in open(sys.argv[1]):
    r = json.loads(l)
    if r["id"] in ("faults/0", "faults/1"):
        print(f"{r['id']}  class: {r['class']}  detail: {r.get('detail')}")
PY
if python3 -I $d/hw.py compare "$W/synth/cmp2.jsonl" faults "$W/synth/noframe.jsonl" "$W/faults-res.txt" > /dev/null 2> "$W/synth/err.txt"; then
  echo "missing frame field: NOT rejected"
else
  echo "missing frame field: rejected: $(tail -1 "$W/synth/err.txt")"
fi
