#!/usr/bin/env bash
# Stage S7: the encoder bytes of the hw vectors (run.out, `bytes` column) against GNU as on the
# same AT&T text (cases.tsv, column 2), as test/hw/s2/as_check.sh. The rip-relative cases use
# `F@GOTPCREL(%rip)`, which `as` leaves as a relocation (disp32 = 0 in the object): for them the
# four displacement bytes (located from `as`'s relocation offset) are compared as "masked", and
# checked separately: the runner's code address 0x401000 + the instruction length + disp32 must be
# the GOT slot 0x600000 (rip-relative = end of the instruction, including a trailing immediate).
#   test/hw/s7/as_check.sh WORKDIR > test/hw/s7/as_check.out
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd)
d=test/hw/s7
python3 -I - "$d/cases.tsv" "$d/run.out" "$W" <<'PY'
import subprocess, sys, os, re
cases = [l.rstrip("\n").split("\t") for l in open(sys.argv[1]) if l.strip() and not l.startswith("#")]
enc = {}
for l in open(sys.argv[2]):
    f = l.split()
    if "bytes" in f and f[0] not in enc:
        enc[f[0]] = f[f.index("bytes") + 1]
W = sys.argv[3]
src = os.path.join(W, "s7.s"); obj = os.path.join(W, "s7.o")
with open(src, "w") as h:
    for c in cases:
        # pass 4: RunCases' address-size-32 marker `{a32} ` is GNU as's `addr32` prefix
        h.write(f"{c[0]}:\n\t{c[1].replace('{a32} ', 'addr32 ')}\n")
subprocess.run(["as", "--64", "-o", obj, src], check=True)
dump = subprocess.run(["objdump", "-d", "-r", "-z", "-w", obj],
                      capture_output=True, text=True, check=True).stdout
gas, start, rel, cur = {}, {}, {}, None
for l in dump.splitlines():
    if l.endswith(">:"):
        cur = l.split("<")[1][:-2]; gas[cur] = ""; start[cur] = int(l.split()[0], 16)
    elif cur and "\t" in l and ":" in l.split("\t")[0]:
        gas[cur] += l.split("\t")[1].replace(" ", "")
        m = re.search(r"([0-9a-f]+): R_X86_64", l)
        if m:
            rel[cur] = int(m.group(1), 16) - start[cur]
ok = masked = 0
for c in cases:
    n = c[0]; e = enc.get(n); g = gas.get(n)
    if n in rel and e and g and len(e) == len(g):
        o = 2 * rel[n]
        same = e[:o] == g[:o] and e[o + 8:] == g[o + 8:]
        # review round 1: the masked disp32 itself, against the runner's layout (code at
        # 0x401000, GOT slot at 0x600000): end of the instruction + disp32 must be the slot
        disp = int.from_bytes(bytes.fromhex(e[o:o + 8]), "little", signed=True)
        tgt = 0x401000 + len(e) // 2 + disp
        same = same and tgt == 0x600000
        tag = f"same (disp32 masked; end + disp32 = {tgt:#x})" if same else f"DIFF (end + disp32 = {tgt:#x})"
        masked += same
    else:
        same = e == g
        tag = "same" if same else "DIFF"
    ok += same
    print(f"{n:22} encode {e:26} as {g:26} {tag}")
print(f"{ok}/{len(cases)} same ({masked} rip-relative with the relocated disp32 masked, each "
      f"with end of instruction + disp32 = 0x600000)")
PY
