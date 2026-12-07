# For each function in ASM, walk its body directives against `objdump -d` of OBJ's .text.<fn>
# section: an instruction consumes one disassembled instruction; an in-body `.p2align`
# consumes the following run of NOPs. Print aligns whose run is empty (0 bytes).
import re, subprocess, sys
asm, obj, objdump = sys.argv[1:4]
lines = open(asm).read().splitlines()
funcs = [l[:-1] for l in lines if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*:", l)]
total = 0
for fn in funcs:
    out = subprocess.run([objdump, "-d", "--no-show-raw-insn", "-j", f".text.{fn}", obj],
                         capture_output=True, text=True).stdout
    ins = [m.group(2).strip() for m in re.finditer(r"^\s*([0-9a-f]+):\s+(.*)$", out, re.M)]
    if not ins:
        continue
    start = lines.index(f"{fn}:"); k = 0; empties = []; naligns = 0
    for n in range(start + 1, len(lines)):
        l = lines[n].split("#")[0].strip()
        if not l or l.startswith(".cfi_") or l.endswith(":"):
            if l.startswith(".Lfunc_end"): break
            continue
        if l.startswith(".Lfunc_end"): break
        if l.startswith(".p2align"):
            naligns += 1; j = k
            while j < len(ins) and re.match(r"(data16 |cs )*nop|xchg\s+%ax, ?%ax", ins[j]): j += 1
            if j == k: empties.append(n + 1)
            k = j; continue
        if l.startswith("."): continue
        k += 1
    total += len(empties)
    print(f"{fn[:60]:60} in-body aligns={naligns:2} empty(0-byte)={len(empties)} lines={empties} consumed={k}/{len(ins)}")
print("TOTAL empty in-body aligns:", total)
