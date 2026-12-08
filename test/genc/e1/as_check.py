"""Stage E1: Enc.enc bytes of the E1 hardware cases (test/hw/e1/run.out, default hint) against
GNU as. For each case text, assemble it alone at offset 0 with `as --64` and compare the bytes.
Usage: python3 -I test/genc/e1/as_check.py test/hw/e1/run.out WORKDIR"""
import re, subprocess, sys, os
out, work = sys.argv[1], sys.argv[2]
os.makedirs(work, exist_ok=True)
seen, agree, differ = {}, 0, 0
for line in open(out):
    m = re.match(r"(\S+)\s+(.+?)\s+bytes (\S+)\s+hw:", line)
    if not m:
        continue
    text, enc = m.group(2).strip(), m.group(3)
    if text in seen:
        continue
    s = os.path.join(work, "t.s"); o = os.path.join(work, "t.o")
    open(s, "w").write(f".text\n{text}\n")
    subprocess.run(["as", "--64", "-o", o, s], check=True)
    dump = subprocess.run(["objcopy", "-O", "binary", "-j", ".text", o, os.path.join(work, "t.bin")],
                          check=True)
    gas = open(os.path.join(work, "t.bin"), "rb").read().hex()
    seen[text] = (enc, gas)
    if gas == enc:
        agree += 1
    else:
        differ += 1
    print(f"{'agree ' if gas == enc else 'DIFFER'} {text:34} Enc.enc {enc:24} gas {gas}")
print(f"forms texts: {len(seen)} agree: {agree} differ: {differ}")
