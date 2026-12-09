"""G-enc for stage S3 (round 2): `Bit.lean`'s rows (`bt`, `bts`, `btc`, widths 64/32/16, every
base and offset register, nine immediates) against GNU as and LLVM MC (`rustc_as.sh`, AT&T).
All rows are assembled in one file per assembler; the `.text` bytes are compared with the
concatenation of `Enc.encodeAt`'s bytes, and on a mismatch every row is assembled alone. GNU as
rejects a negative immediate for `bt*` (its imm8 is unsigned there); such rows are counted as
rejected, not as differences, and LLVM MC checks them.
Usage (repo root, after building KrakenRefinement.Encoder.Hints):
  python3 -I test/genc/s3/bit_check.py WORKDIR > test/genc/s3/bit_check.out"""
import os, subprocess, sys
here = os.path.dirname(os.path.abspath(__file__))
repo = os.path.abspath(os.path.join(here, "..", "..", ".."))
work = os.path.abspath(sys.argv[1])
os.makedirs(work, exist_ok=True)
r = subprocess.run(["timeout", "900", "lake", "env", "lean", os.path.join(here, "Bit.lean")],
                   cwd=repo, capture_output=True, text=True)
rows = [l.split("|") for l in r.stdout.splitlines() if "|" in l]
if r.returncode != 0 or not rows:
    sys.exit(f"Bit.lean failed:\n{r.stdout}{r.stderr}")
none = [t for t, e in rows if e == "none"]


def text_bytes(obj):
    b = os.path.join(work, "t.bin")
    subprocess.run(["objcopy", "-O", "binary", "--only-section=.text", obj, b], check=True)
    return open(b, "rb").read().hex(" ")


def gnu(texts, tag):
    s, o = os.path.join(work, f"g{tag}.s"), os.path.join(work, f"g{tag}.o")
    open(s, "w").write(".text\n" + "\n".join(texts) + "\n")
    p = subprocess.run(["as", "--64", s, "-o", o], capture_output=True, text=True)
    return text_bytes(o) if p.returncode == 0 else "rejected: " + p.stderr.strip()


def llvm(texts, tag):
    s, o = os.path.join(work, f"l{tag}.s"), os.path.join(work, f"l{tag}.o")
    open(s, "w").write(".text\n" + "\n".join(texts) + "\n")
    p = subprocess.run([os.path.join(here, "..", "rustc_as.sh"), s, o, "att"],
                       capture_output=True, text=True)
    return text_bytes(o) if p.returncode == 0 else "rejected: " + p.stderr.strip()[:200]


enc_rows = [(t, e) for t, e in rows if e != "none"]
want = " ".join(e for _, e in enc_rows)
ops = {}
for t, _ in enc_rows:
    ops[t.split()[0]] = ops.get(t.split()[0], 0) + 1
print(f"rows: {len(rows)} encoded: {len(enc_rows)} encoder none: {len(none)} by mnemonic: {ops}")
for t in none[:5]:
    print(f"  encoder none: {t}")
ok_all = True
for name, fn in (("gnu", gnu), ("llvm", llvm)):
    got = fn([t for t, _ in enc_rows], "all")
    if got == want:
        print(f"{name}: all {len(enc_rows)} rows agree (one file, {len(want.split())} bytes)")
        continue
    bad = rej = 0
    for i, (t, e) in enumerate(enc_rows):
        g = fn([t], "one")
        if g == e:
            continue
        if g.startswith("rejected") and "$-" in t:
            rej += 1
            continue
        bad += 1
        print(f"{name} DIFFER {t:40} encodeAt {e:24} {name} {g.splitlines()[-1][-80:]}")
    ok_all = ok_all and bad == 0
    print(f"{name}: {len(enc_rows) - bad - rej} agree, {rej} rejected (negative immediate), "
          f"{bad} differ")
sys.exit(0 if ok_all else 1)
