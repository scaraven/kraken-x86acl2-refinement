"""G-enc mode x, fixed rows (stage E9): the `{vex3}` rows and negative `pshufd` immediates that
the random gate cannot reach. Prints `encodeAtX`'s bytes for each row of `Vex3.lean`, assembles
every text alone with GNU as and with LLVM MC (`rustc_as.sh`, AT&T), and compares.
Usage (repo root, after building KrakenRefinement.Encoder.Vex and .Hints):
  python3 -I test/genc/x/vex3_check.py WORKDIR > test/genc/x/vex3_check.out"""
import os, subprocess, sys
here = os.path.dirname(os.path.abspath(__file__))
repo = os.path.abspath(os.path.join(here, "..", "..", ".."))
work = os.path.abspath(sys.argv[1])
os.makedirs(work, exist_ok=True)
r = subprocess.run(["timeout", "600", "lake", "env", "lean", os.path.join(here, "Vex3.lean")],
                   cwd=repo, capture_output=True, text=True)
rows = [l.split("|") for l in r.stdout.splitlines() if "|" in l]
if r.returncode != 0 or not rows:
    sys.exit(f"Vex3.lean failed:\n{r.stdout}{r.stderr}")


def text_bytes(obj):
    b = os.path.join(work, "t.bin")
    subprocess.run(["objcopy", "-O", "binary", "--only-section=.text", obj, b], check=True)
    return open(b, "rb").read().hex(" ")


def gnu(text):
    s, o = os.path.join(work, "g.s"), os.path.join(work, "g.o")
    open(s, "w").write(f".text\n{text}\n")
    p = subprocess.run(["as", "--64", s, "-o", o], capture_output=True, text=True)
    return text_bytes(o) if p.returncode == 0 else "rejected: " + p.stderr.strip()


def llvm(text):
    s, o = os.path.join(work, "l.s"), os.path.join(work, "l.o")
    open(s, "w").write(f".text\n{text}\n")
    p = subprocess.run([os.path.join(here, "..", "rustc_as.sh"), s, o, "att"],
                       capture_output=True, text=True)
    return text_bytes(o) if p.returncode == 0 else "rejected"


agree = 0
for text, enc in rows:
    g, l = gnu(text), llvm(text)
    ok = g == enc and l == enc
    agree += ok
    print(f"{'agree ' if ok else 'DIFFER'} {text:42} encodeAtX {enc:24} gnu {g:24} llvm {l}")
print(f"rows: {len(rows)} agree (both assemblers): {agree} differ: {len(rows) - agree}")
sys.exit(0 if agree == len(rows) else 1)
