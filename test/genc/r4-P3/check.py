"""G-enc rows for round 4 stage P3 (r4-P3/Rows.lean; the U2 script): the encoder against GNU as and LLVM MC.
Runs Rows.lean (`text|bytes` per row), assembles each text alone with each assembler (8 in
parallel) and classifies each row per assembler: agree, both-reject (encoder none, assembler
rejects), agree(hint) (the assembler's bytes are the encoder's under another hint: `swap`,
`noAcc`, `vex3`, or `swap` with `vex3`), DIFFER, asm-rejects (encoder bytes, assembler rejects)
or enc-none,asm-accepts.
Usage (repo root, after `lake build KrakenRefinement.Encoder.Vex KrakenRefinement.Encoder.Hints`):
  python3 -I test/genc/r4-P3/check.py WORKDIR > test/genc/r4-P3/check.out
  python3 -I test/genc/r4-P3/check.py WORKDIR RowsE.lean > test/genc/r4-P3/checkE.out  (pass 2)
  python3 -I test/genc/r4-P3/check.py WORKDIR RowsI.lean > test/genc/r4-P3/checkI.out  (pass 3)"""
import os, subprocess, sys, collections, concurrent.futures
here = os.path.dirname(os.path.abspath(__file__))
repo = os.path.abspath(os.path.join(here, "..", "..", ".."))
work = os.path.abspath(sys.argv[1])
os.makedirs(work, exist_ok=True)
rows_file = sys.argv[2] if len(sys.argv) > 2 else "Rows.lean"
r = subprocess.run(["timeout", "900", "lake", "env", "lean", os.path.join(here, rows_file)],
                   cwd=repo, capture_output=True, text=True)
rows = [l.split("|") for l in r.stdout.splitlines() if l.count("|") >= 2]
if r.returncode != 0 or not rows:
    sys.exit(f"Rows.lean failed:\n{r.stdout}{r.stderr}")


def asm_text(text):
    return text


def one(kind, k):
    """Assemble row k alone; its .text bytes, or None if the assembler rejects it."""
    d = os.path.join(work, f"{kind}-{k}")
    os.makedirs(d, exist_ok=True)
    s, o, b = os.path.join(d, "a.s"), os.path.join(d, "a.o"), os.path.join(d, "a.bin")
    open(s, "w").write(f".text\n{asm_text(rows[k][0])}\n")
    if kind == "gnu":
        p = subprocess.run(["as", "--64", s, "-o", o], capture_output=True, text=True)
    else:
        p = subprocess.run([os.path.join(here, "..", "rustc_as.sh"), s, o, "att"],
                           capture_output=True, text=True)
    if p.returncode != 0:
        return None
    subprocess.run(["objcopy", "-O", "binary", "--only-section=.text", o, b], check=True)
    return open(b, "rb").read().hex(" ")


def run(kind):
    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
        return dict(zip(range(len(rows)), ex.map(lambda k: one(kind, k), range(len(rows)))))


res = {"gnu": run("gnu"), "llvm": run("llvm")}
counts = collections.Counter()
for k, (text, enc, alt) in enumerate(rows):
    cls = []
    for kind in ("gnu", "llvm"):
        a = res[kind][k]
        if a is None:
            c = "both-reject" if enc == "none" else "asm-rejects"
        elif enc == "none":
            c = "enc-none,asm-accepts"
        elif a == enc:
            c = "agree"
        elif a in alt.split(";"):
            c = "agree(hint)"
        else:
            c = "DIFFER"
        counts[(kind, c)] += 1
        cls.append(c)
    print(f"{cls[0]:12} {cls[1]:12} {text:48} enc {enc:30} gnu {res['gnu'][k] or '-':30} "
          f"llvm {res['llvm'][k] or '-'}")
print(f"rows: {len(rows)}")
for kind in ("gnu", "llvm"):
    print(kind, dict(sorted((c, n) for (k2, c), n in counts.items() if k2 == kind)))
