#!/usr/bin/env python3
"""Extract every `⸨prog| ... ⸩` block of Kraken's x86-64 examples into one .s file each, and copy the asm tests.

Usage: extract_kraken_examples.py KRAKEN_ROOT OUT_DIR
"""
import pathlib, re, shutil, sys

root, out = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
out.mkdir(parents=True, exist_ok=True)
files = sorted((root / "Kraken/X64/Examples").rglob("*.lean")) + [root / "Kraken/X64/TacticsTests.lean"]
for f in files:
    text = f.read_text()
    for k, m in enumerate(re.finditer(r"def\s+([^\s:]+)(?:(?!\ndef\s)[^⸨])*?⸨prog\|(.*?)⸩", text, re.S)):
        name, body = m.group(1), m.group(2)
        rel = f.relative_to(root / "Kraken/X64").with_suffix("")
        dest = out / f"{str(rel).replace('/', '_')}__{name}.s"
        # Lean `--` comments are part of the term syntax, not of the assembly.
        body = "\n".join(re.sub(r"\s*--.*$", "", l) for l in body.strip().split("\n"))
        dest.write_text(f"# extracted from {f.relative_to(root)} (def {name})\n" + body + "\n")
tests = out / "asm_tests"
tests.mkdir(exist_ok=True)
for s in sorted((root / "Kraken/X64/Test/asm").glob("*.S")):
    shutil.copy(s, tests / s.name)
