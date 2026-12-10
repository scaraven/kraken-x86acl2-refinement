#!/usr/bin/env python3
"""Print the feature-bound table of doc/design/EXTEND-4.md ("Stage F as landed") from the
theorem statements in KrakenRefinement/Features/{A,BC,D,Sets}.lean.

Run from the repository root: python3 -I test/features/table.py
Each row is one theorem `name : ∀ i, P i → featuresNeeded i ⊆ [..]` (or `= []`); the script reads
the statements only, so it is correct exactly when `lake build` accepts the files."""
import re
import sys

FILES = [("S_A", "KrakenRefinement/Features/A.lean"),
         ("S_B, S_sse, S_C", "KrakenRefinement/Features/BC.lean"),
         ("S_D", "KrakenRefinement/Features/D.lean"),
         ("sets", "KrakenRefinement/Features/Sets.lean")]
STMT = re.compile(r"^theorem (\w+)\s*:\s*∀ i, (\S+) i → featuresNeeded i (⊆|=)\s*\[(.*?)\]",
                  re.M | re.S)


def main() -> int:
    print("| group | theorem | predicate | features needed (at most) |")
    print("|---|---|---|---|")
    n = 0
    for group, path in FILES:
        text = open(path, encoding="utf-8").read()
        for m in STMT.finditer(text):
            name, pred, rel, feats = m.groups()
            fs = [f.strip().lstrip(".") for f in feats.replace("\n", " ").split(",") if f.strip()]
            fs = [f.replace("Feature.", "") for f in fs]
            shown = ", ".join(fs) if fs else "none"
            if rel == "=":
                shown += " (exactly)"
            print(f"| {group} | `{name}` | `{pred}` | {shown} |")
            n += 1
    print(f"\n{n} theorems", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
