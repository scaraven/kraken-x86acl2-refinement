"""Pass 2: wrap lines over 100 codepoints in the given Lean files: inside brackets at the last
space before column 99 (continuation indented 4 more), `| exact` alternatives on their own line,
docstrings at a space."""
import sys
def depth_at(l, j):
    d = 0
    for ch in l[:j]:
        if ch in "([{⟨": d += 1
        elif ch in ")]}⟩": d -= 1
    return d
def wrap(l):
    if len(l) <= 100: return [l]
    ind = len(l) - len(l.lstrip())
    s = l.lstrip()
    if s.startswith("| exact") and " | exact" in s[2:]:
        k = s.index(" | exact", 2)
        return [l[:ind + k]] + wrap(" " * ind + s[k + 1:])
    if s.startswith("/--") or s.startswith("-/") or not s[:1].isalnum() and s.startswith("`"):
        k = l.rindex(" ", 0, 100)
        return [l[:k]] + wrap(l[k + 1:])
    for k in range(99, ind, -1):
        if l[k] == " " and depth_at(l, k) > 0 and l[k - 1] not in "(⟨[":
            return [l[:k]] + wrap(" " * (ind + 4) + l[k + 1:])
    for k in range(99, ind, -1):
        if l[k] == " ":
            return [l[:k]] + wrap(" " * (ind + 4) + l[k + 1:])
    return [l]
for p in sys.argv[1:]:
    L = open(p).read().split("\n")
    out = []
    for l in L: out += wrap(l)
    open(p, "w").write("\n".join(out))
