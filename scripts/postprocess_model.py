#!/usr/bin/env python3
"""Post-process the Sail-generated x86isa Lean model (Out/, Out.lean) for kraken-refinement.

Usage: postprocess_model.py DIR      (DIR contains Out/ and Out.lean; edited in place)

Every transformation is purely syntactic, idempotent, and checked to fire the expected
number of times. They are the complete list of differences between the pipeline output
(sail --lean, Sail 0.20.3) and the vendored copy in vendor/x86isa:

  T1 assert-paren (toolchain v4.36): Lean v4.36 parses `assert e` at the start of a
     do-element as the experimental intrinsic-verification `assert` do-element, so the
     generated `assert (cond) "msg"` (a call of Sail's `Out.assert : Bool -> String ->
     SailM Unit`) no longer elaborates. Wrap each such do-element in parentheses,
     `(assert (cond) "msg")`, which parses as the same term application as before.

  T2 choice-generic (settled decision 3): the Sail Lean backend hard-codes
     `abbrev SailM := PreSailM RegisterType trivialChoiceSource exception` (and SailME).
     Replace `trivialChoiceSource` by the field of a type class `Out.SailChoice`, and open
     `variable [SailChoice]` after `namespace Out` in every module, so every definition
     whose type mentions SailM/SailME takes the choice source as an instance argument.
     Instantiating it with `⟨trivialChoiceSource⟩` gives back the original model
     definitionally. The class is `@[nospecialize]` (code generation only): otherwise the
     compiler specialises the whole model at every concrete instance, and compiling a
     harness that runs `x86_fetch_decode_execute` at `⟨trivialChoiceSource⟩` exceeds
     200000 heartbeats in the LCNF compiler. The executable entry point `main` in Out.lean (the only consumer of
     `main_of_sail_main`, whose type fixes `trivialChoiceSource`) gets
     `letI : SailChoice := ⟨trivialChoiceSource⟩`, so `lake exe`-style runs behave as before.

  T3 unwrapValue (consequence of T2): the backend's unused helper `unwrapValue` runs a
     SailM action from `default : SequentialState ..`, which only has an Inhabited
     instance for `trivialChoiceSource`. Give it the type `PreSailM RegisterType
     trivialChoiceSource exception α`, which is what `SailM α` unfolded to before T2, i.e. exactly
     its original type. Nothing in the model calls it.

  T4 legacy-do in Out.Logging (toolchain v4.36): v4.36's new `do` elaborator is exponential
     in the number of statements of the form `(pure (f (← m)))` in one do-block (probe on a
     copy of Logging.printState: 10 statements 1.4 s, 12: 3.7 s, 14: 13.5 s; the whole
     module did not finish in 7 min at 11 GB). Out.Logging (printing helpers only) gets
     `set_option backward.do.legacy true`, the elaborator v4.29 used. Legacy cannot be used
     everywhere: v4.36 parses `(← do ...)`, used in 18 modules, as a do-element that only the
     new elaborator accepts.
"""
import pathlib, re, sys

root = pathlib.Path(sys.argv[1])
files = sorted((root / "Out").glob("*.lean"))
assert len(files) == 77, len(files)  # 76 until round 4 stage U1 added Out/ThreeByteOpcodesDispatch.lean

# T1
ASSERT = re.compile(r'^(\s*)assert (.*"[^"]*")\s*$', re.M)
n_assert = 0
for f in files:
    s = f.read_text()
    s2, n = ASSERT.subn(r'\1(assert \2)', s)
    if n:
        f.write_text(s2)
        n_assert += n
already = sum(len(re.findall(r'^\s*\(assert ', f.read_text(), re.M)) for f in files)
assert already == 50, ("T1 expected 50 asserts", n_assert, already)

# T2
defs = root / "Out" / "Defs.lean"
s = defs.read_text()
OLD_M = "abbrev SailM := PreSailM RegisterType trivialChoiceSource exception"
OLD_ME = "abbrev SailME := PreSailME RegisterType trivialChoiceSource exception"
NEW_M = "abbrev SailM := PreSailM RegisterType SailChoice.src exception"
NEW_ME = "abbrev SailME := PreSailME RegisterType SailChoice.src exception"
CLASS = ("namespace Out\n\n"
         "/-- kraken-refinement post-processing (T2): the source of Sail `undefined` values.\n"
         "The model is generic over it; `⟨trivialChoiceSource⟩` recovers the original model. -/\n"
         "@[nospecialize] class SailChoice where\n  src : ChoiceSource\n\n"
         "variable [SailChoice]\n")
if OLD_M in s:
    assert s.count(OLD_M) == 1 and s.count(OLD_ME) == 1 and s.count("\nnamespace Out\n") == 1
    s = s.replace(OLD_M, NEW_M).replace(OLD_ME, NEW_ME)
    s = s.replace("\nnamespace Out\n", "\n" + CLASS, 1)
    defs.write_text(s)
assert NEW_M in s and NEW_ME in s and "@[nospecialize] class SailChoice" in s

VAR = "variable [SailChoice]\n"
for f in files + [root / "Out.lean"]:
    if f.name == "Defs.lean":
        continue
    s = f.read_text()
    if VAR in s:
        continue
    assert s.count("\nnamespace Out\n") == 1, f
    f.write_text(s.replace("\nnamespace Out\n", "\nnamespace Out\n" + VAR, 1))
left = [f.name for f in files if re.search(r"^abbrev SailME? :=.*trivialChoiceSource", f.read_text(), re.M)]
assert not left, left
outl = root / "Out.lean"
s = outl.read_text()
OLD_MAIN = "def main (_ : List String) : IO UInt32 := do\n  main_of_sail_main default"
NEW_MAIN = ("def main (_ : List String) : IO UInt32 := do\n"
            "  letI : SailChoice := ⟨trivialChoiceSource⟩  -- kraken-refinement post-processing (T2)\n"
            "  main_of_sail_main default")
if OLD_MAIN in s:
    assert s.count(OLD_MAIN) == 1
    outl.write_text(s.replace(OLD_MAIN, NEW_MAIN))
assert NEW_MAIN in outl.read_text()

# T3
spec = root / "Out" / "SpecializationV1.lean"
s = spec.read_text()
OLD_U = "def unwrapValue [Inhabited α] (x : SailM α) : α :="
NEW_U = "def unwrapValue [Inhabited α] (x : PreSailM RegisterType trivialChoiceSource exception α) : α :="
if OLD_U in s:
    assert s.count(OLD_U) == 1
    spec.write_text(s.replace(OLD_U, NEW_U))
assert NEW_U in spec.read_text()
assert sum(f.read_text().count("unwrapValue") for f in files) == 1, "unwrapValue is used"

# T4
log = root / "Out" / "Logging.lean"
s = log.read_text()
ANCHOR = "set_option match.ignoreUnusedAlts true\n"
LEGACY = "set_option backward.do.legacy true  -- kraken-refinement post-processing (T4)\n"
if LEGACY not in s:
    assert s.count(ANCHOR) == 1
    log.write_text(s.replace(ANCHOR, ANCHOR + LEGACY, 1))
assert sum(f.read_text().count("backward.do.legacy") for f in files) == 1

print(f"T1: wrapped {n_assert} asserts (50 total); T2: SailChoice in {len(files)} modules + Out.lean")
