module

public import Kraken.X64.Semantics
import all KrakenRunnerX64

/-!
# The fuzz runner's `evalEffects`, made callable

`evalEffects` (`KrakenRunnerX64.lean:104-108`, fork 6930e39c) is private to the runner's module.
This module re-exports the real (partial) function under a public name; it is not a copy.
-/

public section

namespace Lockstep3

/-- Kraken's runner `evalEffects`, called by name (not a mirror). -/
def runnerEvalEffects (h : UInt64) (sawUndef : Bool) (es : Effects) : Option (MachineData × Bool) :=
  evalEffects h sawUndef es

end Lockstep3
