/-
The two semantics, imported as-is.
- Kraken (kevaundray fork 6930e39c): `step1`, `Eventually`, `Effects.All`, `Host`.
- x86isa model (vendor/x86isa, generic over `Out.SailChoice`): `x86_fetch_decode_execute`.
-/
import Kraken.X64.OmniSemantics
import Kraken.X64.WP.Host
import Out.Step
