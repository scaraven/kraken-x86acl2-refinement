import Kraken.X64.Semantics

/-!
# Stage P5 (round 4): Boolean classifier of `S_adx` (light: imports only Kraken)

`adxB` mirrors `S_adx` (`Sim/Forms/Adx.lean`). Soundness: `Sim/Forms/Adx/Sound.lean`.
-/

namespace KrakenRefinement.Sim.Adx.Classify

/-- `adcx`/`adox` at 64 and 32 bits, register source (any address-size tag) or memory source at
address size 64. -/
def adxB : Instr → Bool
  | .regular _ .W64 (.adcx (.low _ .W64) (.reg (.low _ .W64))) => true
  | .regular _ .W32 (.adcx (.low _ .W32) (.reg (.low _ .W32))) => true
  | .regular _ .W64 (.adox (.low _ .W64) (.reg (.low _ .W64))) => true
  | .regular _ .W32 (.adox (.low _ .W32) (.reg (.low _ .W32))) => true
  | .regular .W64 .W64 (.adcx (.low _ .W64) (.mem _)) => true
  | .regular .W64 .W32 (.adcx (.low _ .W32) (.mem _)) => true
  | .regular .W64 .W64 (.adox (.low _ .W64) (.mem _)) => true
  | .regular .W64 .W32 (.adox (.low _ .W32) (.mem _)) => true
  | _ => false

end KrakenRefinement.Sim.Adx.Classify
