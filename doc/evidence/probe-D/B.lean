import Out
open Lean Meta Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions Register
#eval show MetaM Unit from do
  for n in [``x86_fetch_decode_execute, ``one_byte_opcode_execute, ``x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g, ``rb, ``get_prefixes_fuel, ``Out.Functions.x86_fetch_decode_execute] do
    try
      let ci ← getConstInfo n
      match ci.value? with
      | some v => IO.println s!"{n}: value size {v.approxDepth} depth, {(← (pure v.sizeWithoutSharing))} nodes (no sharing)"
      | none => IO.println s!"{n}: no value (opaque/WF?) kind"
    catch _ => IO.println s!"{n}: not found"
#print axioms x86_fetch_decode_execute
