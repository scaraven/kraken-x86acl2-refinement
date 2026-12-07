import Out.Option
import Out.Prelude
import Out.Structures
import Out.OpcodeExt
import Out.RegisterReadersAndWriters
import Out.DecodingAndSpecUtils

set_option maxHeartbeats 1_000_000_000
set_option maxRecDepth 1_000_000
set_option linter.unusedVariables false
set_option match.ignoreUnusedAlts true

open Sail
open Sail.ConcurrencyInterfaceV1

namespace Out
variable [SailChoice]

open ConcurrencyInterfaceV1

namespace Functions

open write_kind
open trans_kind
open regfp
open read_kind
open proc_mode
open option
open niafp
open instruction_kind
open exception
open diafp
open cache_op_kind
open barrier_kind
open a64_barrier_type
open a64_barrier_domain
open Register

def x86_vzeroupper (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (vex_prefixes : (BitVec 24)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-VZEROUPPER"
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  if ((! ((← (vex_get_l vex_prefixes)) == 0#1)) : Bool)
  then (x86_fault "(!!FAULT-FRESH :UD NIL :VZEROUPPER 'VEX.L 1)")
  else (pure ())
  let _2_pow_128_1 : Int := ((2 ^i 128) -i 1)
  let zmm0 ← (( do (zmmi_size 0b1000000#7 0b00000#5) ) : SailM (BitVec 512) )
  let zmm1 ← (( do (zmmi_size 0b1000000#7 0b00001#5) ) : SailM (BitVec 512) )
  let zmm2 ← (( do (zmmi_size 0b1000000#7 0b00010#5) ) : SailM (BitVec 512) )
  let zmm3 ← (( do (zmmi_size 0b1000000#7 0b00011#5) ) : SailM (BitVec 512) )
  let zmm4 ← (( do (zmmi_size 0b1000000#7 0b00100#5) ) : SailM (BitVec 512) )
  let zmm5 ← (( do (zmmi_size 0b1000000#7 0b00101#5) ) : SailM (BitVec 512) )
  let zmm6 ← (( do (zmmi_size 0b1000000#7 0b00110#5) ) : SailM (BitVec 512) )
  let zmm7 ← (( do (zmmi_size 0b1000000#7 0b00111#5) ) : SailM (BitVec 512) )
  (write_zmmi_size 0b1000000#7 0b00000#5
    (← (nat_of_int (logand_int (BitVec.toNatInt zmm0) _2_pow_128_1))) { regtype := 4 })
  (write_zmmi_size 0b1000000#7 0b00001#5
    (← (nat_of_int (logand_int (BitVec.toNatInt zmm1) _2_pow_128_1))) { regtype := 4 })
  (write_zmmi_size 0b1000000#7 0b00010#5
    (← (nat_of_int (logand_int (BitVec.toNatInt zmm2) _2_pow_128_1))) { regtype := 4 })
  (write_zmmi_size 0b1000000#7 0b00011#5
    (← (nat_of_int (logand_int (BitVec.toNatInt zmm3) _2_pow_128_1))) { regtype := 4 })
  (write_zmmi_size 0b1000000#7 0b00100#5
    (← (nat_of_int (logand_int (BitVec.toNatInt zmm4) _2_pow_128_1))) { regtype := 4 })
  (write_zmmi_size 0b1000000#7 0b00101#5
    (← (nat_of_int (logand_int (BitVec.toNatInt zmm5) _2_pow_128_1))) { regtype := 4 })
  (write_zmmi_size 0b1000000#7 0b00110#5
    (← (nat_of_int (logand_int (BitVec.toNatInt zmm6) _2_pow_128_1))) { regtype := 4 })
  (write_zmmi_size 0b1000000#7 0b00111#5
    (← (nat_of_int (logand_int (BitVec.toNatInt zmm7) _2_pow_128_1))) { regtype := 4 })
  if ((in_64bit_mode proc_mode) : Bool)
  then
    (do
      let zmm8 ← (( do (zmmi_size 0b1000000#7 0b01000#5) ) : SailM (BitVec 512) )
      let zmm9 ← (( do (zmmi_size 0b1000000#7 0b01001#5) ) : SailM (BitVec 512) )
      let zmm10 ← (( do (zmmi_size 0b1000000#7 0b01010#5) ) : SailM (BitVec 512) )
      let zmm11 ← (( do (zmmi_size 0b1000000#7 0b01011#5) ) : SailM (BitVec 512) )
      let zmm12 ← (( do (zmmi_size 0b1000000#7 0b01100#5) ) : SailM (BitVec 512) )
      let zmm13 ← (( do (zmmi_size 0b1000000#7 0b01101#5) ) : SailM (BitVec 512) )
      let zmm14 ← (( do (zmmi_size 0b1000000#7 0b01110#5) ) : SailM (BitVec 512) )
      let zmm15 ← (( do (zmmi_size 0b1000000#7 0b01111#5) ) : SailM (BitVec 512) )
      (write_zmmi_size 0b1000000#7 0b01000#5
        (← (nat_of_int (logand_int (BitVec.toNatInt zmm8) _2_pow_128_1))) { regtype := 4 })
      (write_zmmi_size 0b1000000#7 0b01001#5
        (← (nat_of_int (logand_int (BitVec.toNatInt zmm9) _2_pow_128_1))) { regtype := 4 })
      (write_zmmi_size 0b1000000#7 0b01010#5
        (← (nat_of_int (logand_int (BitVec.toNatInt zmm10) _2_pow_128_1))) { regtype := 4 })
      (write_zmmi_size 0b1000000#7 0b01011#5
        (← (nat_of_int (logand_int (BitVec.toNatInt zmm11) _2_pow_128_1))) { regtype := 4 })
      (write_zmmi_size 0b1000000#7 0b01100#5
        (← (nat_of_int (logand_int (BitVec.toNatInt zmm12) _2_pow_128_1))) { regtype := 4 })
      (write_zmmi_size 0b1000000#7 0b01101#5
        (← (nat_of_int (logand_int (BitVec.toNatInt zmm13) _2_pow_128_1))) { regtype := 4 })
      (write_zmmi_size 0b1000000#7 0b01110#5
        (← (nat_of_int (logand_int (BitVec.toNatInt zmm14) _2_pow_128_1))) { regtype := 4 })
      (write_zmmi_size 0b1000000#7 0b01111#5
        (← (nat_of_int (logand_int (BitVec.toNatInt zmm15) _2_pow_128_1))) { regtype := 4 }))
  else (pure ())
  (write_iptr proc_mode temp_rip)

