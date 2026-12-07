import Out.Prelude
import Out.OpcodeExt
import Out.TopLevelMemory
import Out.DecodingAndSpecUtils
import Out.PrefixModrmSibDecoding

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

/-- Type quantifiers: cnt : Nat, fuel : Int, 0 ≤ cnt ∧ cnt ≤ 15 -/
def get_prefixes_fuel (fuel : Int) (proc_mode : proc_mode) (start_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (cnt : Nat) : SailM ((BitVec 52) × (BitVec 8)) := do
  if ((fuel ≤b 0) : Bool)
  then (x86_model_error "recursion fuel exhausted in get_prefixes")
  else
    (do
      if ((cnt == 0) : Bool)
      then (pure (prefixes, rex_byte))
      else
        (do
          let ctx : String := "get-prefixes"
          let byte ← (( do (rme08 proc_mode (Sail.BitVec.signExtend start_rip 64) 1 ":X") ) :
            SailM (BitVec 8) )
          let prefix_byte_group_code : Int := (get_one_byte_prefix_array_code byte)
          match prefix_byte_group_code with
          | 0 =>
            (do
              let rex? : Bool :=
                ((in_64bit_mode proc_mode) && ((bits_of_int
                      (ash_int (BitVec.toNatInt byte) (Neg.neg 4)) 4) == 0x4#4))
              if (rex? : Bool)
              then
                (do
                  let next_rip ← (( do (add_to_iptr proc_mode start_rip 0x000000000001#48) ) :
                    SailM (sbits 48) )
                  let (elem0, elem1) ← (( do
                    (get_prefixes_fuel (fuel -i 1) proc_mode next_rip prefixes byte
                      (← (check_range 0 15 (cnt -i 1)))) ) : SailM (Out.prefixes × (BitVec 8)) )
                  (pure (elem0, elem1)))
              else
                (let prefixes : Out.prefixes := (_update_prefixes_nxt prefixes byte)
                (pure ((_update_prefixes_num prefixes (bits_of_int (15 -i cnt) 4)), rex_byte))))
          | 1 =>
            (do
              let next_rip ← (( do (add_to_iptr proc_mode start_rip 0x000000000001#48) ) : SailM
                (sbits 48) )
              let prefixes : Out.prefixes :=
                if ((byte == 0xF0#8) : Bool)
                then (_update_prefixes_lck prefixes byte)
                else (_update_prefixes_rep prefixes byte)
              let (elem0, elem1) ← (( do
                (get_prefixes_fuel (fuel -i 1) proc_mode next_rip prefixes 0x00#8
                  (← (check_range 0 15 (cnt -i 1)))) ) : SailM (Out.prefixes × (BitVec 8)) )
              (pure (elem0, elem1)))
          | 2 =>
            (do
              let next_rip ← (( do (add_to_iptr proc_mode start_rip 0x000000000001#48) ) : SailM
                (sbits 48) )
              if ((((in_64bit_mode proc_mode) && ((byte == 0x64#8) || (byte == 0x65#8))) || (! (in_64bit_mode
                       proc_mode))) : Bool)
              then
                (do
                  let (elem0, elem1) ← (( do
                    (get_prefixes_fuel (fuel -i 1) proc_mode next_rip
                      (_update_prefixes_seg prefixes byte) 0x00#8
                      (← (check_range 0 15 (cnt -i 1)))) ) : SailM (Out.prefixes × (BitVec 8)) )
                  (pure (elem0, elem1)))
              else
                (do
                  let (elem0, elem1) ← (( do
                    (get_prefixes_fuel (fuel -i 1) proc_mode next_rip prefixes 0x00#8
                      (← (check_range 0 15 (cnt -i 1)))) ) : SailM (Out.prefixes × (BitVec 8)) )
                  (pure (elem0, elem1))))
          | 3 =>
            (do
              let next_rip ← (( do (add_to_iptr proc_mode start_rip 0x000000000001#48) ) : SailM
                (sbits 48) )
              let (elem0, elem1) ← (( do
                (get_prefixes_fuel (fuel -i 1) proc_mode next_rip
                  (_update_prefixes_opr prefixes byte) 0x00#8 (← (check_range 0 15 (cnt -i 1)))) )
                : SailM (Out.prefixes × (BitVec 8)) )
              (pure (elem0, elem1)))
          | 4 =>
            (do
              let next_rip ← (( do (add_to_iptr proc_mode start_rip 0x000000000001#48) ) : SailM
                (sbits 48) )
              let (elem0, elem1) ← (( do
                (get_prefixes_fuel (fuel -i 1) proc_mode next_rip
                  (_update_prefixes_adr prefixes byte) 0x00#8 (← (check_range 0 15 (cnt -i 1)))) )
                : SailM (Out.prefixes × (BitVec 8)) )
              (pure (elem0, elem1)))
          | _ => (pure (prefixes, rex_byte))))
termination_by (let (fuel, _, _, _, _, _) := (fuel, proc_mode, start_rip, prefixes, rex_byte, cnt)
fuel).toNat

/-- Type quantifiers: cnt : Nat, 0 ≤ cnt ∧ cnt ≤ 15 -/
def get_prefixes (proc_mode : proc_mode) (start_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (cnt : Nat) : SailM ((BitVec 52) × (BitVec 8)) := do
  (get_prefixes_fuel 1024 proc_mode start_rip prefixes rex_byte cnt)

