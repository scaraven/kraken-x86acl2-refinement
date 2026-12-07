import Out.Vector
import Out.Prelude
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

def x86_cbw_cwd_cdqe (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-CBW/CWD/CDQE"
  let register_size ← (( do
    (select_operand_size proc_mode false rex_byte false prefixes false false false) ) : SailM Int )
  let src_size ← (( do (check_range 1 4 (ash_int register_size (Neg.neg 1))) ) : SailM Nat )
  let src ← (( do
    (pure (Sail.BitVec.truncate (← (rgfi_size (bits_of_int src_size 4) 0x0#4 rex_byte)) 32)) ) :
    SailM (BitVec 32) )
  let dst ← (( do
    if ((logbitp_bits
         (← (check_range 0 32 ((← (check_range 0 32 (ash_left_int src_size 3))) -i 1))) src) : Bool)
    then
      (pure (sail_mask 64
          (trunc_signed register_size
            (match src_size with
            | 1 => (Sail.BitVec.signExtend (Sail.BitVec.truncate src 8) 32)
            | 2 => (Sail.BitVec.signExtend (Sail.BitVec.truncate src 16) 32)
            | _ => src : (sbits 32)))))
    else (pure (Sail.BitVec.zeroExtend src 64)) ) : SailM (BitVec 64) )
  (write_rgfi_size (bits_of_int register_size 4) 0x0#4 dst rex_byte)
  (write_iptr proc_mode temp_rip)

def x86_cwd_cdq_cqo (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-CWD/CDQ/CQO"
  let src_size ← (( do
    (select_operand_size proc_mode false rex_byte false prefixes false false false) ) : SailM Int )
  let src ← (( do (rgfi_size (bits_of_int src_size 4) 0x0#4 rex_byte) ) : SailM (BitVec 64) )
  let rdx_var : (BitVec 64) :=
    if ((logbitp_bits ((ash_left_int src_size 3) -i 1) src) : Bool)
    then (sail_mask 64 (trunc src_size 0xFFFFFFFFFFFFFFFF#64))
    else 0x0000000000000000#64
  (write_rgfi_size (bits_of_int src_size 4) 0x2#4 rdx_var rex_byte)
  (write_iptr proc_mode temp_rip)

