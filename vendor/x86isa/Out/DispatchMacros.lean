import Out.Prelude
import Out.Structures
import Out.OpcodeExt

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

def chk_exc_fn (decode_context : String) (type_id : String) (feature_flags : (List String)) (proc_mode : proc_mode) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  if (((decode_context == ":VEX") && (((0xF3#8 == (_get_prefixes_rep prefixes)) || (0xF2#8 == (_get_prefixes_rep
               prefixes))) || ((0x66#8 == (_get_prefixes_opr prefixes)) || ((! (rex_byte == 0x00#8)) || (! ((in_64bit_mode
                   proc_mode) || ((in_compatibility_mode proc_mode) || (in_protected_mode proc_mode)))))))) : Bool)
  then (x86_fault "(:ud)")
  else
    (do
      if (((type_id == ":TYPE-VEX-GPR") || (type_id == ":TYPE-13")) : Bool)
      then
        (do
          if (((feature_flags_fn feature_flags) == 0) : Bool)
          then (x86_fault "(:ud)")
          else (pure ()))
      else
        (do
          if (((_get_cr0bits_ts
                 (Mk_cr0bits (loghead_bits 32 (GetElem?.getElem! (← readReg ctrs) 0)))) == 1#1) : Bool)
          then (x86_fault "(:nm)")
          else
            (do
              if (((! (in_list type_id [":TYPE-22-7", ":TYPE-22-8", ":TYPE-22-9"])) && ((_get_cr4bits_osfxsr
                       (Mk_cr4bits
                         (Sail.BitVec.zeroExtend
                           (loghead_bits 22 (GetElem?.getElem! (← readReg ctrs) 4)) 33))) == 0#1)) : Bool)
              then (x86_fault "(:ud)")
              else
                (do
                  if ((((_get_cr0bits_em
                           (Mk_cr0bits (loghead_bits 32 (GetElem?.getElem! (← readReg ctrs) 0)))) == 1#1) || ((0xF0#8 == (_get_prefixes_lck
                             prefixes)) || ((feature_flags_fn feature_flags) == 0))) : Bool)
                  then (x86_fault "(:ud)")
                  else (pure ())))))

