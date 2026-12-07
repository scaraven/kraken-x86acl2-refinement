import Out.Option
import Out.Prelude
import Out.Structures
import Out.OpcodeExt
import Out.RegisterReadersAndWriters
import Out.MemoryAccessors
import Out.TopLevelMemory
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

def pshufd (src : (BitVec 128)) (order : (BitVec 8)) : Int :=
  let order : (BitVec 8) := (loghead_bits 8 order)
  (logapp 32 (logtail_int (32 *i (BitVec.toNatInt (loghead_bits 2 order))) (BitVec.toNatInt src))
    (logapp 32
      (logtail_int (32 *i (loghead_int 2 (logtail_int 2 (BitVec.toNatInt order))))
        (BitVec.toNatInt src))
      (logapp 32
        (logtail_int (32 *i (loghead_int 2 (logtail_int 2 (logtail_int 2 (BitVec.toNatInt order)))))
          (BitVec.toNatInt src))
        (logapp 32
          (logtail_int
            (32 *i (loghead_int 2
                (logtail_int 2 (logtail_int 2 (logtail_int 2 (BitVec.toNatInt order))))))
            (BitVec.toNatInt src)) 0))))

def pshufw (src : (BitVec 64)) (order : (BitVec 8)) : Int :=
  let src : (BitVec 128) := (Sail.BitVec.zeroExtend src 128)
  let order : (BitVec 8) := (loghead_bits 8 order)
  (logapp 16 (logtail_int (16 *i (BitVec.toNatInt (loghead_bits 2 order))) (BitVec.toNatInt src))
    (logapp 16
      (logtail_int (16 *i (loghead_int 2 (logtail_int 2 (BitVec.toNatInt order))))
        (BitVec.toNatInt src))
      (logapp 16
        (logtail_int (16 *i (loghead_int 2 (logtail_int 2 (logtail_int 2 (BitVec.toNatInt order)))))
          (BitVec.toNatInt src))
        (logapp 16
          (logtail_int
            (16 *i (loghead_int 2
                (logtail_int 2 (logtail_int 2 (logtail_int 2 (BitVec.toNatInt order))))))
            (BitVec.toNatInt src)) 0))))

def x86_pshufd (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-PSHUFD"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let operand_size : Int := 16
  let dst_index : (BitVec 4) := (reg_index reg rex_byte 0b10#2)
  let inst_ac? : Bool := true
  let (src, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 1 operand_size inst_ac? false seg_reg p4?
      temp_rip rex_byte r_m mod_var sib 0b001#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let src : (BitVec 128) := (Sail.BitVec.truncate src 128)
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int increment_rip_by 48)) ) :
    SailM (sbits 48) )
  let imm ← (( do
    (pure (Sail.BitVec.truncate
        (← (rme_size proc_mode 1 (Sail.BitVec.signExtend temp_rip 64) 1 ":X" false
            { mem_ptr? := false })) 8)) ) : SailM (BitVec 8) )
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip 0x000000000001#48) ) : SailM (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let result : Int := (pshufd src imm)
  (write_xmmi_size (bits_of_int operand_size 5) dst_index (← (nat_of_int result)))
  (write_iptr proc_mode temp_rip)

def x86_pshuflw (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-PSHUFLW"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let operand_size : Int := 16
  let dst_index : (BitVec 4) := (reg_index reg rex_byte 0b10#2)
  let inst_ac? : Bool := true
  let (src, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 1 operand_size inst_ac? false seg_reg p4?
      temp_rip rex_byte r_m mod_var sib 0b001#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let src : (BitVec 128) := (Sail.BitVec.truncate src 128)
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int increment_rip_by 48)) ) :
    SailM (sbits 48) )
  let imm ← (( do
    (pure (Sail.BitVec.truncate
        (← (rme_size proc_mode 1 (Sail.BitVec.signExtend temp_rip 64) 1 ":X" false
            { mem_ptr? := false })) 8)) ) : SailM (BitVec 8) )
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip 0x000000000001#48) ) : SailM (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let result : Int :=
    (logapp 64 (pshufw (loghead_bits 64 src) imm) (logtail_int 64 (BitVec.toNatInt src)))
  (write_xmmi_size (bits_of_int operand_size 5) dst_index (← (nat_of_int result)))
  (write_iptr proc_mode temp_rip)

def x86_pshufhw (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-PSHUFHW"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let operand_size : Int := 16
  let dst_index : (BitVec 4) := (reg_index reg rex_byte 0b10#2)
  let inst_ac? : Bool := true
  let (src, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 1 operand_size inst_ac? false seg_reg p4?
      temp_rip rex_byte r_m mod_var sib 0b001#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let src : (BitVec 128) := (Sail.BitVec.truncate src 128)
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int increment_rip_by 48)) ) :
    SailM (sbits 48) )
  let imm ← (( do
    (pure (Sail.BitVec.truncate
        (← (rme_size proc_mode 1 (Sail.BitVec.signExtend temp_rip 64) 1 ":X" false
            { mem_ptr? := false })) 8)) ) : SailM (BitVec 8) )
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip 0x000000000001#48) ) : SailM (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let result : Int :=
    (logapp 64 (BitVec.toNatInt (loghead_bits 64 src))
      (pshufw (bits_of_int (logtail_int 64 (BitVec.toNatInt src)) 64) imm))
  (write_xmmi_size (bits_of_int operand_size 5) dst_index (← (nat_of_int result)))
  (write_iptr proc_mode temp_rip)

