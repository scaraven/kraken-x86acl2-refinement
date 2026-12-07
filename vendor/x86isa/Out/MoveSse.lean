import Out.Option
import Out.Prelude
import Out.Structures
import Out.OpcodeExt
import Out.RegisterReadersAndWriters
import Out.MemoryAccessors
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

def x86_movq_to_xmm_mem (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOVQ-TO-XMM/MEM"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let xmm_index : (BitVec 4) := (reg_index reg rex_byte 0b10#2)
  let xmm ← (( do (pure (Sail.BitVec.truncate (← (xmmi_size 0b01000#5 xmm_index)) 64)) ) : SailM
    (BitVec 64) )
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let (addr, increment_rip_by) ← (( do
    if ((mod_var == 0b11#2) : Bool)
    then (pure (0x0000000000000000#64, 0))
    else (x86_effective_addr proc_mode p4? temp_rip rex_byte r_m mod_var sib 0b000#3) ) : SailM
    ((sbits 64) × Int) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let inst_ac? : Bool := true
  (x86_operand_to_xmm_mem proc_mode
    (if ((mod_var == 0b11#2) : Bool)
    then 16
    else 8) inst_ac? (Sail.BitVec.zeroExtend xmm 128) seg_reg addr rex_byte r_m mod_var)
  (write_iptr proc_mode temp_rip)

def x86_movq_from_xmm_mem (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOVQ-FROM-XMM/MEM"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let xmm_index : (BitVec 4) := (reg_index reg rex_byte 0b10#2)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
  let (xmm_mem, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 1 8 inst_ac? false seg_reg p4? temp_rip
      rex_byte r_m mod_var sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int increment_rip_by 48)) ) :
    SailM (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  (write_xmmi_size 0b10000#5 xmm_index (BitVec.toNatInt xmm_mem))
  (write_iptr proc_mode temp_rip)

def x86_movd_movq_to_xmm (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOVD/MOVQ-TO-XMM"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let operand_size : Int :=
    if ((logbitp_bits 3 rex_byte) : Bool)
    then 8
    else 4
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
  let (reg_mem, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 0 operand_size inst_ac? false seg_reg p4?
      temp_rip rex_byte r_m mod_var sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  (write_xmmi_size 0b10000#5 (reg_index reg rex_byte 0b10#2) (BitVec.toNatInt reg_mem))
  (write_iptr proc_mode temp_rip)

def x86_movd_movq_from_xmm (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOVD/MOVQ-FROM-XMM"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let operand_size : Int :=
    if ((logbitp_bits 3 rex_byte) : Bool)
    then 8
    else 4
  let register_var ← (( do
    (xmmi_size (bits_of_int operand_size 5) (reg_index reg rex_byte 0b10#2)) ) : SailM (BitVec 128)
    )
  let (addr, increment_rip_by) ← (( do
    if ((mod_var == 0b11#2) : Bool)
    then (pure (0x0000000000000000#64, 0))
    else (x86_effective_addr proc_mode p4? temp_rip rex_byte r_m mod_var sib 0b000#3) ) : SailM
    ((sbits 64) × Int) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let inst_ac? : Bool := true
  (x86_operand_to_reg_mem proc_mode operand_size inst_ac? false register_var seg_reg addr rex_byte
    r_m mod_var)
  (write_iptr proc_mode temp_rip)

def x86_movdqa_to_xmm (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOVDQA-TO-XMM"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let xmm_index : (BitVec 4) := (reg_index reg rex_byte 0b10#2)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let operand_size : Int := 16
  let inst_ac? : Bool := true
  let (xmm_mem, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 1 operand_size inst_ac? false seg_reg p4?
      temp_rip rex_byte r_m mod_var sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let xmm_mem : (BitVec 128) := (Sail.BitVec.truncate xmm_mem 128)
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  (write_xmmi_size (bits_of_int operand_size 5) xmm_index (BitVec.toNatInt xmm_mem))
  (write_iptr proc_mode temp_rip)

def x86_movdqa_from_xmm (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOVDQA-FROM-XMM"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let xmm_index : (BitVec 4) := (reg_index reg rex_byte 0b10#2)
  let xmm ← (( do (xmmi_size 0b10000#5 xmm_index) ) : SailM (BitVec 128) )
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let operand_size : Int := 16
  let (addr, increment_rip_by) ← (( do
    if ((mod_var == 0b11#2) : Bool)
    then (pure (0x0000000000000000#64, 0))
    else (x86_effective_addr proc_mode p4? temp_rip rex_byte r_m mod_var sib 0b000#3) ) : SailM
    ((sbits 64) × Int) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let inst_ac? : Bool := true
  (x86_operand_to_xmm_mem proc_mode operand_size inst_ac? xmm seg_reg addr rex_byte r_m mod_var)
  (write_iptr proc_mode temp_rip)

/-- Type quantifiers: sp_dp : Nat, 0 ≤ sp_dp ∧ sp_dp ≤ 1 -/
def x86_movss_movsd_op_en_rm (sp_dp : Nat) (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOVSS/MOVSD-OP/EN-RM"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let operand_size : Int :=
    if ((sp_dp == 1) : Bool)
    then 8
    else 4
  let xmm_index : (BitVec 4) := (reg_index reg rex_byte 0b10#2)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
  let (xmm_mem, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 1 operand_size inst_ac? false seg_reg p4?
      temp_rip rex_byte r_m mod_var sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int increment_rip_by 48)) ) :
    SailM (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let operand_size : Int :=
    if ((mod_var == 0b11#2) : Bool)
    then operand_size
    else 16
  (write_xmmi_size (bits_of_int operand_size 5) xmm_index (BitVec.toNatInt xmm_mem))
  (write_iptr proc_mode temp_rip)

/-- Type quantifiers: sp_dp : Nat, 0 ≤ sp_dp ∧ sp_dp ≤ 1 -/
def x86_movss_movsd_op_en_mr (sp_dp : Nat) (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOVSS/MOVSD-OP/EN-MR"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let operand_size : Int :=
    if ((sp_dp == 1) : Bool)
    then 8
    else 4
  let xmm_index : (BitVec 4) := (reg_index reg rex_byte 0b10#2)
  let xmm ← (( do (xmmi_size (bits_of_int operand_size 5) xmm_index) ) : SailM (BitVec 128) )
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let (addr, increment_rip_by) ← (( do
    if ((mod_var == 0b11#2) : Bool)
    then (pure (0x0000000000000000#64, 0))
    else (x86_effective_addr proc_mode p4? temp_rip rex_byte r_m mod_var sib 0b000#3) ) : SailM
    ((sbits 64) × Int) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let inst_ac? : Bool := true
  (x86_operand_to_xmm_mem proc_mode operand_size inst_ac? xmm seg_reg addr rex_byte r_m mod_var)
  (write_iptr proc_mode temp_rip)

def x86_movaps_movapd_op_en_rm (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOVAPS/MOVAPD-OP/EN-RM"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let xmm_index : (BitVec 4) := (reg_index reg rex_byte 0b10#2)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
  let (xmm_mem, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 1 16 inst_ac? false seg_reg p4? temp_rip
      rex_byte r_m mod_var sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let xmm_mem : (BitVec 128) := (Sail.BitVec.truncate xmm_mem 128)
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int increment_rip_by 48)) ) :
    SailM (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  (write_xmmi_size 0b10000#5 xmm_index (BitVec.toNatInt xmm_mem))
  (write_iptr proc_mode temp_rip)

def x86_movaps_movapd_op_en_mr (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOVAPS/MOVAPD-OP/EN-MR"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let xmm_index : (BitVec 4) := (reg_index reg rex_byte 0b10#2)
  let xmm ← (( do (xmmi_size 0b10000#5 xmm_index) ) : SailM (BitVec 128) )
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let (addr, increment_rip_by) ← (( do
    if ((mod_var == 0b11#2) : Bool)
    then (pure (0x0000000000000000#64, 0))
    else (x86_effective_addr proc_mode p4? temp_rip rex_byte r_m mod_var sib 0b000#3) ) : SailM
    ((sbits 64) × Int) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let inst_ac? : Bool := true
  (x86_operand_to_xmm_mem proc_mode 16 inst_ac? xmm seg_reg addr rex_byte r_m mod_var)
  (write_iptr proc_mode temp_rip)

def x86_movups_movupd_movdqu_op_en_rm (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOVUPS/MOVUPD/MOVDQU-OP/EN-RM"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let xmm_index : (BitVec 4) := (reg_index reg rex_byte 0b10#2)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
  let (xmm_mem, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 1 16 inst_ac? false seg_reg p4? temp_rip
      rex_byte r_m mod_var sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let xmm_mem : (BitVec 128) := (Sail.BitVec.truncate xmm_mem 128)
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int increment_rip_by 48)) ) :
    SailM (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  (write_xmmi_size 0b10000#5 xmm_index (BitVec.toNatInt xmm_mem))
  (write_iptr proc_mode temp_rip)

def x86_movups_movupd_movdqu_op_en_mr (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOVUPS/MOVUPD/MOVDQU-OP/EN-MR"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let xmm_index : (BitVec 4) := (reg_index reg rex_byte 0b10#2)
  let xmm ← (( do (xmmi_size 0b10000#5 xmm_index) ) : SailM (BitVec 128) )
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let (addr, increment_rip_by) ← (( do
    if ((mod_var == 0b11#2) : Bool)
    then (pure (0x0000000000000000#64, 0))
    else (x86_effective_addr proc_mode p4? temp_rip rex_byte r_m mod_var sib 0b000#3) ) : SailM
    ((sbits 64) × Int) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let inst_ac? : Bool := true
  (x86_operand_to_xmm_mem proc_mode 16 inst_ac? xmm seg_reg addr rex_byte r_m mod_var)
  (write_iptr proc_mode temp_rip)

def x86_movlps_movlpd_op_en_rm (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOVLPS/MOVLPD-OP/EN-RM"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let xmm_index : (BitVec 4) := (reg_index reg rex_byte 0b10#2)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
  let (mem, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 1 8 inst_ac? false seg_reg p4? temp_rip
      rex_byte r_m mod_var sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let mem : (BitVec 64) := (Sail.BitVec.truncate mem 64)
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int increment_rip_by 48)) ) :
    SailM (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  (write_xmmi_size 0b01000#5 xmm_index (BitVec.toNatInt mem))
  (write_iptr proc_mode temp_rip)

def x86_movlps_movlpd_op_en_mr (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOVLPS/MOVLPD-OP/EN-MR"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let xmm_index : (BitVec 4) := (reg_index reg rex_byte 0b10#2)
  let xmm ← (( do (pure (Sail.BitVec.truncate (← (xmmi_size 0b01000#5 xmm_index)) 64)) ) : SailM
    (BitVec 64) )
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let (addr, increment_rip_by) ← (( do
    (x86_effective_addr proc_mode p4? temp_rip rex_byte r_m mod_var sib 0b000#3) ) : SailM
    ((sbits 64) × Int) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let inst_ac? : Bool := true
  (x86_operand_to_xmm_mem proc_mode 8 inst_ac? (Sail.BitVec.zeroExtend xmm 128) seg_reg addr
    rex_byte r_m mod_var)
  (write_iptr proc_mode temp_rip)

def x86_movhps_movhpd_op_en_rm (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOVHPS/MOVHPD-OP/EN-RM"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let xmm_index : (BitVec 4) := (reg_index reg rex_byte 0b10#2)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
  let (mem, increment_rip_by, v_addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 1 8 inst_ac? false seg_reg p4? temp_rip
      rex_byte r_m mod_var sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let mem : (BitVec 64) := (Sail.BitVec.truncate mem 64)
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int increment_rip_by 48)) ) :
    SailM (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let low_qword ← (( do (pure (Sail.BitVec.truncate (← (xmmi_size 0b01000#5 xmm_index)) 64)) ) :
    SailM (BitVec 64) )
  let result : (BitVec 128) := (mem +++ low_qword)
  (write_xmmi_size 0b10000#5 xmm_index (BitVec.toNatInt result))
  (write_iptr proc_mode temp_rip)

def x86_movhps_movhpd_op_en_mr (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOVHPS/MOVHPD-OP/EN-MR"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let xmm_index : (BitVec 4) := (reg_index reg rex_byte 0b10#2)
  let xmm ← (( do (xmmi_size 0b10000#5 xmm_index) ) : SailM (BitVec 128) )
  let high_qword : (BitVec 64) := (Sail.BitVec.extractLsb xmm 127 64)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let (addr, increment_rip_by) ← (( do
    (x86_effective_addr proc_mode p4? temp_rip rex_byte r_m mod_var sib 0b000#3) ) : SailM
    ((sbits 64) × Int) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let inst_ac? : Bool := true
  (x86_operand_to_xmm_mem proc_mode 8 inst_ac? (Sail.BitVec.zeroExtend high_qword 128) seg_reg addr
    rex_byte r_m mod_var)
  (write_iptr proc_mode temp_rip)

def x86_movhlps_sse (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOVHLPS-SSE"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let operand_size : Int := 16
  let xmm1_index : (BitVec 4) := (reg_index reg rex_byte 0b10#2)
  let xmm2_index : (BitVec 4) := (reg_index r_m rex_byte 0b00#2)
  let xmm2 ← (( do (xmmi_size (bits_of_int operand_size 5) xmm2_index) ) : SailM (BitVec 128) )
  let high_qword : (BitVec 64) := (Sail.BitVec.extractLsb xmm2 127 64)
  (write_xmmi_size 0b01000#5 xmm1_index (BitVec.toNatInt high_qword))
  (write_iptr proc_mode temp_rip)

def x86_movlhps_sse (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOVLHPS-SSE"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let operand_size : Int := 16
  let xmm1_index : (BitVec 4) := (reg_index reg rex_byte 0b10#2)
  let xmm1 ← (( do (xmmi_size (bits_of_int operand_size 5) xmm1_index) ) : SailM (BitVec 128) )
  let xmm2_index : (BitVec 4) := (reg_index r_m rex_byte 0b00#2)
  let xmm2 ← (( do (xmmi_size (bits_of_int operand_size 5) xmm2_index) ) : SailM (BitVec 128) )
  let low_qword : (BitVec 64) := (Sail.BitVec.extractLsb xmm2 63 0)
  let new_xmm1 : (BitVec 128) := (changeSlice_bits xmm1 64 64 low_qword)
  (write_xmmi_size (bits_of_int operand_size 5) xmm1_index (BitVec.toNatInt new_xmm1))
  (write_iptr proc_mode temp_rip)

def x86_movddup_sse (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOVDDUP-SSE"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let xmm_index : (BitVec 4) := (reg_index reg rex_byte 0b10#2)
  let inst_ac? : Bool := true
  let (sailval, increment_rip_by, _) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 1 8 inst_ac? false seg_reg p4? temp_rip
      rex_byte r_m mod_var sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let sailval : (BitVec 64) := (Sail.BitVec.truncate sailval 64)
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int increment_rip_by 48)) ) :
    SailM (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let dup_val : Int :=
    (logior_int (ash_left_int (BitVec.toNatInt sailval) 64) (BitVec.toNatInt sailval))
  (write_xmmi_size 0b10000#5 xmm_index (← (nat_of_int dup_val)))
  (write_iptr proc_mode temp_rip)

def x86_movmskps_sse (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOVMSKPS-SSE"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let xmm_index : (BitVec 4) := (reg_index reg rex_byte 0b10#2)
  let reg_index_var : (BitVec 4) := (reg_index r_m rex_byte 0b00#2)
  let src ← (( do (xmmi_size 0b10000#5 xmm_index) ) : SailM (BitVec 128) )
  let sign0 : (BitVec 1) := (logbit_bits 31 src)
  let sign1 : (BitVec 1) := (logbit_bits 63 src)
  let sign2 : (BitVec 1) := (logbit_bits 95 src)
  let sign3 : (BitVec 1) := (logbit_bits 127 src)
  let dst : (BitVec 4) :=
    (bits_of_int
      (logapp 1 (BitVec.toNatInt sign0)
        (logapp 1 (BitVec.toNatInt sign1)
          (logapp 1 (BitVec.toNatInt sign2) (logapp 1 (BitVec.toNatInt sign3) 0)))) 4)
  (wr64 reg_index_var (Sail.BitVec.zeroExtend dst 64))
  (write_iptr proc_mode temp_rip)

def x86_movmskpd_sse (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOVMSKPD-SSE"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let xmm_index : (BitVec 4) := (reg_index reg rex_byte 0b10#2)
  let reg_index_var : (BitVec 4) := (reg_index r_m rex_byte 0b00#2)
  let src ← (( do (xmmi_size 0b10000#5 xmm_index) ) : SailM (BitVec 128) )
  let sign0 : (BitVec 1) := (logbit_bits 63 src)
  let sign1 : (BitVec 1) := (logbit_bits 127 src)
  let dst : (BitVec 2) :=
    (bits_of_int (logapp 1 (BitVec.toNatInt sign0) (logapp 1 (BitVec.toNatInt sign1) 0)) 2)
  (wr64 reg_index_var (Sail.BitVec.zeroExtend dst 64))
  (write_iptr proc_mode temp_rip)

