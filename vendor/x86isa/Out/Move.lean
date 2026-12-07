import Out.Vector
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

def x86_mov_op_en_mr (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOV-OP/EN-MR"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let byte_operand? : Bool := (opcode == 0x88#8)
  let operand_size ← (( do
    (select_operand_size proc_mode byte_operand? rex_byte false prefixes false false false) ) :
    SailM Int )
  if ((((BitVec.toNatInt reg) ≥b 6) && (opcode == 0x8C#8)) : Bool)
  then (x86_model_error ":INVALID-SEGMENT-REGISTER")
  else (pure ())
  let register_var ← (( do
    if ((opcode == 0x8C#8) : Bool)
    then
      (pure (Sail.BitVec.zeroExtend
          (GetElem?.getElem! (← readReg seg_visibles)
            (← (check_range 0 5 (BitVec.toNatInt reg)))) 64))
    else (rgfi_size (bits_of_int operand_size 4) (reg_index reg rex_byte 0b10#2) rex_byte) ) : SailM
    (BitVec 64) )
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
  (x86_operand_to_reg_mem proc_mode operand_size inst_ac? false
    (Sail.BitVec.zeroExtend register_var 128) seg_reg addr rex_byte r_m mod_var)
  (write_iptr proc_mode temp_rip)

def x86_mov_op_en_rm (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOV-OP/EN-RM"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let byte_operand? : Bool := (opcode == 0x8A#8)
  let operand_size ← (( do
    (select_operand_size proc_mode byte_operand? rex_byte false prefixes false false false) ) :
    SailM Int )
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
  if ((opcode == 0x8E#8) : Bool)
  then
    (do
      if (((BitVec.toNatInt reg) ≥b 6) : Bool)
      then (x86_model_error ":INVALID-DEST-SREG")
      else (pure ())
      let selector : (BitVec 16) := (loghead_bits 16 reg_mem)
      let descriptor ← (( do (unimplemented_get_segment_descriptor (BitVec.toNatInt reg) selector)
        ) : SailM (BitVec 64) )
      (unimplemented_load_segment_reg (BitVec.toNatInt reg) selector descriptor))
  else
    (write_rgfi_size (bits_of_int operand_size 4) (reg_index reg rex_byte 0b10#2)
      (Sail.BitVec.truncate reg_mem 64) rex_byte)
  if (((← (fault ())) || (← (ms ()))) : Bool)
  then (pure ())
  else (write_iptr proc_mode temp_rip)

def x86_mov_op_en_fd (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOV-OP/EN-FD"
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let byte_operand? : Bool := (opcode == 0xA0#8)
  let operand_size ← (( do
    (select_operand_size proc_mode byte_operand? rex_byte false prefixes false false false) ) :
    SailM Int )
  let offset_size ← (( do (select_moffset_size proc_mode (some prefixes)) ) : SailM moffset_size )
  let offset ← (( do
    (rime_size proc_mode offset_size (Sail.BitVec.signExtend temp_rip 64) 1 ":X" false
      { mem_ptr? := false }) ) : SailM (sbits 64) )
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int offset_size 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let seg_reg ← (( do (select_segment_register proc_mode prefixes 0b00#2 0b000#3 sib) ) : SailM
    seg_reg_idx )
  let inst_ac? ← (( do (alignment_checking_enabled_p ()) ) : SailM Bool )
  let data ← (( do
    (rme_size proc_mode operand_size offset seg_reg ":R" inst_ac? { mem_ptr? := false }) ) : SailM
    (BitVec 256) )
  (write_rgfi_size (bits_of_int operand_size 4) 0x0#4 (Sail.BitVec.truncate data 64) rex_byte)
  (write_iptr proc_mode temp_rip)

def x86_mov_op_en_td (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOV-OP/EN-TD"
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let byte_operand? : Bool := (opcode == 0xA2#8)
  let operand_size ← (( do
    (select_operand_size proc_mode byte_operand? rex_byte false prefixes false false false) ) :
    SailM Int )
  let offset_size ← (( do (select_moffset_size proc_mode (some prefixes)) ) : SailM moffset_size )
  let offset ← (( do
    (rime_size proc_mode offset_size (Sail.BitVec.signExtend temp_rip 64) 1 ":X" false
      { mem_ptr? := false }) ) : SailM (sbits 64) )
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int offset_size 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let seg_reg ← (( do (select_segment_register proc_mode prefixes 0b00#2 0b000#3 sib) ) : SailM
    seg_reg_idx )
  let data ← (( do (rgfi_size (bits_of_int operand_size 4) 0x0#4 rex_byte) ) : SailM (BitVec 64) )
  let inst_ac? : Bool := true
  (x86_operand_to_reg_mem proc_mode operand_size inst_ac? false (Sail.BitVec.zeroExtend data 128)
    seg_reg offset rex_byte 0b000#3 0b00#2)
  (write_iptr proc_mode temp_rip)

def x86_mov_op_en_oi (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOV-OP/EN-OI"
  let byte_operand? : Bool :=
    ((176 ≤b (BitVec.toNatInt opcode)) && (((BitVec.toNatInt opcode) ≤b 183) : Bool))
  let operand_size ← (( do
    (select_operand_size proc_mode byte_operand? rex_byte false prefixes false false false) ) :
    SailM Int )
  let imm ← (( do
    (rme_size proc_mode operand_size (Sail.BitVec.signExtend temp_rip 64) 1 ":X" false
      { mem_ptr? := false }) ) : SailM (BitVec 256) )
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int operand_size 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let reg : (BitVec 3) := (Sail.BitVec.truncate (0x07#8 &&& opcode) 3)
  (write_rgfi_size (bits_of_int operand_size 4) (reg_index reg rex_byte 0b00#2)
    (Sail.BitVec.truncate imm 64) rex_byte)
  (write_iptr proc_mode temp_rip)

def x86_mov_op_en_mi (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOV-OP/EN-MI"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let byte_operand? : Bool := (opcode == 0xC6#8)
  let imm_size ← (( do
    (select_operand_size proc_mode byte_operand? rex_byte true prefixes false false false) ) : SailM
    Int )
  let reg_mem_size : Int :=
    if (((opcode == 0xC7#8) && (logbitp_bits 3 rex_byte)) : Bool)
    then 8
    else imm_size
  let (addr, increment_rip_by) ← (( do
    if ((mod_var == 0b11#2) : Bool)
    then (pure (0x0000000000000000#64, 0))
    else
      (x86_effective_addr proc_mode p4? temp_rip rex_byte r_m mod_var sib (bits_of_int imm_size 3))
    ) : SailM ((sbits 64) × Int) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let imm ← (( do
    (rme_size proc_mode imm_size (Sail.BitVec.signExtend temp_rip 64) 1 ":X" false
      { mem_ptr? := false }) ) : SailM (BitVec 256) )
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int imm_size 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let imm : (BitVec 256) :=
    if ((reg_mem_size == 8) : Bool)
    then (Sail.BitVec.zeroExtend (Sail.BitVec.signExtend (Sail.BitVec.truncate imm 32) 64) 256)
    else imm
  let inst_ac? : Bool := true
  (x86_operand_to_reg_mem proc_mode reg_mem_size inst_ac? false (Sail.BitVec.truncate imm 128)
    seg_reg addr rex_byte r_m mod_var)
  (write_iptr proc_mode temp_rip)

def x86_lea (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-LEA"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let register_size ← (( do
    (check_range 2 8
      (← (select_operand_size proc_mode false rex_byte false prefixes false false false))) ) :
    SailM Int )
  let (m, increment_rip_by) ← (( do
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
  let m : (BitVec 64) := (sail_mask 64 (trunc_signed register_size m))
  (write_rgfi_size (bits_of_int register_size 4) (reg_index reg rex_byte 0b10#2) m rex_byte)
  (write_iptr proc_mode temp_rip)

def x86_movsxd (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOVSXD"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let reg_mem_size ← (( do
    (select_operand_size proc_mode false rex_byte true prefixes false false false) ) : SailM Int )
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
  let (reg_mem, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 0 reg_mem_size inst_ac? false seg_reg p4?
      temp_rip rex_byte r_m mod_var sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let register_size : Int :=
    if ((logbitp_bits 3 rex_byte) : Bool)
    then 8
    else reg_mem_size
  let reg_mem : (BitVec 512) :=
    if ((register_size == 8) : Bool)
    then (Sail.BitVec.zeroExtend (Sail.BitVec.signExtend (Sail.BitVec.truncate reg_mem 32) 64) 512)
    else reg_mem
  (write_rgfi_size (bits_of_int register_size 4) (reg_index reg rex_byte 0b10#2)
    (Sail.BitVec.truncate reg_mem 64) rex_byte)
  (write_iptr proc_mode temp_rip)

def x86_movsx (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOVSX"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let reg_mem_size : Int :=
    if ((opcode == 0xBE#8) : Bool)
    then 1
    else 2
  let inst_ac? : Bool := true
  let (reg_mem, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 0 reg_mem_size inst_ac? false seg_reg p4?
      temp_rip rex_byte r_m mod_var sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let register_size ← (( do
    (select_operand_size proc_mode false rex_byte false prefixes false false false) ) : SailM Int )
  let reg_mem ← (( do
    match reg_mem_size with
    | 1 =>
      (pure (Sail.BitVec.zeroExtend
          (sail_mask 64
            (← (signed_bitslice (Sail.BitVec.truncate reg_mem 8) 0 (ash_left_int register_size 3))))
          512))
    | _ =>
      (do
        match register_size with
        | 2 => (pure reg_mem)
        | _ =>
          (pure (Sail.BitVec.zeroExtend
              (sail_mask 64
                (← (signed_bitslice (Sail.BitVec.truncate reg_mem 16) 0
                    (ash_left_int register_size 3)))) 512))) ) : SailM (BitVec 512) )
  (write_rgfi_size (bits_of_int register_size 4) (reg_index reg rex_byte 0b10#2)
    (Sail.BitVec.truncate reg_mem 64) rex_byte)
  (write_iptr proc_mode temp_rip)

def x86_movzx (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOVZX"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let reg_mem_size : Int :=
    if ((opcode == 0xB6#8) : Bool)
    then 1
    else 2
  let inst_ac? : Bool := true
  let (reg_mem, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 0 reg_mem_size inst_ac? false seg_reg p4?
      temp_rip rex_byte r_m mod_var sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let register_size ← (( do
    (select_operand_size proc_mode false rex_byte false prefixes false false false) ) : SailM Int )
  (write_rgfi_size (bits_of_int register_size 4) (reg_index reg rex_byte 0b10#2)
    (Sail.BitVec.truncate reg_mem 64) rex_byte)
  (write_iptr proc_mode temp_rip)

def x86_mov_control_regs_op_en_mr (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOV-CONTROL-REGS-OP/EN-MR"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let ctr_index : (BitVec 4) :=
    if (((logbitp_bits 2 rex_byte) && (reg == 0b000#3)) : Bool)
    then 0x8#4
    else (Sail.BitVec.zeroExtend reg 4)
  let operand_size : Int :=
    if ((in_64bit_mode proc_mode) : Bool)
    then 8
    else 4
  let ctr_val ← (( do (pure (GetElem?.getElem! (← readReg ctrs) (BitVec.toNatInt ctr_index))) )
    : SailM (BitVec 64) )
  let ctr_val : (BitVec 64) :=
    if ((operand_size == 4) : Bool)
    then (Sail.BitVec.zeroExtend (Sail.BitVec.truncate ctr_val 32) 64)
    else ctr_val
  (write_rgfi_size (bits_of_int operand_size 4) (reg_index r_m rex_byte 0b00#2) ctr_val rex_byte)
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let sailval ← (( do (undef_flg ()) ) : SailM (BitVec 1) )
  let new_rflags : rflagsbits := (_update_rflagsbits_cf rflags_var sailval)
  writeReg rflags new_rflags
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let sailval ← (( do (undef_flg ()) ) : SailM (BitVec 1) )
  let new_rflags : rflagsbits := (_update_rflagsbits_pf rflags_var sailval)
  writeReg rflags new_rflags
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let sailval ← (( do (undef_flg ()) ) : SailM (BitVec 1) )
  let new_rflags : rflagsbits := (_update_rflagsbits_af rflags_var sailval)
  writeReg rflags new_rflags
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let sailval ← (( do (undef_flg ()) ) : SailM (BitVec 1) )
  let new_rflags : rflagsbits := (_update_rflagsbits_zf rflags_var sailval)
  writeReg rflags new_rflags
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let sailval ← (( do (undef_flg ()) ) : SailM (BitVec 1) )
  let new_rflags : rflagsbits := (_update_rflagsbits_sf rflags_var sailval)
  writeReg rflags new_rflags
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let sailval ← (( do (undef_flg ()) ) : SailM (BitVec 1) )
  let new_rflags : rflagsbits := (_update_rflagsbits_of rflags_var sailval)
  writeReg rflags new_rflags
  (write_iptr proc_mode temp_rip)

def x86_mov_control_regs_op_en_rm (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOV-CONTROL-REGS-OP/EN-RM"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let operand_size : Int :=
    if ((in_64bit_mode proc_mode) : Bool)
    then 8
    else 4
  let reg_val ← (( do
    (rgfi_size (bits_of_int operand_size 4) (reg_index r_m rex_byte 0b00#2) rex_byte) ) : SailM
    (BitVec 64) )
  let ctr_index : (BitVec 4) :=
    if (((logbitp_bits 2 rex_byte) && (reg == 0b000#3)) : Bool)
    then 0x8#4
    else (Sail.BitVec.zeroExtend reg 4)
  let _ : Unit :=
    if (((ctr_index == 0x3#4) || ((ctr_index == 0x0#4) || (ctr_index == 0x4#4))) : Bool)
    then
      (let tlb : Unit := ()
      ())
    else ()
  (write_ctri_write (BitVec.toNatInt ctr_index) reg_val)
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let sailval ← (( do (undef_flg ()) ) : SailM (BitVec 1) )
  let new_rflags : rflagsbits := (_update_rflagsbits_cf rflags_var sailval)
  writeReg rflags new_rflags
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let sailval ← (( do (undef_flg ()) ) : SailM (BitVec 1) )
  let new_rflags : rflagsbits := (_update_rflagsbits_pf rflags_var sailval)
  writeReg rflags new_rflags
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let sailval ← (( do (undef_flg ()) ) : SailM (BitVec 1) )
  let new_rflags : rflagsbits := (_update_rflagsbits_af rflags_var sailval)
  writeReg rflags new_rflags
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let sailval ← (( do (undef_flg ()) ) : SailM (BitVec 1) )
  let new_rflags : rflagsbits := (_update_rflagsbits_zf rflags_var sailval)
  writeReg rflags new_rflags
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let sailval ← (( do (undef_flg ()) ) : SailM (BitVec 1) )
  let new_rflags : rflagsbits := (_update_rflagsbits_sf rflags_var sailval)
  writeReg rflags new_rflags
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let sailval ← (( do (undef_flg ()) ) : SailM (BitVec 1) )
  let new_rflags : rflagsbits := (_update_rflagsbits_of rflags_var sailval)
  writeReg rflags new_rflags
  (write_iptr proc_mode temp_rip)

/-- Type quantifiers: size : Nat, sailval : Nat, fuel : Int, 0 ≤ sailval, 0 ≤ size -/
def movbe_reverse_bytes_fuel (fuel : Int) (sailval : Nat) (size : Nat) : SailM Nat := do
  if ((fuel ≤b 0) : Bool)
  then (x86_model_error "recursion fuel exhausted in movbe_reverse_bytes")
  else
    (do
      if ((size == 0) : Bool)
      then (pure 0)
      else
        (nat_of_int
          (logapp (← (nat_of_int (8 *i (size -i 1))))
            (← (movbe_reverse_bytes_fuel (fuel -i 1) (← (nat_of_int (logtail_int 8 sailval)))
                (← (nat_of_int (size -i 1))))) (loghead_int 8 sailval))))
termination_by (let (fuel, _, _) := (fuel, sailval, size)
fuel).toNat

/-- Type quantifiers: size : Nat, sailval : Nat, 0 ≤ sailval, 0 ≤ size -/
def movbe_reverse_bytes (sailval : Nat) (size : Nat) : SailM Nat := do
  (movbe_reverse_bytes_fuel 1024 sailval size)

def x86_movbe_op_en_rm (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOVBE-OP/EN-RM"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let operand_size ← (( do
    (check_range 2 8
      (← (select_operand_size proc_mode false rex_byte false prefixes false false false))) ) :
    SailM Int )
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let (operand, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 0 operand_size true false seg_reg p4? temp_rip
      rex_byte r_m mod_var sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let result ← (( do (movbe_reverse_bytes (BitVec.toNatInt operand) operand_size) ) : SailM Nat )
  (write_rgfi_size (bits_of_int operand_size 4) (reg_index reg rex_byte 0b10#2)
    (bits_of_int result 64) rex_byte)
  (write_iptr proc_mode temp_rip)

def x86_movbe_op_en_mr (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOVBE-OP/EN-MR"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let operand_size ← (( do
    (check_range 2 8
      (← (select_operand_size proc_mode false rex_byte false prefixes false false false))) ) :
    SailM Int )
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let operand ← (( do
    (rgfi_size (bits_of_int operand_size 4) (reg_index reg rex_byte 0b10#2) rex_byte) ) : SailM
    (BitVec 64) )
  let result ← (( do (movbe_reverse_bytes (BitVec.toNatInt operand) operand_size) ) : SailM Nat )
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
  (x86_operand_to_reg_mem proc_mode operand_size true false (bits_of_int result 128) seg_reg addr
    rex_byte r_m mod_var)
  (write_iptr proc_mode temp_rip)

