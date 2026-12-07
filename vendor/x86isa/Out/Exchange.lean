import Out.Option
import Out.Prelude
import Out.Structures
import Out.OpcodeExt
import Out.RegisterReadersAndWriters
import Out.MemoryAccessors
import Out.ArithAndLogicSpec
import Out.TopLevelMemory
import Out.DecodingAndSpecUtils
import Out.Auxiliary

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

def x86_xchg (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-XCHG"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  if (((opcode == 0x90#8) && (! (logbitp_bits 0 rex_byte))) : Bool)
  then (write_iptr proc_mode temp_rip)
  else
    (do
      let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
      let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
      let select_byte_operand : Bool := (opcode == 0x86#8)
      let reg_mem_size ← (( do
        (select_operand_size proc_mode select_byte_operand rex_byte false prefixes false false false)
        ) : SailM Int )
      let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
        seg_reg_idx )
      let inst_ac? : Bool := true
      let (val1, increment_rip_by, addr) ← (( do
        if (((ash_int (BitVec.toNatInt opcode) (Neg.neg 4)) == 9) : Bool)
        then
          (pure ((Sail.BitVec.zeroExtend
              (← (rgfi_size (bits_of_int reg_mem_size 4) 0x0#4 rex_byte)) 512), 0, 0x0000000000000000#64))
        else
          (x86_operand_from_modr_m_and_sib_bytes proc_mode 0 reg_mem_size inst_ac? false seg_reg p4?
            temp_rip rex_byte r_m mod_var sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64))
        )
      let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
      let temp_rip ← (( do
        (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
        (sbits 48) )
      let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
      if ((is_some badlength?) : Bool)
      then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
      else (pure ())
      let rw_rd : (BitVec 3) := (Sail.BitVec.truncate (0x07#8 &&& opcode) 3)
      let val2 ← (( do
        if (((ash_int (BitVec.toNatInt opcode) (Neg.neg 4)) == 9) : Bool)
        then (rgfi_size (bits_of_int reg_mem_size 4) (reg_index rw_rd rex_byte 0b00#2) rex_byte)
        else (rgfi_size (bits_of_int reg_mem_size 4) (reg_index reg rex_byte 0b10#2) rex_byte) ) :
        SailM (BitVec 64) )
      if (((ash_int (BitVec.toNatInt opcode) (Neg.neg 4)) == 9) : Bool)
      then (write_rgfi_size (bits_of_int reg_mem_size 4) 0x0#4 val2 rex_byte)
      else
        (x86_operand_to_reg_mem proc_mode reg_mem_size inst_ac? false
          (Sail.BitVec.zeroExtend val2 128) seg_reg addr rex_byte r_m mod_var)
      if (((bits_of_int (ash_int (BitVec.toNatInt opcode) (Neg.neg 4)) 4) == 0x9#4) : Bool)
      then
        (write_rgfi_size (bits_of_int reg_mem_size 4) (reg_index rw_rd rex_byte 0b00#2)
          (Sail.BitVec.truncate val1 64) rex_byte)
      else
        (write_rgfi_size (bits_of_int reg_mem_size 4) (reg_index reg rex_byte 0b10#2)
          (Sail.BitVec.truncate val1 64) rex_byte)
      (write_iptr proc_mode temp_rip))

def x86_cmpxchg (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-CMPXCHG"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let select_byte_operand : Bool := (opcode == 0xB0#8)
  let reg_mem_size ← (( do
    (select_operand_size proc_mode select_byte_operand rex_byte false prefixes false false false) )
    : SailM Int )
  let rax_var ← (( do (rgfi_size (bits_of_int reg_mem_size 4) 0x0#4 rex_byte) ) : SailM
    (BitVec 64) )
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
  let input_rflags ← (( do readReg rflags ) : SailM rflagsbits )
  let (result, output_rflags, undefined_flags) ← (( do
    (gpr_arith_logic_spec reg_mem_size 8 rax_var (Sail.BitVec.truncate reg_mem 64) input_rflags) ) :
    SailM ((BitVec 64) × rflagsbits × rflagsbits) )
  (write_user_rflags output_rflags undefined_flags)
  if ((result == 0x0000000000000000#64) : Bool)
  then
    (do
      let register_var ← (( do
        (rgfi_size (bits_of_int reg_mem_size 4) (reg_index reg rex_byte 0b10#2) rex_byte) ) : SailM
        (BitVec 64) )
      (x86_operand_to_reg_mem proc_mode reg_mem_size inst_ac? false
        (Sail.BitVec.zeroExtend register_var 128) seg_reg addr rex_byte r_m mod_var))
  else
    (write_rgfi_size (bits_of_int reg_mem_size 4) 0x0#4 (Sail.BitVec.truncate reg_mem 64) rex_byte)
  (write_iptr proc_mode temp_rip)

def x86_one_byte_nop (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-ONE-BYTE-NOP"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  (write_iptr proc_mode temp_rip)

def x86_two_byte_nop (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-TWO-BYTE-NOP"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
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
  (write_iptr proc_mode temp_rip)

def x86_cmpxchg8b_16b (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-CMPXCHG8B/16B"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let rex_w? : Bool := (logbitp_bits 3 rex_byte)
  let reg_operand_size : Int :=
    if (rex_w? : Bool)
    then 8
    else 4
  let mem_operand_size : Int := (2 *i reg_operand_size)
  let star_ax ← (( do (rgfi_size (bits_of_int reg_operand_size 4) 0x0#4 rex_byte) ) : SailM
    (BitVec 64) )
  let star_dx ← (( do (rgfi_size (bits_of_int reg_operand_size 4) 0x2#4 rex_byte) ) : SailM
    (BitVec 64) )
  let dx_ax ← (( do
    (pure (logapp (← (nat_of_int (8 *i reg_operand_size))) (BitVec.toNatInt star_ax)
        (BitVec.toNatInt star_dx))) ) : SailM Int )
  let star_bx ← (( do (rgfi_size (bits_of_int reg_operand_size 4) 0x3#4 rex_byte) ) : SailM
    (BitVec 64) )
  let star_cx ← (( do (rgfi_size (bits_of_int reg_operand_size 4) 0x1#4 rex_byte) ) : SailM
    (BitVec 64) )
  let cx_bx ← (( do
    (pure (logapp (← (nat_of_int (8 *i reg_operand_size))) (BitVec.toNatInt star_bx)
        (BitVec.toNatInt star_cx))) ) : SailM Int )
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let (mem_operand, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 1
      (← (member_check_1_2_4_6_8_10_16_32 mem_operand_size)) true false seg_reg p4? temp_rip
      rex_byte r_m mod_var sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let compare : Bool := ((BitVec.toNatInt mem_operand) == dx_ax)
  let input_rflags ← (( do readReg rflags ) : SailM rflagsbits )
  let output_rflags : rflagsbits := (_update_rflagsbits_zf input_rflags (bool_to_bits compare))
  let undefined_flags : rflagsbits := (Mk_rflagsbits 0x00000000#32)
  (write_user_rflags output_rflags undefined_flags)
  if (compare : Bool)
  then
    (wme_size proc_mode (← (member_check_1_2_4_6_8_10_16_32 mem_operand_size)) addr seg_reg
      (bits_of_int cx_bx 128) (← (alignment_checking_enabled_p ())) { mem_ptr? := false })
  else
    (do
      (write_rgfi_size (bits_of_int reg_operand_size 4) 0x0#4
        (bits_of_int (loghead_int (8 *i reg_operand_size) (BitVec.toNatInt mem_operand)) 64)
        rex_byte)
      (write_rgfi_size (bits_of_int reg_operand_size 4) 0x2#4
        (bits_of_int (logtail_int (8 *i reg_operand_size) (BitVec.toNatInt mem_operand)) 64)
        rex_byte))
  (write_iptr proc_mode temp_rip)

