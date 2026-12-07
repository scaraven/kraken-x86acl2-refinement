import Out.Option
import Out.Prelude
import Out.Structures
import Out.OpcodeExt
import Out.RegisterReadersAndWriters
import Out.MemoryAccessors
import Out.DecodingAndSpecUtils
import Out.DivideSpec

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

def x86_div (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-DIV"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let select_byte_operand : Bool := (opcode == 0xF6#8)
  let reg_mem_size ← (( do
    (select_operand_size proc_mode select_byte_operand rex_byte false prefixes false false false) )
    : SailM Int )
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
  let (reg_mem, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 0 reg_mem_size inst_ac? false seg_reg p4?
      temp_rip rex_byte r_m mod_var sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  if ((reg_mem == 0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#512) : Bool)
  then (x86_fault "(!!FAULT-FRESH :DE NIL :DE-EXCEPTION-SOURCE-OPERAND-ZERO REG/MEM)")
  else (pure ())
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let rax_var ← (( do
    (rgfi_size
      (if (select_byte_operand : Bool)
      then 0x2#4
      else (bits_of_int reg_mem_size 4)) 0x0#4 rex_byte) ) : SailM (BitVec 64) )
  let rdx_var ← (( do
    if (select_byte_operand : Bool)
    then (pure 0x0000000000000000#64)
    else (rgfi_size (bits_of_int reg_mem_size 4) 0x2#4 rex_byte) ) : SailM (BitVec 64) )
  let dividend : Int :=
    if (select_byte_operand : Bool)
    then (BitVec.toNatInt rax_var)
    else
      (changeSlice_int (BitVec.toNatInt rax_var) (ash_left_int reg_mem_size 3)
        (ash_left_int reg_mem_size 3) (BitVec.toNatInt rdx_var))
  let (overflow?, quotient, remainder) : (Bool × (BitVec 128) × (BitVec 64)) :=
    (div_spec reg_mem_size (bits_of_int dividend 128) (Sail.BitVec.truncate reg_mem 64))
  if (overflow? : Bool)
  then (x86_model_error ":UNSIGNED-DIVIDE-ERROR-OVERFLOW")
  else (pure ())
  match reg_mem_size with
  | 1 =>
    (do
      let result : (BitVec 128) :=
        (changeSlice_bits quotient 8 8 (Sail.BitVec.truncate remainder 8))
      (write_rgfi_size 0x2#4 0x0#4 (Sail.BitVec.truncate result 64) rex_byte))
  | _ =>
    (do
      (write_rgfi_size (bits_of_int reg_mem_size 4) 0x0#4 (Sail.BitVec.truncate quotient 64)
        rex_byte)
      (write_rgfi_size (bits_of_int reg_mem_size 4) 0x2#4 remainder rex_byte))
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

def x86_idiv (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-IDIV"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let select_byte_operand : Bool := (opcode == 0xF6#8)
  let reg_mem_size ← (( do
    (select_operand_size proc_mode select_byte_operand rex_byte false prefixes false false false) )
    : SailM Int )
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
  let (reg_mem, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 0 reg_mem_size inst_ac? false seg_reg p4?
      temp_rip rex_byte r_m mod_var sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  if ((reg_mem == 0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#512) : Bool)
  then (x86_fault "(!!FAULT-FRESH :DE NIL :DE-EXCEPTION-SOURCE-OPERAND-ZERO REG/MEM)")
  else (pure ())
  let temp_rip ← (( do
    (pure (Sail.BitVec.signExtend
        (← (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48))) 49)) ) :
    SailM (sbits 49) )
  let badlength? : (Option Int) :=
    (check_instruction_length start_rip (Sail.BitVec.truncate temp_rip 48) 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let rax_var ← (( do
    (rgfi_size
      (if (select_byte_operand : Bool)
      then 0x2#4
      else (bits_of_int reg_mem_size 4)) 0x0#4 rex_byte) ) : SailM (BitVec 64) )
  let rdx_var ← (( do
    if (select_byte_operand : Bool)
    then (pure 0x0000000000000000#64)
    else (rgfi_size (bits_of_int reg_mem_size 4) 0x2#4 rex_byte) ) : SailM (BitVec 64) )
  let dividend : Int :=
    if (select_byte_operand : Bool)
    then (BitVec.toNatInt rax_var)
    else
      (changeSlice_int (BitVec.toNatInt rax_var) (ash_left_int reg_mem_size 3)
        (ash_left_int reg_mem_size 3) (BitVec.toNatInt rdx_var))
  let (overflow?, quotient, remainder) : (Bool × (BitVec 64) × (BitVec 64)) :=
    (idiv_spec reg_mem_size (bits_of_int dividend 128) (Sail.BitVec.truncate reg_mem 64))
  if (overflow? : Bool)
  then (x86_model_error ":UNSIGNED-DIVIDE-ERROR-OVERFLOW")
  else (pure ())
  match reg_mem_size with
  | 1 =>
    (do
      let result : (BitVec 64) := (changeSlice_bits quotient 8 8 (Sail.BitVec.truncate remainder 8))
      (write_rgfi_size 0x2#4 0x0#4 result rex_byte))
  | _ =>
    (do
      (write_rgfi_size (bits_of_int reg_mem_size 4) 0x0#4 quotient rex_byte)
      (write_rgfi_size (bits_of_int reg_mem_size 4) 0x2#4 remainder rex_byte))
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
  (write_iptr proc_mode (Sail.BitVec.truncate temp_rip 48))

