import Out.Option
import Out.Prelude
import Out.Structures
import Out.OpcodeExt
import Out.RegisterReadersAndWriters
import Out.MemoryAccessors
import Out.TopLevelMemory
import Out.DecodingAndSpecUtils
import Out.MultiplySpec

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

def x86_mul (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MUL"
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
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let rax_var ← (( do (rgfi_size (bits_of_int reg_mem_size 4) 0x0#4 rex_byte) ) : SailM
    (BitVec 64) )
  let (product_high, product_low, product) : ((BitVec 64) × (BitVec 64) × (BitVec 128)) :=
    (mul_spec reg_mem_size rax_var (Sail.BitVec.truncate reg_mem 64))
  match reg_mem_size with
  | 1 => (write_rgfi_size 0x2#4 0x0#4 (Sail.BitVec.truncate product 64) rex_byte)
  | _ =>
    (do
      (write_rgfi_size (bits_of_int reg_mem_size 4) 0x0#4 product_low rex_byte)
      (write_rgfi_size (bits_of_int reg_mem_size 4) 0x2#4 product_high rex_byte))
  if ((product_high == 0x0000000000000000#64) : Bool)
  then
    (do
      let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
      let new_rflags : rflagsbits := (_update_rflagsbits_cf rflags_var 0#1)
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
      let new_rflags : rflagsbits := (_update_rflagsbits_of rflags_var 0#1)
      writeReg rflags new_rflags)
  else
    (do
      let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
      let new_rflags : rflagsbits := (_update_rflagsbits_cf rflags_var 1#1)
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
      let new_rflags : rflagsbits := (_update_rflagsbits_of rflags_var 1#1)
      writeReg rflags new_rflags)
  (write_iptr proc_mode temp_rip)

def x86_imul_op_en_m (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-IMUL-OP/EN-M"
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
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let rax_var ← (( do (rgfi_size (bits_of_int reg_mem_size 4) 0x0#4 rex_byte) ) : SailM
    (BitVec 64) )
  let (product_high, product_low, product, cf_and_of) : ((BitVec 64) × (BitVec 64) × (BitVec 128) × (BitVec 1)) :=
    (imul_spec reg_mem_size rax_var (Sail.BitVec.truncate reg_mem 64))
  match reg_mem_size with
  | 1 => (write_rgfi_size 0x2#4 0x0#4 (Sail.BitVec.truncate product 64) rex_byte)
  | _ =>
    (do
      (write_rgfi_size (bits_of_int reg_mem_size 4) 0x0#4 product_low rex_byte)
      (write_rgfi_size (bits_of_int reg_mem_size 4) 0x2#4 product_high rex_byte))
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let new_rflags : rflagsbits := (_update_rflagsbits_cf rflags_var cf_and_of)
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
  let new_rflags : rflagsbits := (_update_rflagsbits_of rflags_var cf_and_of)
  writeReg rflags new_rflags
  (write_iptr proc_mode temp_rip)

def x86_imul_op_en_rm (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-IMUL-OP/EN-RM"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let reg_mem_size ← (( do
    (select_operand_size proc_mode false rex_byte false prefixes false false false) ) : SailM Int )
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
  let register_var ← (( do
    (rgfi_size (bits_of_int reg_mem_size 4) (reg_index reg rex_byte 0b10#2) rex_byte) ) : SailM
    (BitVec 64) )
  let (product_high, product_low, product, cf_and_of) : ((BitVec 64) × (BitVec 64) × (BitVec 128) × (BitVec 1)) :=
    (imul_spec reg_mem_size (Sail.BitVec.truncate reg_mem 64) register_var)
  (write_rgfi_size (bits_of_int reg_mem_size 4) (reg_index reg rex_byte 0b10#2) product_low rex_byte)
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let new_rflags : rflagsbits := (_update_rflagsbits_cf rflags_var cf_and_of)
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
  let new_rflags : rflagsbits := (_update_rflagsbits_of rflags_var cf_and_of)
  writeReg rflags new_rflags
  (write_iptr proc_mode temp_rip)

def x86_imul_op_en_rmi (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-IMUL-OP/EN-RMI"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let reg_mem_size ← (( do
    (select_operand_size proc_mode false rex_byte false prefixes false false false) ) : SailM Int )
  let imm_size : Int :=
    if ((opcode == 0x6B#8) : Bool)
    then 1
    else
      (if ((reg_mem_size == 2) : Bool)
      then 2
      else 4)
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
  let (reg_mem, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 0 reg_mem_size inst_ac? false seg_reg p4?
      temp_rip rex_byte r_m mod_var sib (bits_of_int imm_size 3)) ) : SailM
    ((BitVec 512) × Int × (sbits 64)) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let imm ← (( do
    (pure (Sail.BitVec.truncate
        (← (rme_size proc_mode imm_size (Sail.BitVec.signExtend temp_rip 64) 1 ":X" false
            { mem_ptr? := false })) 32)) ) : SailM (BitVec 32) )
  let imm ← (( do
    (pure (loghead_int (8 *i reg_mem_size)
        (← (binary_logext (8 *i imm_size) (BitVec.toNatInt imm))))) ) : SailM Int )
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int imm_size 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let (product_high, product_low, product, cf_and_of) : ((BitVec 64) × (BitVec 64) × (BitVec 128) × (BitVec 1)) :=
    (imul_spec reg_mem_size (Sail.BitVec.truncate reg_mem 64) (bits_of_int imm 64))
  (write_rgfi_size (bits_of_int reg_mem_size 4) (reg_index reg rex_byte 0b10#2) product_low rex_byte)
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let new_rflags : rflagsbits := (_update_rflagsbits_cf rflags_var cf_and_of)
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
  let new_rflags : rflagsbits := (_update_rflagsbits_of rflags_var cf_and_of)
  writeReg rflags new_rflags
  (write_iptr proc_mode temp_rip)

def x86_mulx (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (vex_prefixes : (BitVec 24)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MULX"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let n64_bit_mode? : Bool := (in_64bit_mode proc_mode)
  let operand_size : Int :=
    if ((n64_bit_mode? && ((vex_get_w vex_prefixes) == 1#1)) : Bool)
    then 8
    else 4
  let rex_byte ← (( do
    if (n64_bit_mode? : Bool)
    then (rex_byte_from_vex_prefixes vex_prefixes)
    else (pure 0) ) : SailM Int )
  let (src2, increment_rip_by, _) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 0 operand_size true false seg_reg p4? temp_rip
      (bits_of_int rex_byte 8) r_m mod_var sib 0b000#3) ) : SailM
    ((BitVec 512) × Int × (sbits 64)) )
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int increment_rip_by 48)) ) :
    SailM (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let src1 ← (( do (rgfi_size (bits_of_int operand_size 4) 0x2#4 (bits_of_int rex_byte 8)) ) :
    SailM (BitVec 64) )
  let (product_high, product_low, _) : ((BitVec 64) × (BitVec 64) × (BitVec 128)) :=
    (mul_spec operand_size src1 (Sail.BitVec.truncate src2 64))
  let low_reg ← (( do (pure (vex_vvvv_reg_index (← (vex_get_vvvv vex_prefixes)))) ) : SailM
    (BitVec 4) )
  let low_reg : (BitVec 4) :=
    if (n64_bit_mode? : Bool)
    then low_reg
    else (Sail.BitVec.zeroExtend (loghead_bits 3 low_reg) 4)
  (write_rgfi_size (bits_of_int operand_size 4) low_reg product_low (bits_of_int rex_byte 8))
  (write_rgfi_size (bits_of_int operand_size 4) (reg_index reg (bits_of_int rex_byte 8) 0b10#2)
    product_high (bits_of_int rex_byte 8))
  (write_iptr proc_mode temp_rip)

