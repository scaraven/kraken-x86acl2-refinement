import Out.Flow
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

def x86_bt_0f_a3 (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-BT-0F-A3"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? ← (( do (alignment_checking_enabled_p ()) ) : SailM Bool )
  let operand_size ← (( do
    (select_operand_size proc_mode false rex_byte false prefixes false false false) ) : SailM Int )
  let bitoffset ← (( do
    (rgfi_size (bits_of_int operand_size 4) (reg_index reg rex_byte 0b10#2) rex_byte) ) : SailM
    (BitVec 64) )
  let (addr, increment_rip_by) ← (( do
    if ((mod_var == 0b11#2) : Bool)
    then (pure (0x0000000000000000#64, 0))
    else
      (do
        let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
        (x86_effective_addr proc_mode p4? temp_rip rex_byte r_m mod_var sib 0b000#3)) ) : SailM
    ((sbits 64) × Int) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let (bitoffset, bitbase) ← (( do
    if ((mod_var == 0b11#2) : Bool)
    then
      (pure ((mod (BitVec.toNatInt bitoffset) (ash_left_int operand_size 3)), (Sail.BitVec.zeroExtend
          (← (rgfi_size (bits_of_int operand_size 4) (reg_index r_m rex_byte 0b00#2) rex_byte))
          256)))
    else
      (do
        let bitoffset_int : (sbits 64) :=
          match operand_size with
          | 1 => (Sail.BitVec.signExtend (Sail.BitVec.truncate bitoffset 8) 64)
          | 2 => (Sail.BitVec.signExtend (Sail.BitVec.truncate bitoffset 16) 64)
          | 4 => (Sail.BitVec.signExtend (Sail.BitVec.truncate bitoffset 32) 64)
          | _ => bitoffset
        let bitnumber : Int := (mod (BitVec.toInt bitoffset_int) 8)
        let byte_addr : Int := ((BitVec.toInt addr) +i (floor2 (BitVec.toInt bitoffset_int) 8))
        let byte ← (( do
          if ((← (signed_byte_p_int 64 byte_addr)) : Bool)
          then
            (rme_size proc_mode 1 (bits_of_int byte_addr 64) seg_reg ":R" inst_ac?
              { mem_ptr? := false })
          else (x86_model_error "EFFECTIVE-ADDRESS-ERROR") ) : SailM (BitVec 256) )
        (pure (bitnumber, byte))) ) : SailM (Int × (BitVec 256)) )
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let new_rflags : rflagsbits := (_update_rflagsbits_cf rflags_var (logbit_bits bitoffset bitbase))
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
  let new_rflags : rflagsbits := (_update_rflagsbits_sf rflags_var sailval)
  writeReg rflags new_rflags
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let sailval ← (( do (undef_flg ()) ) : SailM (BitVec 1) )
  let new_rflags : rflagsbits := (_update_rflagsbits_of rflags_var sailval)
  writeReg rflags new_rflags
  (write_iptr proc_mode temp_rip)

def x86_bts_0f_ab (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-BTS-0F-AB"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? ← (( do (alignment_checking_enabled_p ()) ) : SailM Bool )
  let operand_size ← (( do
    (select_operand_size proc_mode false rex_byte false prefixes false false false) ) : SailM Int )
  let bitoffset ← (( do
    (rgfi_size (bits_of_int operand_size 4) (reg_index reg rex_byte 0b10#2) rex_byte) ) : SailM
    (BitVec 64) )
  let (addr, increment_rip_by) ← (( do
    if ((mod_var == 0b11#2) : Bool)
    then (pure (0x0000000000000000#64, 0))
    else
      (do
        let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
        (x86_effective_addr proc_mode p4? temp_rip rex_byte r_m mod_var sib 0b000#3)) ) : SailM
    ((sbits 64) × Int) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let (bitoffset, bitbase, byte_addr) ← (( do
    if ((mod_var == 0b11#2) : Bool)
    then
      (pure ((mod (BitVec.toNatInt bitoffset) (ash_left_int operand_size 3)), (Sail.BitVec.zeroExtend
          (← (rgfi_size (bits_of_int operand_size 4) (reg_index r_m rex_byte 0b00#2) rex_byte))
          256), (← do
          (undefined_int ()))))
    else
      (do
        let bitoffset_int : (sbits 64) :=
          match operand_size with
          | 1 => (Sail.BitVec.signExtend (Sail.BitVec.truncate bitoffset 8) 64)
          | 2 => (Sail.BitVec.signExtend (Sail.BitVec.truncate bitoffset 16) 64)
          | 4 => (Sail.BitVec.signExtend (Sail.BitVec.truncate bitoffset 32) 64)
          | _ => bitoffset
        let bitnumber : Int := (mod (BitVec.toInt bitoffset_int) 8)
        let byte_addr : Int := ((BitVec.toInt addr) +i (floor2 (BitVec.toInt bitoffset_int) 8))
        let byte ← (( do
          if ((← (signed_byte_p_int 64 byte_addr)) : Bool)
          then
            (rme_size proc_mode 1 (bits_of_int byte_addr 64) seg_reg ":R" inst_ac?
              { mem_ptr? := false })
          else (x86_model_error "EFFECTIVE-ADDRESS-ERROR") ) : SailM (BitVec 256) )
        (pure (bitnumber, byte, byte_addr))) ) : SailM (Int × (BitVec 256) × Int) )
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let new_rflags : rflagsbits := (_update_rflagsbits_cf rflags_var (logbit_bits bitoffset bitbase))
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
  let new_rflags : rflagsbits := (_update_rflagsbits_sf rflags_var sailval)
  writeReg rflags new_rflags
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let sailval ← (( do (undef_flg ()) ) : SailM (BitVec 1) )
  let new_rflags : rflagsbits := (_update_rflagsbits_of rflags_var sailval)
  writeReg rflags new_rflags
  let sailval : Int := (changeSlice_int (BitVec.toNatInt bitbase) bitoffset 1 1)
  if ((mod_var == 0b11#2) : Bool)
  then
    (write_rgfi_size (bits_of_int operand_size 4) (reg_index r_m rex_byte 0b00#2)
      (bits_of_int sailval 64) rex_byte)
  else
    (wme_size proc_mode 1 (bits_of_int byte_addr 64) seg_reg
      (bits_of_int (loghead_int 8 sailval) 128) inst_ac? { mem_ptr? := false })
  (write_iptr proc_mode temp_rip)

def x86_btr_0f_b3 (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-BTR-0F-B3"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? ← (( do (alignment_checking_enabled_p ()) ) : SailM Bool )
  let operand_size ← (( do
    (select_operand_size proc_mode false rex_byte false prefixes false false false) ) : SailM Int )
  let bitoffset ← (( do
    (rgfi_size (bits_of_int operand_size 4) (reg_index reg rex_byte 0b10#2) rex_byte) ) : SailM
    (BitVec 64) )
  let (addr, increment_rip_by) ← (( do
    if ((mod_var == 0b11#2) : Bool)
    then (pure (0x0000000000000000#64, 0))
    else
      (do
        let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
        (x86_effective_addr proc_mode p4? temp_rip rex_byte r_m mod_var sib 0b000#3)) ) : SailM
    ((sbits 64) × Int) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let (bitoffset, bitbase, byte_addr) ← (( do
    if ((mod_var == 0b11#2) : Bool)
    then
      (pure ((mod (BitVec.toNatInt bitoffset) (ash_left_int operand_size 3)), (Sail.BitVec.zeroExtend
          (← (rgfi_size (bits_of_int operand_size 4) (reg_index r_m rex_byte 0b00#2) rex_byte))
          256), (← do
          (undefined_int ()))))
    else
      (do
        let bitoffset_int : (sbits 64) :=
          match operand_size with
          | 1 => (Sail.BitVec.signExtend (Sail.BitVec.truncate bitoffset 8) 64)
          | 2 => (Sail.BitVec.signExtend (Sail.BitVec.truncate bitoffset 16) 64)
          | 4 => (Sail.BitVec.signExtend (Sail.BitVec.truncate bitoffset 32) 64)
          | _ => bitoffset
        let bitnumber : Int := (mod (BitVec.toInt bitoffset_int) 8)
        let byte_addr : Int := ((BitVec.toInt addr) +i (floor2 (BitVec.toInt bitoffset_int) 8))
        let byte ← (( do
          if ((← (signed_byte_p_int 64 byte_addr)) : Bool)
          then
            (rme_size proc_mode 1 (bits_of_int byte_addr 64) seg_reg ":R" inst_ac?
              { mem_ptr? := false })
          else (x86_model_error "EFFECTIVE-ADDRESS-ERROR") ) : SailM (BitVec 256) )
        (pure (bitnumber, byte, byte_addr))) ) : SailM (Int × (BitVec 256) × Int) )
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let new_rflags : rflagsbits := (_update_rflagsbits_cf rflags_var (logbit_bits bitoffset bitbase))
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
  let new_rflags : rflagsbits := (_update_rflagsbits_sf rflags_var sailval)
  writeReg rflags new_rflags
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let sailval ← (( do (undef_flg ()) ) : SailM (BitVec 1) )
  let new_rflags : rflagsbits := (_update_rflagsbits_of rflags_var sailval)
  writeReg rflags new_rflags
  let sailval : Int := (changeSlice_int (BitVec.toNatInt bitbase) bitoffset 1 0)
  if ((mod_var == 0b11#2) : Bool)
  then
    (write_rgfi_size (bits_of_int operand_size 4) (reg_index r_m rex_byte 0b00#2)
      (bits_of_int sailval 64) rex_byte)
  else
    (wme_size proc_mode 1 (bits_of_int byte_addr 64) seg_reg
      (bits_of_int (loghead_int 8 sailval) 128) inst_ac? { mem_ptr? := false })
  (write_iptr proc_mode temp_rip)

def x86_btc_0f_bb (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-BTC-0F-BB"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? ← (( do (alignment_checking_enabled_p ()) ) : SailM Bool )
  let operand_size ← (( do
    (select_operand_size proc_mode false rex_byte false prefixes false false false) ) : SailM Int )
  let bitoffset ← (( do
    (rgfi_size (bits_of_int operand_size 4) (reg_index reg rex_byte 0b10#2) rex_byte) ) : SailM
    (BitVec 64) )
  let (addr, increment_rip_by) ← (( do
    if ((mod_var == 0b11#2) : Bool)
    then (pure (0x0000000000000000#64, 0))
    else
      (do
        let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
        (x86_effective_addr proc_mode p4? temp_rip rex_byte r_m mod_var sib 0b000#3)) ) : SailM
    ((sbits 64) × Int) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let (bitoffset, bitbase, byte_addr) ← (( do
    if ((mod_var == 0b11#2) : Bool)
    then
      (pure ((mod (BitVec.toNatInt bitoffset) (ash_left_int operand_size 3)), (Sail.BitVec.zeroExtend
          (← (rgfi_size (bits_of_int operand_size 4) (reg_index r_m rex_byte 0b00#2) rex_byte))
          256), (← do
          (undefined_int ()))))
    else
      (do
        let bitoffset_int : (sbits 64) :=
          match operand_size with
          | 1 => (Sail.BitVec.signExtend (Sail.BitVec.truncate bitoffset 8) 64)
          | 2 => (Sail.BitVec.signExtend (Sail.BitVec.truncate bitoffset 16) 64)
          | 4 => (Sail.BitVec.signExtend (Sail.BitVec.truncate bitoffset 32) 64)
          | _ => bitoffset
        let bitnumber : Int := (mod (BitVec.toInt bitoffset_int) 8)
        let byte_addr : Int := ((BitVec.toInt addr) +i (floor2 (BitVec.toInt bitoffset_int) 8))
        let byte ← (( do
          if ((← (signed_byte_p_int 64 byte_addr)) : Bool)
          then
            (rme_size proc_mode 1 (bits_of_int byte_addr 64) seg_reg ":R" inst_ac?
              { mem_ptr? := false })
          else (x86_model_error "EFFECTIVE-ADDRESS-ERROR") ) : SailM (BitVec 256) )
        (pure (bitnumber, byte, byte_addr))) ) : SailM (Int × (BitVec 256) × Int) )
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let new_rflags : rflagsbits := (_update_rflagsbits_cf rflags_var (logbit_bits bitoffset bitbase))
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
  let new_rflags : rflagsbits := (_update_rflagsbits_sf rflags_var sailval)
  writeReg rflags new_rflags
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let sailval ← (( do (undef_flg ()) ) : SailM (BitVec 1) )
  let new_rflags : rflagsbits := (_update_rflagsbits_of rflags_var sailval)
  writeReg rflags new_rflags
  let sailval : Int :=
    (changeSlice_int (BitVec.toNatInt bitbase) bitoffset 1
      (b_not (BitVec.toNatInt (logbit_bits bitoffset bitbase))))
  if ((mod_var == 0b11#2) : Bool)
  then
    (write_rgfi_size (bits_of_int operand_size 4) (reg_index r_m rex_byte 0b00#2)
      (bits_of_int sailval 64) rex_byte)
  else
    (wme_size proc_mode 1 (bits_of_int byte_addr 64) seg_reg
      (bits_of_int (loghead_int 8 sailval) 128) inst_ac? { mem_ptr? := false })
  (write_iptr proc_mode temp_rip)

def x86_bt_bts_btr_btc_0f_ba (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-BT/BTS/BTR/BTC-0F-BA"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let operand_size ← (( do
    (select_operand_size proc_mode false rex_byte false prefixes false false false) ) : SailM Int )
  let log2_operand_size : Int :=
    match operand_size with
    | 1 => 0
    | 2 => 1
    | 4 => 2
    | _ => 3
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
  let (bitbase, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 0 operand_size inst_ac? false seg_reg p4?
      temp_rip rex_byte r_m mod_var sib 0b001#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let bitoffset ← (( do (rme08 proc_mode (Sail.BitVec.signExtend temp_rip 64) 1 ":X") ) : SailM
    (BitVec 8) )
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip 0x000000000001#48) ) : SailM (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let bitoffset ← (( do
    (check_range 0 64 (loghead_int (log2_operand_size +i 3) (BitVec.toNatInt bitoffset))) ) : SailM
    Nat )
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let new_rflags : rflagsbits := (_update_rflagsbits_cf rflags_var (logbit_bits bitoffset bitbase))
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
  let new_rflags : rflagsbits := (_update_rflagsbits_sf rflags_var sailval)
  writeReg rflags new_rflags
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let sailval ← (( do (undef_flg ()) ) : SailM (BitVec 1) )
  let new_rflags : rflagsbits := (_update_rflagsbits_of rflags_var sailval)
  writeReg rflags new_rflags
  if (((reg == 0b101#3) || ((reg == 0b110#3) || (reg == 0b111#3))) : Bool)
  then
    (x86_operand_to_reg_mem proc_mode operand_size inst_ac? false
      (bits_of_int
        (changeSlice_int (BitVec.toNatInt bitbase) bitoffset 1
          (← do
            let v_76 := reg
            if ((eq_bits_nat v_76 5) : Bool)
            then (pure 1)
            else
              (do
                if ((eq_bits_nat v_76 6) : Bool)
                then (pure 0)
                else
                  (do
                    if ((eq_bits_nat v_76 7) : Bool)
                    then (pure (b_not (BitVec.toNatInt (logbit_bits bitoffset bitbase))))
                    else
                      (do
                        (assert false "Pattern match failure at ./bit.sail:314.130-318.1")
                        throw Error.Exit))))) 128) seg_reg addr rex_byte r_m mod_var)
  else (pure ())
  (write_iptr proc_mode temp_rip)

/-- Type quantifiers: n : Nat, fuel : Int, 0 ≤ n -/
def bsr_fuel (fuel : Int) (n : Nat) : SailM Nat := do
  if ((fuel ≤b 0) : Bool)
  then (x86_model_error "recursion fuel exhausted in bsr")
  else
    (do
      (assert ((n ≥b 0) && (! (0 == n))) "./bit.sail:328.46-328.47")
      if ((n == 1) : Bool)
      then (pure 0)
      else (nat_of_int (1 +i (← (bsr_fuel (fuel -i 1) (← (nat_of_int (logtail_int 1 n))))))))
termination_by (let (fuel, _) := (fuel, n)
fuel).toNat

/-- Type quantifiers: n : Nat, 0 ≤ n -/
def bsr (n : Nat) : SailM Nat := do
  (bsr_fuel 1024 n)

def x86_bsr (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-BSR"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let operand_size ← (( do
    (select_operand_size proc_mode false rex_byte false prefixes false false false) ) : SailM Int )
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
  let (source, increment_rip_by, addr) ← (( do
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
  if ((source == 0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#512) : Bool)
  then (pure ())
  else
    (write_rgfi_size (bits_of_int operand_size 4) (reg_index reg rex_byte 0b10#2)
      (bits_of_int (← (bsr (BitVec.toNatInt source))) 64) rex_byte)
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let new_rflags : rflagsbits :=
    (_update_rflagsbits_zf rflags_var
      (if ((source == 0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#512) : Bool)
      then 1#1
      else 0#1))
  writeReg rflags new_rflags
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
  let new_rflags : rflagsbits := (_update_rflagsbits_sf rflags_var sailval)
  writeReg rflags new_rflags
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let sailval ← (( do (undef_flg ()) ) : SailM (BitVec 1) )
  let new_rflags : rflagsbits := (_update_rflagsbits_of rflags_var sailval)
  writeReg rflags new_rflags
  (write_iptr proc_mode temp_rip)

/-- Type quantifiers: x : Nat, index : Nat, fuel : Int, 0 ≤ index, 0 ≤ x -/
def bsf_fuel (fuel : Int) (index : Nat) (x : Nat) : SailM Nat := do
  if ((fuel ≤b 0) : Bool)
  then (x86_model_error "recursion fuel exhausted in bsf")
  else
    (do
      if ((x == 0) : Bool)
      then (pure 0)
      else
        (do
          if (((loghead_int 1 x) == 1) : Bool)
          then (pure index)
          else
            (bsf_fuel (fuel -i 1) (← (nat_of_int (1 +i index)))
              (← (nat_of_int (logtail_int 1 x))))))
termination_by (let (fuel, _, _) := (fuel, index, x)
fuel).toNat

/-- Type quantifiers: x : Nat, index : Nat, 0 ≤ index, 0 ≤ x -/
def bsf (index : Nat) (x : Nat) : SailM Nat := do
  (bsf_fuel 1024 index x)

def x86_bsf (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-BSF"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let operand_size ← (( do
    (check_range 2 8
      (← (select_operand_size proc_mode false rex_byte false prefixes false false false))) ) :
    SailM Int )
  let rgf_index : (BitVec 4) := (reg_index reg rex_byte 0b10#2)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
  let (reg_mem, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 0 operand_size inst_ac? false seg_reg p4?
      temp_rip rex_byte r_m mod_var sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int increment_rip_by 48)) ) :
    SailM (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  (write_iptr proc_mode temp_rip)
  let zf : Int :=
    if ((reg_mem == 0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#512) : Bool)
    then 1
    else 0
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let new_rflags : rflagsbits := (_update_rflagsbits_zf rflags_var (bits_of_int zf 1))
  writeReg rflags new_rflags
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let sailval ← (( do (undef_flg ()) ) : SailM (BitVec 1) )
  let new_rflags : rflagsbits := (_update_rflagsbits_cf rflags_var sailval)
  writeReg rflags new_rflags
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let sailval ← (( do (undef_flg ()) ) : SailM (BitVec 1) )
  let new_rflags : rflagsbits := (_update_rflagsbits_of rflags_var sailval)
  writeReg rflags new_rflags
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let sailval ← (( do (undef_flg ()) ) : SailM (BitVec 1) )
  let new_rflags : rflagsbits := (_update_rflagsbits_sf rflags_var sailval)
  writeReg rflags new_rflags
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let sailval ← (( do (undef_flg ()) ) : SailM (BitVec 1) )
  let new_rflags : rflagsbits := (_update_rflagsbits_af rflags_var sailval)
  writeReg rflags new_rflags
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let sailval ← (( do (undef_flg ()) ) : SailM (BitVec 1) )
  let new_rflags : rflagsbits := (_update_rflagsbits_pf rflags_var sailval)
  writeReg rflags new_rflags
  if ((reg_mem == 0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#512) : Bool)
  then (pure ())
  else
    (write_rgfi_size (bits_of_int operand_size 4) rgf_index
      (bits_of_int (← (bsf 0 (BitVec.toNatInt reg_mem))) 64) rex_byte)

/-- Type quantifiers: n : Nat, i : Nat, bits : Nat, fuel : Int, 0 ≤ bits, 0 ≤ i, 0 ≤ n -/
def tzcnt_fuel (fuel : Int) (bits : Nat) (i : Nat) (n : Nat) : SailM Nat := do
  if ((fuel ≤b 0) : Bool)
  then (x86_model_error "recursion fuel exhausted in tzcnt")
  else
    (do
      (assert ((i ≥b 0) && ((bits ≥b 0) && (i ≤b bits))) "./bit.sail:465.59-465.60")
      if ((bits == i) : Bool)
      then (pure bits)
      else
        (do
          if ((← (logbitp_int i n)) : Bool)
          then (pure i)
          else (tzcnt_fuel (fuel -i 1) bits (← (nat_of_int (1 +i i))) n)))
termination_by (let (fuel, _, _, _) := (fuel, bits, i, n)
fuel).toNat

/-- Type quantifiers: n : Nat, i : Nat, bits : Nat, 0 ≤ bits, 0 ≤ i, 0 ≤ n -/
def tzcnt (bits : Nat) (i : Nat) (n : Nat) : SailM Nat := do
  (tzcnt_fuel 1024 bits i n)

def x86_tzcnt (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-TZCNT"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let operand_size ← (( do
    (check_range 2 8
      (← (select_operand_size proc_mode false rex_byte false prefixes false false false))) ) :
    SailM Int )
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
  let (source, increment_rip_by, addr) ← (( do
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
  let result ← (( do (tzcnt (ash_left_int operand_size 3) 0 (BitVec.toNatInt source)) ) : SailM
    Nat )
  (write_rgfi_size (bits_of_int operand_size 4) (reg_index reg rex_byte 0b10#2)
    (bits_of_int result 64) rex_byte)
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let new_rflags : rflagsbits :=
    (_update_rflagsbits_zf rflags_var
      (if ((result == 0) : Bool)
      then 1#1
      else 0#1))
  writeReg rflags new_rflags
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let new_rflags : rflagsbits :=
    (_update_rflagsbits_cf rflags_var
      (if ((source == 0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#512) : Bool)
      then 1#1
      else 0#1))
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
  let new_rflags : rflagsbits := (_update_rflagsbits_sf rflags_var sailval)
  writeReg rflags new_rflags
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let sailval ← (( do (undef_flg ()) ) : SailM (BitVec 1) )
  let new_rflags : rflagsbits := (_update_rflagsbits_of rflags_var sailval)
  writeReg rflags new_rflags
  (write_iptr proc_mode temp_rip)

/-- Type quantifiers: n : Nat, i_plus_1 : Nat, bits : Nat, fuel : Int, 0 ≤ bits, 0 ≤ i_plus_1, 0
  ≤ n -/
def lzcnt_fuel (fuel : Int) (bits : Nat) (i_plus_1 : Nat) (n : Nat) : SailM Nat := do
  if ((fuel ≤b 0) : Bool)
  then (x86_model_error "recursion fuel exhausted in lzcnt")
  else
    (do
      (assert ((i_plus_1 ≥b 0) && ((bits ≥b 0) && (i_plus_1 ≤b bits))) "./bit.sail:533.73-533.74")
      if ((i_plus_1 == 0) : Bool)
      then (pure bits)
      else
        (do
          let i : Int := (i_plus_1 -i 1)
          if ((← (logbitp_int i n)) : Bool)
          then (nat_of_int (bits -i i_plus_1))
          else (lzcnt_fuel (fuel -i 1) bits (← (nat_of_int i)) n)))
termination_by (let (fuel, _, _, _) := (fuel, bits, i_plus_1, n)
fuel).toNat

/-- Type quantifiers: n : Nat, i_plus_1 : Nat, bits : Nat, 0 ≤ bits, 0 ≤ i_plus_1, 0 ≤ n -/
def lzcnt (bits : Nat) (i_plus_1 : Nat) (n : Nat) : SailM Nat := do
  (lzcnt_fuel 1024 bits i_plus_1 n)

def x86_lzcnt (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-LZCNT"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let operand_size ← (( do
    (check_range 2 8
      (← (select_operand_size proc_mode false rex_byte false prefixes false false false))) ) :
    SailM Int )
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
  let (source, increment_rip_by, addr) ← (( do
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
  let result ← (( do
    (lzcnt (ash_left_int operand_size 3) (ash_left_int operand_size 3) (BitVec.toNatInt source)) ) :
    SailM Nat )
  (write_rgfi_size (bits_of_int operand_size 4) (reg_index reg rex_byte 0b10#2)
    (bits_of_int result 64) rex_byte)
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let new_rflags : rflagsbits :=
    (_update_rflagsbits_zf rflags_var
      (if ((result == 0) : Bool)
      then 1#1
      else 0#1))
  writeReg rflags new_rflags
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let new_rflags : rflagsbits :=
    (_update_rflagsbits_cf rflags_var
      (if ((source == 0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#512) : Bool)
      then 1#1
      else 0#1))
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
  let new_rflags : rflagsbits := (_update_rflagsbits_sf rflags_var sailval)
  writeReg rflags new_rflags
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let sailval ← (( do (undef_flg ()) ) : SailM (BitVec 1) )
  let new_rflags : rflagsbits := (_update_rflagsbits_of rflags_var sailval)
  writeReg rflags new_rflags
  (write_iptr proc_mode temp_rip)

def x86_bswap (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-BSWAP"
  let operand_size ← (( do
    (check_range 2 8
      (← (select_operand_size proc_mode false rex_byte false prefixes false false false))) ) :
    SailM Int )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let reg_index_var : (BitVec 4) :=
    (reg_index (Sail.BitVec.truncate (0x07#8 &&& opcode) 3) rex_byte 0b00#2)
  let operand ← (( do (rgfi_size (bits_of_int operand_size 4) reg_index_var rex_byte) ) : SailM
    (BitVec 64) )
  let result ← (( do
    match operand_size with
    | 2 =>
      (do
        let undef_val ← (( do (undef_read ()) ) : SailM Nat )
        (pure (BitVec.toNatInt (bits_of_int undef_val 16))))
    | 4 =>
      (pure (logapp 8 (logtail_int 24 (BitVec.toNatInt operand))
          (logapp 8 (logtail_int 16 (BitVec.toNatInt operand))
            (logapp 8 (logtail_int 8 (BitVec.toNatInt operand))
              (logapp 8 (logtail_int 0 (BitVec.toNatInt operand)) 0)))))
    | 8 =>
      (pure (logapp 8 (logtail_int 56 (BitVec.toNatInt operand))
          (logapp 8 (logtail_int 48 (BitVec.toNatInt operand))
            (logapp 8 (logtail_int 40 (BitVec.toNatInt operand))
              (logapp 8 (logtail_int 32 (BitVec.toNatInt operand))
                (logapp 8 (logtail_int 24 (BitVec.toNatInt operand))
                  (logapp 8 (logtail_int 16 (BitVec.toNatInt operand))
                    (logapp 8 (logtail_int 8 (BitVec.toNatInt operand))
                      (logapp 8 (logtail_int 0 (BitVec.toNatInt operand)) 0)))))))))
    | _ => (pure 0) ) : SailM Int )
  (write_rgfi_size (bits_of_int operand_size 4) reg_index_var (bits_of_int result 64) rex_byte)
  (write_iptr proc_mode temp_rip)

/-- Type quantifiers: src_val : Nat, operand_size : Nat, 0 ≤ operand_size, 0 ≤ src_val -/
def blsi (operand_size : Nat) (src_val : Nat) : SailM Int := do
  let bitwidth : Int := (ash_left_int operand_size 3)
  let tzcnt_var ← (( do (tzcnt (← (nat_of_int bitwidth)) 0 src_val) ) : SailM Nat )
  (pure (loghead_int bitwidth (ash_left_int 1 tzcnt_var)))

def x86_blsi (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (vex_prefixes : (BitVec 24)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-BLSI"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let n64_bit_mode? : Bool := (in_64bit_mode proc_mode)
  let operand_size : Int :=
    if ((n64_bit_mode? && ((vex_get_w vex_prefixes) == 1#1)) : Bool)
    then 8
    else 4
  let src1_index ← (( do (pure (vex_vvvv_reg_index (← (vex_get_vvvv vex_prefixes)))) ) : SailM
    (BitVec 4) )
  let src1_index : (BitVec 4) :=
    if (n64_bit_mode? : Bool)
    then src1_index
    else (Sail.BitVec.zeroExtend (loghead_bits 3 src1_index) 4)
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let rex_byte ← (( do
    if (n64_bit_mode? : Bool)
    then (rex_byte_from_vex_prefixes vex_prefixes)
    else (pure 0) ) : SailM Int )
  let inst_ac? : Bool := true
  let (src2_val, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 0 operand_size inst_ac? false seg_reg p4?
      temp_rip (bits_of_int rex_byte 8) r_m mod_var sib 0b000#3) ) : SailM
    ((BitVec 512) × Int × (sbits 64)) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let res ← (( do (blsi operand_size (BitVec.toNatInt src2_val)) ) : SailM Int )
  let input_rflags ← (( do readReg rflags ) : SailM rflagsbits )
  let output_rflags ← (( do
    (pure (_update_rflagsbits_cf
        (_update_rflagsbits_sf
          (_update_rflagsbits_zf (_update_rflagsbits_of input_rflags 0#1) (bool_to_bits (res == 0)))
          (← (logbit_int ((8 *i operand_size) -i 1) res)))
        (bits_of_int
          (b_not
            (BitVec.toNatInt
              (bool_to_bits
                (src2_val == 0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#512))))
          1))) ) : SailM rflagsbits )
  let undefined_flags : rflagsbits :=
    (_update_rflagsbits_pf (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1) 1#1)
  (write_rgfi_size (bits_of_int operand_size 4) src1_index (bits_of_int res 64)
    (bits_of_int rex_byte 8))
  (write_user_rflags output_rflags undefined_flags)
  (write_iptr proc_mode temp_rip)

def x86_popcnt (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-POPCNT"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let operand_size ← (( do
    (check_range 2 8
      (← (select_operand_size proc_mode false rex_byte false prefixes false false false))) ) :
    SailM Int )
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
  let (source, increment_rip_by, addr) ← (( do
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
  let result : Int := (logcount_int (BitVec.toNatInt source))
  (write_rgfi_size (bits_of_int operand_size 4) (reg_index reg rex_byte 0b10#2)
    (bits_of_int result 64) rex_byte)
  let output_rflags : rflagsbits :=
    (_update_rflagsbits_zf (Mk_rflagsbits 0x00000000#32)
      (bool_to_bits
        (source == 0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#512)))
  (write_user_rflags output_rflags (Mk_rflagsbits 0x00000000#32))
  (write_iptr proc_mode temp_rip)

