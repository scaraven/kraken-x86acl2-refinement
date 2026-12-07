import Out.Prelude
import Out.Structures
import Out.Registers
import Out.RegisterAccessors
import Out.OpcodeExt
import Out.RegisterReadersAndWriters
import Out.MemoryAccessors
import Out.ArithAndLogicSpec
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

def x86_movs (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-MOVS"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let group_1_prefix : (BitVec 8) := (_get_prefixes_rep prefixes)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let counter_addr_size ← (( do (select_address_size proc_mode (some prefixes)) ) : SailM
    address_size )
  let counter ← (( do (rgfi_size (bits_of_int counter_addr_size 4) 0x1#4 rex_byte) ) : SailM
    (BitVec 64) )
  if (((group_1_prefix == 0xF3#8) && (counter == 0x0000000000000000#64)) : Bool)
  then (write_iptr proc_mode temp_rip)
  else
    (do
      let select_byte_operand : Bool := (0xA4#8 == opcode)
      let operand_size ← (( do
        (select_operand_size proc_mode select_byte_operand rex_byte false prefixes false false false)
        ) : SailM Int )
      let counter_addr_size_2_4? : Bool := ((counter_addr_size == 2) || (counter_addr_size == 4))
      let src_addr ← (( do
        if (counter_addr_size_2_4? : Bool)
        then
          (pure (Sail.BitVec.zeroExtend
              (← (rgfi_size (bits_of_int counter_addr_size 4) 0x6#4 rex_byte)) 65))
        else (pure (Sail.BitVec.signExtend (← (rgfi 6)) 65)) ) : SailM (sbits 65) )
      if (((! counter_addr_size_2_4?) && (! (← (canonical_address_p (BitVec.toInt src_addr))))) : Bool)
      then (x86_model_error ":SRC-ADDR-NOT-CANONICAL")
      else (pure ())
      let inst_ac? ← (( do (alignment_checking_enabled_p ()) ) : SailM Bool )
      let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
        seg_reg_idx )
      let src ← (( do
        (rme_size proc_mode operand_size (Sail.BitVec.truncate src_addr 64) seg_reg ":R" inst_ac?
          { mem_ptr? := false }) ) : SailM (BitVec 256) )
      let dst_addr ← (( do
        if (counter_addr_size_2_4? : Bool)
        then
          (pure (Sail.BitVec.zeroExtend
              (← (rgfi_size (bits_of_int counter_addr_size 4) 0x7#4 rex_byte)) 65))
        else (pure (Sail.BitVec.signExtend (← (rgfi 7)) 65)) ) : SailM (sbits 65) )
      if (((! counter_addr_size_2_4?) && (! (← (canonical_address_p (BitVec.toInt dst_addr))))) : Bool)
      then (x86_model_error ":DST-ADDR-NOT-CANONICAL")
      else (pure ())
      (wme_size proc_mode operand_size (Sail.BitVec.truncate dst_addr 64) 0
        (Sail.BitVec.truncate src 128) inst_ac? { mem_ptr? := false })
      if ((group_1_prefix == 0xF3#8) : Bool)
      then
        (write_rgfi_size (bits_of_int counter_addr_size 4) 0x1#4
          (bits_of_int ((BitVec.toNatInt counter) -i 1) 64) rex_byte)
      else (write_iptr proc_mode temp_rip)
      let df ← (( do
        let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
        (pure (_get_rflagsbits_df rflags_var)) ) : SailM (BitVec 1) )
      let (src_addr, dst_addr) : (Int × Int) :=
        match operand_size with
        | 1 =>
          (if ((df == 0#1) : Bool)
          then
            ((1 +i (BitVec.toInt (Sail.BitVec.truncate src_addr 48))), (1 +i (BitVec.toInt
                (Sail.BitVec.truncate dst_addr 48))))
          else
            (((Neg.neg 1) +i (BitVec.toInt (Sail.BitVec.truncate src_addr 48))), ((Neg.neg 1) +i (BitVec.toInt
                (Sail.BitVec.truncate dst_addr 48)))))
        | 2 =>
          (if ((df == 0#1) : Bool)
          then
            ((2 +i (BitVec.toInt (Sail.BitVec.truncate src_addr 48))), (2 +i (BitVec.toInt
                (Sail.BitVec.truncate dst_addr 48))))
          else
            (((Neg.neg 2) +i (BitVec.toInt (Sail.BitVec.truncate src_addr 48))), ((Neg.neg 2) +i (BitVec.toInt
                (Sail.BitVec.truncate dst_addr 48)))))
        | 4 =>
          (if ((df == 0#1) : Bool)
          then
            ((4 +i (BitVec.toInt (Sail.BitVec.truncate src_addr 48))), (4 +i (BitVec.toInt
                (Sail.BitVec.truncate dst_addr 48))))
          else
            (((Neg.neg 4) +i (BitVec.toInt (Sail.BitVec.truncate src_addr 48))), ((Neg.neg 4) +i (BitVec.toInt
                (Sail.BitVec.truncate dst_addr 48)))))
        | _ =>
          (if ((df == 0#1) : Bool)
          then
            ((8 +i (BitVec.toInt (Sail.BitVec.truncate src_addr 48))), (8 +i (BitVec.toInt
                (Sail.BitVec.truncate dst_addr 48))))
          else
            (((Neg.neg 8) +i (BitVec.toInt (Sail.BitVec.truncate src_addr 48))), ((Neg.neg 8) +i (BitVec.toInt
                (Sail.BitVec.truncate dst_addr 48)))))
      let src_addr : (sbits 49) := (bits_of_int src_addr 49)
      let dst_addr : (sbits 49) := (bits_of_int dst_addr 49)
      match counter_addr_size with
      | 2 =>
        (write_rgfi_size 0x2#4 0x6#4 (Sail.BitVec.zeroExtend (Sail.BitVec.truncate src_addr 16) 64)
          rex_byte)
      | 4 =>
        (write_rgfi_size 0x4#4 0x6#4 (Sail.BitVec.zeroExtend (Sail.BitVec.truncate src_addr 32) 64)
          rex_byte)
      | _ => (write_rgfi 6 (Sail.BitVec.signExtend src_addr 64))
      match counter_addr_size with
      | 2 =>
        (write_rgfi_size 0x2#4 0x7#4 (Sail.BitVec.zeroExtend (Sail.BitVec.truncate dst_addr 16) 64)
          rex_byte)
      | 4 =>
        (write_rgfi_size 0x4#4 0x7#4 (Sail.BitVec.zeroExtend (Sail.BitVec.truncate dst_addr 32) 64)
          rex_byte)
      | _ => (write_rgfi 7 (Sail.BitVec.signExtend dst_addr 64)))

def x86_cmps (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-CMPS"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let group_1_prefix : (BitVec 8) := (_get_prefixes_rep prefixes)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let counter_addr_size ← (( do (select_address_size proc_mode (some prefixes)) ) : SailM
    address_size )
  let counter ← (( do (rgfi_size (bits_of_int counter_addr_size 4) 0x1#4 rex_byte) ) : SailM
    (BitVec 64) )
  if ((((group_1_prefix == 0xF3#8) || (group_1_prefix == 0xF2#8)) && (counter == 0x0000000000000000#64)) : Bool)
  then (write_iptr proc_mode temp_rip)
  else
    (do
      let select_byte_operand : Bool := (0xA6#8 == opcode)
      let operand_size ← (( do
        (select_operand_size proc_mode select_byte_operand rex_byte false prefixes false false false)
        ) : SailM Int )
      let counter_addr_size_2_4? : Bool := ((counter_addr_size == 2) || (counter_addr_size == 4))
      let src1_addr ← (( do
        if (counter_addr_size_2_4? : Bool)
        then
          (pure (Sail.BitVec.zeroExtend
              (← (rgfi_size (bits_of_int counter_addr_size 4) 0x6#4 rex_byte)) 65))
        else (pure (Sail.BitVec.signExtend (← (rgfi 6)) 65)) ) : SailM (sbits 65) )
      if (((! counter_addr_size_2_4?) && (! (← (canonical_address_p (BitVec.toInt src1_addr))))) : Bool)
      then (x86_model_error ":SRC1-ADDR-NOT-CANONICAL")
      else (pure ())
      let inst_ac? ← (( do (alignment_checking_enabled_p ()) ) : SailM Bool )
      let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
        seg_reg_idx )
      let src1 ← (( do
        (rme_size proc_mode operand_size (Sail.BitVec.truncate src1_addr 64) seg_reg ":R" inst_ac?
          { mem_ptr? := false }) ) : SailM (BitVec 256) )
      let src2_addr ← (( do
        if (counter_addr_size_2_4? : Bool)
        then
          (pure (Sail.BitVec.zeroExtend
              (← (rgfi_size (bits_of_int counter_addr_size 4) 0x7#4 rex_byte)) 65))
        else (pure (Sail.BitVec.signExtend (← (rgfi 7)) 65)) ) : SailM (sbits 65) )
      if (((! counter_addr_size_2_4?) && (! (← (canonical_address_p (BitVec.toInt src2_addr))))) : Bool)
      then (x86_model_error ":SRC2-ADDR-NOT-CANONICAL")
      else (pure ())
      let src2 ← (( do
        (rme_size proc_mode operand_size (Sail.BitVec.truncate src2_addr 64) 0 ":R" inst_ac?
          { mem_ptr? := false }) ) : SailM (BitVec 256) )
      let input_rflags ← (( do readReg rflags ) : SailM rflagsbits )
      let (result, output_rflags, undefined_flags) ← (( do
        (gpr_arith_logic_spec operand_size 4 (Sail.BitVec.truncate src1 64)
          (Sail.BitVec.truncate src2 64) input_rflags) ) : SailM
        ((BitVec 64) × rflagsbits × rflagsbits) )
      (write_user_rflags output_rflags undefined_flags)
      if (((group_1_prefix == 0xF3#8) || (group_1_prefix == 0xF2#8)) : Bool)
      then
        (write_rgfi_size (bits_of_int counter_addr_size 4) 0x1#4
          (bits_of_int ((BitVec.toNatInt counter) -i 1) 64) rex_byte)
      else (write_iptr proc_mode temp_rip)
      let stop_repeat : Bool :=
        (((group_1_prefix == 0xF3#8) && ((_get_rflagsbits_zf output_rflags) == 0#1)) || ((group_1_prefix == 0xF2#8) && ((_get_rflagsbits_zf
                output_rflags) == 1#1)))
      if (stop_repeat : Bool)
      then (write_iptr proc_mode temp_rip)
      else (pure ())
      let df ← (( do
        let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
        (pure (_get_rflagsbits_df rflags_var)) ) : SailM (BitVec 1) )
      let (src1_addr, src2_addr) : (Int × Int) :=
        match operand_size with
        | 1 =>
          (if ((df == 0#1) : Bool)
          then
            ((1 +i (BitVec.toInt (Sail.BitVec.truncate src1_addr 48))), (1 +i (BitVec.toInt
                (Sail.BitVec.truncate src2_addr 48))))
          else
            (((Neg.neg 1) +i (BitVec.toInt (Sail.BitVec.truncate src1_addr 48))), ((Neg.neg 1) +i (BitVec.toInt
                (Sail.BitVec.truncate src2_addr 48)))))
        | 2 =>
          (if ((df == 0#1) : Bool)
          then
            ((2 +i (BitVec.toInt (Sail.BitVec.truncate src1_addr 48))), (2 +i (BitVec.toInt
                (Sail.BitVec.truncate src2_addr 48))))
          else
            (((Neg.neg 2) +i (BitVec.toInt (Sail.BitVec.truncate src1_addr 48))), ((Neg.neg 2) +i (BitVec.toInt
                (Sail.BitVec.truncate src2_addr 48)))))
        | 4 =>
          (if ((df == 0#1) : Bool)
          then
            ((4 +i (BitVec.toInt (Sail.BitVec.truncate src1_addr 48))), (4 +i (BitVec.toInt
                (Sail.BitVec.truncate src2_addr 48))))
          else
            (((Neg.neg 4) +i (BitVec.toInt (Sail.BitVec.truncate src1_addr 48))), ((Neg.neg 4) +i (BitVec.toInt
                (Sail.BitVec.truncate src2_addr 48)))))
        | _ =>
          (if ((df == 0#1) : Bool)
          then
            ((8 +i (BitVec.toInt (Sail.BitVec.truncate src1_addr 48))), (8 +i (BitVec.toInt
                (Sail.BitVec.truncate src2_addr 48))))
          else
            (((Neg.neg 8) +i (BitVec.toInt (Sail.BitVec.truncate src1_addr 48))), ((Neg.neg 8) +i (BitVec.toInt
                (Sail.BitVec.truncate src2_addr 48)))))
      let src1_addr : (sbits 49) := (bits_of_int src1_addr 49)
      let src2_addr : (sbits 49) := (bits_of_int src2_addr 49)
      match counter_addr_size with
      | 2 =>
        (write_rgfi_size 0x2#4 0x6#4 (Sail.BitVec.zeroExtend (Sail.BitVec.truncate src1_addr 16) 64)
          rex_byte)
      | 4 =>
        (write_rgfi_size 0x4#4 0x6#4 (Sail.BitVec.zeroExtend (Sail.BitVec.truncate src1_addr 32) 64)
          rex_byte)
      | _ => (write_rgfi 6 (Sail.BitVec.signExtend src1_addr 64))
      match counter_addr_size with
      | 2 =>
        (write_rgfi_size 0x2#4 0x7#4 (Sail.BitVec.zeroExtend (Sail.BitVec.truncate src2_addr 16) 64)
          rex_byte)
      | 4 =>
        (write_rgfi_size 0x4#4 0x7#4 (Sail.BitVec.zeroExtend (Sail.BitVec.truncate src2_addr 32) 64)
          rex_byte)
      | _ => (write_rgfi 7 (Sail.BitVec.signExtend src2_addr 64)))

def x86_scas (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-SCAS"
  let group_1_prefix : (BitVec 8) := (_get_prefixes_rep prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let counter_addr_size ← (( do (select_address_size proc_mode (some prefixes)) ) : SailM
    address_size )
  let counter ← (( do (rgfi_size (bits_of_int counter_addr_size 4) 0x1#4 rex_byte) ) : SailM
    (BitVec 64) )
  if ((((group_1_prefix == 0xF3#8) || (group_1_prefix == 0xF2#8)) && (counter == 0x0000000000000000#64)) : Bool)
  then (write_iptr proc_mode temp_rip)
  else
    (do
      let select_byte_operand : Bool := (0xAE#8 == opcode)
      let operand_size ← (( do
        (select_operand_size proc_mode select_byte_operand rex_byte false prefixes false false false)
        ) : SailM Int )
      let counter_addr_size_2_4? : Bool := ((counter_addr_size == 2) || (counter_addr_size == 4))
      let src_addr ← (( do
        if (counter_addr_size_2_4? : Bool)
        then
          (pure (Sail.BitVec.zeroExtend
              (← (rgfi_size (bits_of_int counter_addr_size 4) 0x7#4 rex_byte)) 65))
        else (pure (Sail.BitVec.signExtend (← (rgfi 7)) 65)) ) : SailM (sbits 65) )
      if (((! counter_addr_size_2_4?) && (! (← (canonical_address_p (BitVec.toInt src_addr))))) : Bool)
      then (x86_model_error ":SRC-ADDR-NOT-CANONICAL")
      else (pure ())
      let inst_ac? ← (( do (alignment_checking_enabled_p ()) ) : SailM Bool )
      let src ← (( do
        (rme_size proc_mode operand_size (Sail.BitVec.truncate src_addr 64) 0 ":R" inst_ac?
          { mem_ptr? := false }) ) : SailM (BitVec 256) )
      let al_ax_eax_rax ← (( do (rgfi_size (bits_of_int operand_size 4) 0x0#4 0x00#8) ) : SailM
        (BitVec 64) )
      let input_rflags ← (( do readReg rflags ) : SailM rflagsbits )
      let (result, output_rflags, undefined_flags) ← (( do
        (gpr_arith_logic_spec operand_size 4 al_ax_eax_rax (Sail.BitVec.truncate src 64)
          input_rflags) ) : SailM ((BitVec 64) × rflagsbits × rflagsbits) )
      (write_user_rflags output_rflags undefined_flags)
      if (((group_1_prefix == 0xF3#8) || (group_1_prefix == 0xF2#8)) : Bool)
      then
        (write_rgfi_size (bits_of_int counter_addr_size 4) 0x1#4
          (bits_of_int ((BitVec.toNatInt counter) -i 1) 64) rex_byte)
      else (write_iptr proc_mode temp_rip)
      let stop_repeat : Bool :=
        (((group_1_prefix == 0xF3#8) && ((_get_rflagsbits_zf output_rflags) == 0#1)) || ((group_1_prefix == 0xF2#8) && ((_get_rflagsbits_zf
                output_rflags) == 1#1)))
      if (stop_repeat : Bool)
      then (write_iptr proc_mode temp_rip)
      else (pure ())
      let df ← (( do
        let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
        (pure (_get_rflagsbits_df rflags_var)) ) : SailM (BitVec 1) )
      let src_addr : (sbits 49) :=
        match operand_size with
        | 1 =>
          (if ((df == 0#1) : Bool)
          then (bits_of_int (1 +i (BitVec.toInt (Sail.BitVec.truncate src_addr 48))) 49)
          else (bits_of_int ((Neg.neg 1) +i (BitVec.toInt (Sail.BitVec.truncate src_addr 48))) 49))
        | 2 =>
          (if ((df == 0#1) : Bool)
          then (bits_of_int (2 +i (BitVec.toInt (Sail.BitVec.truncate src_addr 48))) 49)
          else (bits_of_int ((Neg.neg 2) +i (BitVec.toInt (Sail.BitVec.truncate src_addr 48))) 49))
        | 4 =>
          (if ((df == 0#1) : Bool)
          then (bits_of_int (4 +i (BitVec.toInt (Sail.BitVec.truncate src_addr 48))) 49)
          else (bits_of_int ((Neg.neg 4) +i (BitVec.toInt (Sail.BitVec.truncate src_addr 48))) 49))
        | _ =>
          (if ((df == 0#1) : Bool)
          then (bits_of_int (8 +i (BitVec.toInt (Sail.BitVec.truncate src_addr 48))) 49)
          else (bits_of_int ((Neg.neg 8) +i (BitVec.toInt (Sail.BitVec.truncate src_addr 48))) 49))
      match counter_addr_size with
      | 2 =>
        (write_rgfi_size 0x2#4 0x7#4 (Sail.BitVec.zeroExtend (Sail.BitVec.truncate src_addr 16) 64)
          rex_byte)
      | 4 =>
        (write_rgfi_size 0x4#4 0x7#4 (Sail.BitVec.zeroExtend (Sail.BitVec.truncate src_addr 32) 64)
          rex_byte)
      | _ => (write_rgfi 7 (Sail.BitVec.signExtend src_addr 64)))

def x86_stos (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-STOS"
  let group_1_prefix : (BitVec 8) := (_get_prefixes_rep prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let counter_addr_size ← (( do (select_address_size proc_mode (some prefixes)) ) : SailM
    address_size )
  let counter ← (( do (rgfi_size (bits_of_int counter_addr_size 4) 0x1#4 rex_byte) ) : SailM
    (BitVec 64) )
  if (((group_1_prefix == 0xF3#8) && (counter == 0x0000000000000000#64)) : Bool)
  then (write_iptr proc_mode temp_rip)
  else
    (do
      let select_byte_operand : Bool := (0xAA#8 == opcode)
      let operand_size ← (( do
        (select_operand_size proc_mode select_byte_operand rex_byte false prefixes false false false)
        ) : SailM Int )
      let counter_addr_size_2_4? : Bool := ((counter_addr_size == 2) || (counter_addr_size == 4))
      let al_ax_eax_rax ← (( do (rgfi_size (bits_of_int operand_size 4) 0x0#4 0x00#8) ) : SailM
        (BitVec 64) )
      let dst_addr ← (( do
        if (counter_addr_size_2_4? : Bool)
        then
          (pure (Sail.BitVec.zeroExtend
              (← (rgfi_size (bits_of_int counter_addr_size 4) 0x7#4 rex_byte)) 65))
        else (pure (Sail.BitVec.signExtend (← (rgfi 7)) 65)) ) : SailM (sbits 65) )
      if (((! counter_addr_size_2_4?) && (! (← (canonical_address_p (BitVec.toInt dst_addr))))) : Bool)
      then (x86_model_error ":DST-ADDR-NOT-CANONICAL")
      else (pure ())
      let inst_ac? ← (( do (alignment_checking_enabled_p ()) ) : SailM Bool )
      (wme_size proc_mode operand_size (Sail.BitVec.truncate dst_addr 64) 0
        (Sail.BitVec.zeroExtend al_ax_eax_rax 128) inst_ac? { mem_ptr? := false })
      if ((group_1_prefix == 0xF3#8) : Bool)
      then
        (write_rgfi_size (bits_of_int counter_addr_size 4) 0x1#4
          (bits_of_int ((BitVec.toNatInt counter) -i 1) 64) rex_byte)
      else (write_iptr proc_mode temp_rip)
      let df ← (( do
        let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
        (pure (_get_rflagsbits_df rflags_var)) ) : SailM (BitVec 1) )
      let dst_addr : (sbits 49) :=
        match operand_size with
        | 1 =>
          (if ((df == 0#1) : Bool)
          then (bits_of_int (1 +i (BitVec.toInt (Sail.BitVec.truncate dst_addr 48))) 49)
          else (bits_of_int ((Neg.neg 1) +i (BitVec.toInt (Sail.BitVec.truncate dst_addr 48))) 49))
        | 2 =>
          (if ((df == 0#1) : Bool)
          then (bits_of_int (2 +i (BitVec.toInt (Sail.BitVec.truncate dst_addr 48))) 49)
          else (bits_of_int ((Neg.neg 2) +i (BitVec.toInt (Sail.BitVec.truncate dst_addr 48))) 49))
        | 4 =>
          (if ((df == 0#1) : Bool)
          then (bits_of_int (4 +i (BitVec.toInt (Sail.BitVec.truncate dst_addr 48))) 49)
          else (bits_of_int ((Neg.neg 4) +i (BitVec.toInt (Sail.BitVec.truncate dst_addr 48))) 49))
        | _ =>
          (if ((df == 0#1) : Bool)
          then (bits_of_int (8 +i (BitVec.toInt (Sail.BitVec.truncate dst_addr 48))) 49)
          else (bits_of_int ((Neg.neg 8) +i (BitVec.toInt (Sail.BitVec.truncate dst_addr 48))) 49))
      match counter_addr_size with
      | 2 =>
        (write_rgfi_size 0x2#4 0x7#4 (Sail.BitVec.zeroExtend (Sail.BitVec.truncate dst_addr 16) 64)
          rex_byte)
      | 4 =>
        (write_rgfi_size 0x4#4 0x7#4 (Sail.BitVec.zeroExtend (Sail.BitVec.truncate dst_addr 32) 64)
          rex_byte)
      | _ => (write_rgfi 7 (Sail.BitVec.signExtend dst_addr 64)))

def x86_lods (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-LODS"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let group_1_prefix : (BitVec 8) := (_get_prefixes_rep prefixes)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let counter_addr_size ← (( do (select_address_size proc_mode (some prefixes)) ) : SailM
    address_size )
  let counter ← (( do (rgfi_size (bits_of_int counter_addr_size 4) 0x1#4 rex_byte) ) : SailM
    (BitVec 64) )
  if (((group_1_prefix == 0xF3#8) && (counter == 0x0000000000000000#64)) : Bool)
  then (write_iptr proc_mode temp_rip)
  else
    (do
      let select_byte_operand : Bool := (0xAC#8 == opcode)
      let operand_size ← (( do
        (select_operand_size proc_mode select_byte_operand rex_byte false prefixes false false false)
        ) : SailM Int )
      let counter_addr_size_2_4? : Bool := ((counter_addr_size == 2) || (counter_addr_size == 4))
      let src_addr ← (( do
        if (counter_addr_size_2_4? : Bool)
        then
          (pure (Sail.BitVec.zeroExtend
              (← (rgfi_size (bits_of_int counter_addr_size 4) 0x6#4 rex_byte)) 65))
        else (pure (Sail.BitVec.signExtend (← (rgfi 6)) 65)) ) : SailM (sbits 65) )
      if (((! counter_addr_size_2_4?) && (! (← (canonical_address_p (BitVec.toInt src_addr))))) : Bool)
      then (x86_model_error ":SRC-ADDR-NOT-CANONICAL")
      else (pure ())
      let inst_ac? ← (( do (alignment_checking_enabled_p ()) ) : SailM Bool )
      let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
        seg_reg_idx )
      let src ← (( do
        (rme_size proc_mode operand_size (Sail.BitVec.truncate src_addr 64) seg_reg ":R" inst_ac?
          { mem_ptr? := false }) ) : SailM (BitVec 256) )
      (write_rgfi_size (bits_of_int operand_size 4) 0x0#4 (Sail.BitVec.truncate src 64) 0x00#8)
      if ((group_1_prefix == 0xF3#8) : Bool)
      then
        (write_rgfi_size (bits_of_int counter_addr_size 4) 0x1#4
          (bits_of_int ((BitVec.toNatInt counter) -i 1) 64) rex_byte)
      else (write_iptr proc_mode temp_rip)
      let df ← (( do
        let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
        (pure (_get_rflagsbits_df rflags_var)) ) : SailM (BitVec 1) )
      let src_addr : (sbits 49) :=
        match operand_size with
        | 1 =>
          (if ((df == 0#1) : Bool)
          then (bits_of_int (1 +i (BitVec.toInt (Sail.BitVec.truncate src_addr 48))) 49)
          else (bits_of_int ((Neg.neg 1) +i (BitVec.toInt (Sail.BitVec.truncate src_addr 48))) 49))
        | 2 =>
          (if ((df == 0#1) : Bool)
          then (bits_of_int (2 +i (BitVec.toInt (Sail.BitVec.truncate src_addr 48))) 49)
          else (bits_of_int ((Neg.neg 2) +i (BitVec.toInt (Sail.BitVec.truncate src_addr 48))) 49))
        | 4 =>
          (if ((df == 0#1) : Bool)
          then (bits_of_int (4 +i (BitVec.toInt (Sail.BitVec.truncate src_addr 48))) 49)
          else (bits_of_int ((Neg.neg 4) +i (BitVec.toInt (Sail.BitVec.truncate src_addr 48))) 49))
        | _ =>
          (if ((df == 0#1) : Bool)
          then (bits_of_int (8 +i (BitVec.toInt (Sail.BitVec.truncate src_addr 48))) 49)
          else (bits_of_int ((Neg.neg 8) +i (BitVec.toInt (Sail.BitVec.truncate src_addr 48))) 49))
      match counter_addr_size with
      | 2 =>
        (write_rgfi_size 0x2#4 0x6#4 (Sail.BitVec.zeroExtend (Sail.BitVec.truncate src_addr 16) 64)
          rex_byte)
      | 4 =>
        (write_rgfi_size 0x4#4 0x6#4 (Sail.BitVec.zeroExtend (Sail.BitVec.truncate src_addr 32) 64)
          rex_byte)
      | _ => (write_rgfi 6 (Sail.BitVec.signExtend src_addr 64)))

