import Out.Vector
import Out.Option
import Out.Prelude
import Out.Structures
import Out.Registers
import Out.OpcodeExt
import Out.SegmentationStructures
import Out.LinearMemory
import Out.Segmentation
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

def x86_lgdt (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-LGDT"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  if ((← readReg app_view) : Bool)
  then (x86_model_error ":LGDT-UNIMPLEMENTED-IN-APP-VIEW")
  else (pure ())
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let base_size ← (( do
    if ((← (n64_bit_modep ())) : Bool)
    then (pure 8)
    else (pure 4) ) : SailM Int )
  let base_size_plus_2 : Int := (2 +i base_size)
  let inst_ac? : Bool := false
  let (mem, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 0 base_size_plus_2 inst_ac? true seg_reg p4?
      temp_rip rex_byte r_m mod_var sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let p3? : Bool := (0x66#8 == (_get_prefixes_opr prefixes))
  let operand_size ← (( do
    if ((base_size == 8) : Bool)
    then (pure 8)
    else
      (do
        let cs_attr ← (( do (pure (GetElem?.getElem! (← readReg seg_hidden_attrs) 1)) ) : SailM
          (BitVec 16) )
        let cs_d : (BitVec 1) :=
          (_get_code_segment_descriptor_attributesbits_d
            (Mk_code_segment_descriptor_attributesbits cs_attr))
        if ((cs_d == 1#1) : Bool)
        then
          (if (p3? : Bool)
          then (pure 2)
          else (pure 4))
        else
          (if (p3? : Bool)
          then (pure 4)
          else (pure 2))) ) : SailM Int )
  let base_bits : Int :=
    match operand_size with
    | 8 => 64
    | 4 => 32
    | _ => 24
  let gdtr_limit : gdtr_idtrbits :=
    (_update_gdtr_idtrbits_limit (Mk_gdtr_idtrbits 0x00000000000000000000#80)
      (Sail.BitVec.extractLsb mem 15 0))
  let gdtr ← (( do
    (pure (_update_gdtr_idtrbits_base_addr gdtr_limit
        (sail_mask 64 (← (bitslice mem 16 base_bits))))) ) : SailM gdtr_idtrbits )
  writeReg strs (vectorUpdate (← readReg strs) 0 gdtr)
  (write_iptr proc_mode temp_rip)

def x86_lidt (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-LIDT"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  if ((← readReg app_view) : Bool)
  then (x86_model_error ":LIDT-UNIMPLEMENTED")
  else (pure ())
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let base_size ← (( do
    if ((← (n64_bit_modep ())) : Bool)
    then (pure 8)
    else (pure 4) ) : SailM Int )
  let base_size_plus_2 : Int := (2 +i base_size)
  let inst_ac? : Bool := false
  let (mem, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 0 base_size_plus_2 inst_ac? true seg_reg p4?
      temp_rip rex_byte r_m mod_var sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let p3? : Bool := (0x66#8 == (_get_prefixes_opr prefixes))
  let operand_size ← (( do
    if ((base_size == 8) : Bool)
    then (pure 8)
    else
      (do
        let cs_attr ← (( do (pure (GetElem?.getElem! (← readReg seg_hidden_attrs) 1)) ) : SailM
          (BitVec 16) )
        let cs_d : (BitVec 1) :=
          (_get_code_segment_descriptor_attributesbits_d
            (Mk_code_segment_descriptor_attributesbits cs_attr))
        if ((cs_d == 1#1) : Bool)
        then
          (if (p3? : Bool)
          then (pure 2)
          else (pure 4))
        else
          (if (p3? : Bool)
          then (pure 4)
          else (pure 2))) ) : SailM Int )
  let base_bits : Int :=
    match operand_size with
    | 8 => 64
    | 4 => 32
    | _ => 24
  let idtr_limit : gdtr_idtrbits :=
    (_update_gdtr_idtrbits_limit (Mk_gdtr_idtrbits 0x00000000000000000000#80)
      (Sail.BitVec.extractLsb mem 15 0))
  let idtr ← (( do
    (pure (_update_gdtr_idtrbits_base_addr idtr_limit
        (sail_mask 64 (← (bitslice mem 16 base_bits))))) ) : SailM gdtr_idtrbits )
  writeReg strs (vectorUpdate (← readReg strs) 1 idtr)
  (write_iptr proc_mode temp_rip)

def x86_lldt (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-LLDT"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  if ((← readReg app_view) : Bool)
  then (x86_model_error ":LLDT-UNIMPLEMENTED")
  else (pure ())
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := false
  let (selector, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 0 2 inst_ac? false seg_reg p4? temp_rip
      rex_byte r_m mod_var sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let sel_index : (BitVec 13) :=
    (_get_segment_selectorbits_index (Mk_segment_selectorbits (Sail.BitVec.truncate selector 16)))
  let sel_ti : (BitVec 1) :=
    (_get_segment_selectorbits_ti (Mk_segment_selectorbits (Sail.BitVec.truncate selector 16)))
  let sel_rpl : (BitVec 2) :=
    (_get_segment_selectorbits_rpl (Mk_segment_selectorbits (Sail.BitVec.truncate selector 16)))
  if ((sel_ti == 1#1) : Bool)
  then (x86_model_error ":GP-SELECTOR-DOES-NOT-POINT-TO-GDT")
  else (pure ())
  let gdtr ← (( do (pure (GetElem?.getElem! (← readReg strs) 0)) ) : SailM (BitVec 80) )
  let gdtr_base : (BitVec 64) :=
    if ((in_64bit_mode proc_mode) : Bool)
    then (_get_gdtr_idtrbits_base_addr (Mk_gdtr_idtrbits gdtr))
    else
      (Sail.BitVec.zeroExtend
        (Sail.BitVec.truncate (_get_gdtr_idtrbits_base_addr (Mk_gdtr_idtrbits gdtr)) 32) 64)
  let gdtr_limit : (BitVec 16) := (_get_gdtr_idtrbits_limit (Mk_gdtr_idtrbits gdtr))
  let largest_address : Int :=
    ((ash_left_int (BitVec.toNatInt sel_index) 3) +i (if ((in_64bit_mode proc_mode) : Bool)
      then 15
      else 7))
  if (((BitVec.toNatInt gdtr_limit) <b largest_address) : Bool)
  then (x86_model_error ":GP-SELECTOR-LIMIT-CHECK-FAILED")
  else (pure ())
  if ((sel_index == 0b0000000000000#13) : Bool)
  then
    writeReg ssr_visibles (vectorUpdate (← readReg ssr_visibles) 0
      (Sail.BitVec.truncate selector 16))
  else
    (do
      let descriptor_addr : Int :=
        ((BitVec.toNatInt gdtr_base) +i (BitVec.toNatInt
            (bits_of_int (ash_left_int (BitVec.toNatInt sel_index) 3) 16)))
      if ((! (← (canonical_address_p descriptor_addr))) : Bool)
      then (x86_model_error ":DESCRIPTOR-ADDR-VIRTUAL-MEMORY-ERROR")
      else (pure ())
      let descriptor_size : Int :=
        if ((in_64bit_mode proc_mode) : Bool)
        then 16
        else 8
      let descriptor ← (( do
        (pure (Sail.BitVec.truncate
            (← (rml_size descriptor_size (bits_of_int descriptor_addr 48) ":X")) 128)) ) : SailM
        (BitVec 128) )
      let (descriptor_valid?, reason) : (Bool × (String × (BitVec 128))) :=
        (ia32e_valid_ldt_segment_descriptor_p descriptor)
      if ((! descriptor_valid?) : Bool)
      then (x86_model_error ":INVALID-SEGMENT-DESCRIPTOR")
      else (pure ())
      let ldtr_base15_0 : (BitVec 16) :=
        (_get_system_segment_descriptorbits_base15_0 (Mk_system_segment_descriptorbits descriptor))
      let ldtr_base23_16 : (BitVec 8) :=
        (_get_system_segment_descriptorbits_base23_16 (Mk_system_segment_descriptorbits descriptor))
      let ldtr_base31_24 : (BitVec 8) :=
        (_get_system_segment_descriptorbits_base31_24 (Mk_system_segment_descriptorbits descriptor))
      let ldtr_base63_32 : (BitVec 32) :=
        (_get_system_segment_descriptorbits_base63_32 (Mk_system_segment_descriptorbits descriptor))
      let ldtr_base63_24 : (BitVec 40) :=
        (bits_of_int
          (changeSlice_int (ash_left_int (BitVec.toNatInt ldtr_base63_32) 8) 0 8
            (BitVec.toNatInt ldtr_base31_24)) 40)
      let ldtr_base23_0 : (BitVec 24) :=
        (bits_of_int
          (changeSlice_int (ash_left_int (BitVec.toNatInt ldtr_base23_16) 16) 0 16
            (BitVec.toNatInt ldtr_base15_0)) 24)
      let ldtr_base : (BitVec 64) :=
        (bits_of_int
          (changeSlice_int (ash_left_int (BitVec.toNatInt ldtr_base63_24) 24) 0 24
            (BitVec.toNatInt ldtr_base23_0)) 64)
      let ldtr_limit15_0 : (BitVec 16) :=
        (_get_system_segment_descriptorbits_limit15_0 (Mk_system_segment_descriptorbits descriptor))
      let ldtr_limit19_16 : (BitVec 4) :=
        (_get_system_segment_descriptorbits_limit19_16 (Mk_system_segment_descriptorbits descriptor))
      let ldtr_limit : (BitVec 32) :=
        (bits_of_int
          (changeSlice_int (ash_left_int (BitVec.toNatInt ldtr_limit19_16) 16) 0 16
            (BitVec.toNatInt ldtr_limit15_0)) 32)
      let ldtr_attr : system_segment_descriptor_attributesbits :=
        (make_system_segment_attr_field descriptor)
      writeReg ssr_visibles (vectorUpdate (← readReg ssr_visibles) 0
        (Sail.BitVec.truncate selector 16))
      writeReg ssr_hidden_bases (vectorUpdate (← readReg ssr_hidden_bases) 0 ldtr_base)
      writeReg ssr_hidden_limits (vectorUpdate (← readReg ssr_hidden_limits) 0 ldtr_limit)
      writeReg ssr_hidden_attrs (vectorUpdate (← readReg ssr_hidden_attrs) 0 ldtr_attr))
  (write_iptr proc_mode temp_rip)

