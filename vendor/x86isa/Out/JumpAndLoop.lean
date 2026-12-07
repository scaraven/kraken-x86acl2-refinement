import Out.Vector
import Out.Option
import Out.Prelude
import Out.Structures
import Out.Registers
import Out.OpcodeExt
import Out.SegmentationStructures
import Out.RegisterReadersAndWriters
import Out.LinearMemory
import Out.Segmentation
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

def x86_near_jmp_op_en_d (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-NEAR-JMP-OP/EN-D"
  let byte_operand? : Bool := (opcode == 0xEB#8)
  let offset_size ← (( do
    (check_range 0 4
      (← (select_operand_size proc_mode byte_operand? rex_byte false prefixes false true true))) )
    : SailM Int )
  let offset ← (( do
    (pure (Sail.BitVec.truncate
        (← (rime_size proc_mode offset_size (Sail.BitVec.signExtend temp_rip 64) 1 ":X" false
            { mem_ptr? := false })) 32)) ) : SailM (sbits 32) )
  let next_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int offset_size 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip next_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let temp_rip ← (( do (add_to_iptr proc_mode next_rip (Sail.BitVec.signExtend offset 48)) ) :
    SailM (sbits 48) )
  let temp_rip : (sbits 48) :=
    if ((offset_size == 2) : Bool)
    then (0x00000000FFFF#48 &&& temp_rip)
    else temp_rip
  (write_iptr proc_mode temp_rip)

def x86_near_jmp_op_en_m (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-NEAR-JMP-OP/EN-M"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let operand_size ← (( do
    (check_range 2 8
      (← (select_operand_size proc_mode false rex_byte false prefixes true true true))) ) : SailM
    Int )
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
  let (jmp_addr, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 0 operand_size inst_ac? false seg_reg p4?
      temp_rip rex_byte r_m mod_var sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let jmp_addr : (sbits 64) := (Sail.BitVec.truncate jmp_addr 64)
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let jmp_addr : (sbits 64) :=
    if ((in_64bit_mode proc_mode) : Bool)
    then jmp_addr
    else jmp_addr
  if ((! (← do
         if ((in_64bit_mode proc_mode) : Bool)
         then (canonical_address_p (BitVec.toInt jmp_addr))
         else
           (do
             let cs_limit ← (( do (pure (GetElem?.getElem! (← readReg seg_hidden_limits) 1)) ) :
               SailM (BitVec 32) )
             (pure ((0 ≤b (BitVec.toInt jmp_addr)) && (((BitVec.toInt jmp_addr) ≤b (BitVec.toNatInt
                     cs_limit)) : Bool)))))) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :BAD-RETURN-ADDRESS JMP-ADDR)")
  else (pure ())
  (write_iptr proc_mode (Sail.BitVec.truncate jmp_addr 48))

def x86_far_jmp_op_en_d (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-FAR-JMP-OP/EN-D"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  if ((mod_var == 0b11#2) : Bool)
  then (x86_model_error ":SOURCE-OPERAND-NOT-MEMORY-LOCATION")
  else (pure ())
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let offset_size ← (( do
    (check_range 2 8
      (← (select_operand_size proc_mode false rex_byte false prefixes false false false))) ) :
    SailM Int )
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
  let (mem, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 0 (2 +i offset_size) inst_ac? true seg_reg p4?
      temp_rip rex_byte r_m mod_var sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip increment_rip_by)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let selector : (BitVec 16) := (Sail.BitVec.truncate mem 16)
  let offset ← (( do (pure (sail_mask 64 (← (bitslice mem 16 (ash_left_int offset_size 3))))) )
    : SailM (BitVec 64) )
  let sel_index : (BitVec 13) :=
    (_get_segment_selectorbits_index (Mk_segment_selectorbits selector))
  let sel_ti : (BitVec 1) := (_get_segment_selectorbits_ti (Mk_segment_selectorbits selector))
  let sel_rpl : (BitVec 2) := (_get_segment_selectorbits_rpl (Mk_segment_selectorbits selector))
  if (((sel_ti == 0#1) && (sel_index == 0b0000000000000#13)) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :GP-NULLSELECTOR 0)")
  else (pure ())
  let (dt_base_addr, dt_limit) ← (( do
    if ((sel_ti == 0#1) : Bool)
    then
      (do
        let gdtr ← (( do (pure (GetElem?.getElem! (← readReg strs) 0)) ) : SailM (BitVec 80) )
        let gdtr_base : (BitVec 64) :=
          if ((in_64bit_mode proc_mode) : Bool)
          then (_get_gdtr_idtrbits_base_addr (Mk_gdtr_idtrbits gdtr))
          else
            (Sail.BitVec.zeroExtend
              (Sail.BitVec.truncate (_get_gdtr_idtrbits_base_addr (Mk_gdtr_idtrbits gdtr)) 32) 64)
        let gdtr_limit : (BitVec 16) := (_get_gdtr_idtrbits_limit (Mk_gdtr_idtrbits gdtr))
        (pure (gdtr_base, (Sail.BitVec.zeroExtend gdtr_limit 32))))
    else
      (do
        let ldtr_base ← (( do (pure (GetElem?.getElem! (← readReg ssr_hidden_bases) 0)) ) :
          SailM (BitVec 64) )
        let ldtr_base : (BitVec 64) :=
          if ((in_64bit_mode proc_mode) : Bool)
          then ldtr_base
          else (Sail.BitVec.zeroExtend (Sail.BitVec.truncate ldtr_base 32) 64)
        let ldtr_limit ← (( do (pure (GetElem?.getElem! (← readReg ssr_hidden_limits) 0)) ) :
          SailM (BitVec 32) )
        (pure (ldtr_base, ldtr_limit))) ) : SailM ((BitVec 64) × (BitVec 32)) )
  let largest_address : Int := ((ash_left_int (BitVec.toNatInt sel_index) 3) +i 7)
  if (((BitVec.toNatInt dt_limit) <b largest_address) : Bool)
  then
    (x86_fault
      "(!!FAULT-FRESH :GP SEL-INDEX :GP-SELECTOR-LIMIT-CHECK-FAILED (LIST SELECTOR DT-BASE-ADDR DT-LIMIT))")
  else (pure ())
  let descriptor_addr : Int :=
    ((BitVec.toNatInt dt_base_addr) +i (BitVec.toNatInt
        (bits_of_int (ash_left_int (BitVec.toNatInt sel_index) 3) 16)))
  if ((! (← (canonical_address_p descriptor_addr))) : Bool)
  then (x86_model_error ":DESCRIPTOR-ADDR-VIRTUAL-MEMORY-ERROR")
  else (pure ())
  let descriptor ← (( do
    (pure (Sail.BitVec.truncate (← (rml_size 8 (bits_of_int descriptor_addr 48) ":X")) 64)) ) :
    SailM (BitVec 64) )
  let s : (BitVec 1) :=
    (_get_code_segment_descriptorbits_s (Mk_code_segment_descriptorbits descriptor))
  if ((s == 1#1) : Bool)
  then
    (do
      let msb_of_type : (BitVec 1) :=
        (_get_code_segment_descriptorbits_msb_of_type (Mk_code_segment_descriptorbits descriptor))
      if ((! (msb_of_type == 1#1)) : Bool)
      then (x86_fault "(!!FAULT-FRESH :GP SEL-INDEX :JMP-FAR-DATA-SEGMENT SEL-INDEX)")
      else (pure ())
      let d : (BitVec 1) :=
        (_get_code_segment_descriptorbits_d (Mk_code_segment_descriptorbits descriptor))
      if (((in_64bit_mode proc_mode) && (d == 1#1)) : Bool)
      then (x86_fault "(!!FAULT-FRESH :GP SEL-INDEX :CS.D=1-IN-64-BIT-MODE SEL-INDEX)")
      else (pure ())
      let cpl ← (( do
        (pure (_get_segment_selectorbits_rpl
            (Mk_segment_selectorbits (GetElem?.getElem! (← readReg seg_visibles) 1)))) ) : SailM
        (BitVec 2) )
      let dpl : (BitVec 2) :=
        (_get_code_segment_descriptorbits_dpl (Mk_code_segment_descriptorbits descriptor))
      let c : (BitVec 1) :=
        (_get_code_segment_descriptorbits_c (Mk_code_segment_descriptorbits descriptor))
      let allowed : Bool :=
        if ((c == 1#1) : Bool)
        then ((BitVec.toNatInt dpl) ≤b (BitVec.toNatInt cpl))
        else (((BitVec.toNatInt sel_rpl) ≤b (BitVec.toNatInt cpl)) && (cpl == dpl))
      if ((! allowed) : Bool)
      then
        (x86_fault
          "(!!FAULT-FRESH :GP SEL-INDEX :PRIVILEGE-CHECK-FAIL (ACONS :DPL DPL (ACONS :CPL CPL (ACONS :RPL SEL-RPL NIL))))")
      else (pure ())
      let p : (BitVec 1) :=
        (_get_code_segment_descriptorbits_p (Mk_code_segment_descriptorbits descriptor))
      if ((! (p == 1#1)) : Bool)
      then (x86_fault "(!!FAULT-FRESH :NP SEL-INDEX :CODE-SEGMENT-NOT-PRESENT SEL-INDEX)")
      else (pure ())
      let jmp_addr : (sbits 64) :=
        match offset_size with
        | 2 => (Sail.BitVec.zeroExtend (Sail.BitVec.truncate offset 16) 64)
        | 4 => (Sail.BitVec.zeroExtend (Sail.BitVec.truncate offset 32) 64)
        | _ => offset
      let jmp_addr_ok ← (( do
        if ((in_64bit_mode proc_mode) : Bool)
        then (canonical_address_p (BitVec.toInt jmp_addr))
        else
          (let limit15_0 : (BitVec 16) :=
            (_get_code_segment_descriptorbits_limit15_0 (Mk_code_segment_descriptorbits descriptor))
          let limit19_16 : (BitVec 4) :=
            (_get_code_segment_descriptorbits_limit19_16 (Mk_code_segment_descriptorbits descriptor))
          let limit : Int :=
            (changeSlice_int (ash_left_int (BitVec.toNatInt limit19_16) 16) 0 16
              (BitVec.toNatInt limit15_0))
          let g : (BitVec 1) :=
            (_get_code_segment_descriptorbits_g (Mk_code_segment_descriptorbits descriptor))
          let max_offset : Int :=
            if ((g == 1#1) : Bool)
            then ((ash_left_int limit 12) -i 1)
            else limit
          (pure ((BitVec.toInt jmp_addr) <b (max_offset : Int)))) ) : SailM Bool )
      if ((! jmp_addr_ok) : Bool)
      then (x86_fault "(!!FAULT-FRESH :GP 0 :NONCANONICAL-OR-OUTSIDE-SEGMENT-LIMIT JMP-ADDR)")
      else (pure ())
      let new_cs_visible : segment_selectorbits :=
        (_update_segment_selectorbits_rpl (Mk_segment_selectorbits selector) cpl)
      writeReg seg_visibles (vectorUpdate (← readReg seg_visibles) 1 new_cs_visible)
      writeReg seg_hidden_bases (vectorUpdate (← readReg seg_hidden_bases) 1 dt_base_addr)
      writeReg seg_hidden_limits (vectorUpdate (← readReg seg_hidden_limits) 1 dt_limit)
      writeReg seg_hidden_attrs (vectorUpdate (← readReg seg_hidden_attrs) 1
        (make_code_segment_attr_field descriptor))
      (write_iptr proc_mode (Sail.BitVec.truncate jmp_addr 48)))
  else
    (do
      if ((! (in_64bit_mode proc_mode)) : Bool)
      then (x86_model_error ":FAR-JMP-SYSTEM-UNIMPLEMENTED-IN-32-BIT-MODE")
      else (pure ())
      let largest_address : Int := ((ash_left_int (BitVec.toNatInt sel_index) 3) +i 15)
      if (((BitVec.toNatInt dt_limit) <b largest_address) : Bool)
      then
        (x86_fault
          "(!!FAULT-FRESH :GP SEL-INDEX :GP-SELECTOR-LIMIT-CHECK-FAILED (LIST SELECTOR DT-BASE-ADDR DT-LIMIT))")
      else (pure ())
      let descriptor ← (( do
        (pure (Sail.BitVec.truncate (← (rml_size 16 (bits_of_int descriptor_addr 48) ":X")) 128))
        ) : SailM (BitVec 128) )
      let (call_gate_desc?, reason2) : (Bool × (String × (BitVec 128))) :=
        (ia32e_valid_call_gate_segment_descriptor_p descriptor)
      if (call_gate_desc? : Bool)
      then
        (do
          let cpl ← (( do
            (pure (_get_segment_selectorbits_rpl
                (Mk_segment_selectorbits (GetElem?.getElem! (← readReg seg_visibles) 1)))) ) :
            SailM (BitVec 2) )
          let dpl : (BitVec 2) :=
            (_get_call_gate_descriptorbits_dpl (Mk_call_gate_descriptorbits descriptor))
          if ((! (((BitVec.toNatInt cpl) ≤b (BitVec.toNatInt dpl)) && (((BitVec.toNatInt sel_rpl) ≤b (BitVec.toNatInt
                     dpl)) : Bool))) : Bool)
          then
            (x86_fault
              "(!!FAULT-FRESH :GP SEL-INDEX :PRIVILEGE-CHECK-FAIL (ACONS :DPL DPL (ACONS :CPL CPL (ACONS :RPL SEL-RPL NIL))))")
          else (pure ())
          let cs_selector : (BitVec 16) :=
            (_get_call_gate_descriptorbits_selector (Mk_call_gate_descriptorbits descriptor))
          let cs_sel_index : (BitVec 13) :=
            (_get_segment_selectorbits_index (Mk_segment_selectorbits cs_selector))
          let cs_sel_ti : (BitVec 1) :=
            (_get_segment_selectorbits_ti (Mk_segment_selectorbits cs_selector))
          let cs_sel_rpl : (BitVec 2) :=
            (_get_segment_selectorbits_rpl (Mk_segment_selectorbits cs_selector))
          if (((cs_sel_ti == 0#1) && (cs_sel_index == 0b0000000000000#13)) : Bool)
          then (x86_fault "(!!FAULT-FRESH :GP 0 :CALL-GATE-CODE-SEGMENT-NULLSELECTOR 0)")
          else (pure ())
          let (cs_dt_base_addr, cs_dt_limit) ← (( do
            if ((sel_ti == 0#1) : Bool)
            then
              (do
                let gdtr ← (( do (pure (GetElem?.getElem! (← readReg strs) 0)) ) : SailM
                  (BitVec 80) )
                let gdtr_base : (BitVec 64) :=
                  (_get_gdtr_idtrbits_base_addr (Mk_gdtr_idtrbits gdtr))
                let gdtr_base : (BitVec 64) :=
                  if ((in_64bit_mode proc_mode) : Bool)
                  then gdtr_base
                  else (Sail.BitVec.zeroExtend (Sail.BitVec.truncate gdtr_base 32) 64)
                let gdtr_limit : (BitVec 16) := (_get_gdtr_idtrbits_limit (Mk_gdtr_idtrbits gdtr))
                (pure (gdtr_base, (Sail.BitVec.zeroExtend gdtr_limit 32))))
            else
              (do
                let ldtr_base ← (( do (pure (GetElem?.getElem! (← readReg ssr_hidden_bases) 0))
                  ) : SailM (BitVec 64) )
                let ldtr_base : (BitVec 64) :=
                  if ((in_64bit_mode proc_mode) : Bool)
                  then ldtr_base
                  else (Sail.BitVec.zeroExtend (Sail.BitVec.truncate ldtr_base 32) 64)
                let ldtr_limit ← (( do
                  (pure (GetElem?.getElem! (← readReg ssr_hidden_limits) 0)) ) : SailM (BitVec 32)
                  )
                (pure (ldtr_base, ldtr_limit))) ) : SailM ((BitVec 64) × (BitVec 32)) )
          let largest_address : Int := ((ash_left_int (BitVec.toNatInt cs_sel_index) 3) +i 7)
          if (((BitVec.toNatInt cs_dt_limit) <b largest_address) : Bool)
          then
            (x86_fault
              "(!!FAULT-FRESH :GP CS-SEL-INDEX :GP-SELECTOR-LIMIT-CHECK-FAILED (LIST CS-SELECTOR CS-DT-BASE-ADDR CS-DT-LIMIT))")
          else (pure ())
          let cs_descriptor_addr : Int :=
            ((BitVec.toNatInt cs_dt_base_addr) +i (BitVec.toNatInt
                (bits_of_int (ash_left_int (BitVec.toNatInt cs_sel_index) 3) 16)))
          if ((! (← (canonical_address_p cs_descriptor_addr))) : Bool)
          then (x86_model_error ":CS-DESCRIPTOR-ADDR-VIRTUAL-MEMORY-ERROR")
          else (pure ())
          let cs_descriptor ← (( do
            (pure (Sail.BitVec.truncate (← (rml_size 8 (bits_of_int cs_descriptor_addr 48) ":X"))
                64)) ) : SailM (BitVec 64) )
          let (valid?, reason) : (Bool × (String × (BitVec 64))) :=
            (ia32e_valid_code_segment_descriptor_p cs_descriptor)
          if ((! valid?) : Bool)
          then
            (x86_fault
              "(!!FAULT-FRESH :GP CS-SEL-INDEX :CALL-GATE-CODE-SEGMENT-DESCRIPTOR-INVALID (CONS REASON CS-DESCRIPTOR))")
          else (pure ())
          let cs_dpl : (BitVec 2) :=
            (_get_code_segment_descriptorbits_dpl (Mk_code_segment_descriptorbits cs_descriptor))
          let c_bit : (BitVec 1) :=
            (_get_code_segment_descriptorbits_c (Mk_code_segment_descriptorbits cs_descriptor))
          if ((((c_bit == 1#1) && ((! ((BitVec.toNatInt cs_dpl) ≤b (BitVec.toNatInt cpl))) : Bool)) || ((c_bit == 0#1) && (! (cs_dpl == cpl)))) : Bool)
          then
            (x86_fault
              "(!!FAULT-FRESH :GP CS-SEL-INDEX :PRIVILEGE-CHECK-FAIL (ACONS :C-BIT C-BIT (ACONS :CPL CPL (ACONS :CS-DPL CS-DPL NIL))))")
          else (pure ())
          let call_gate_offset15_0 : (BitVec 16) :=
            (_get_call_gate_descriptorbits_offset15_0 (Mk_call_gate_descriptorbits descriptor))
          let call_gate_offset31_16 : (BitVec 16) :=
            (_get_call_gate_descriptorbits_offset31_16 (Mk_call_gate_descriptorbits descriptor))
          let call_gate_offset63_32 : (BitVec 32) :=
            (_get_call_gate_descriptorbits_offset63_32 (Mk_call_gate_descriptorbits descriptor))
          let call_gate_offset31_0 : Int :=
            (changeSlice_int (ash_left_int (BitVec.toNatInt call_gate_offset31_16) 16) 0 16
              (BitVec.toNatInt call_gate_offset15_0))
          let call_gate_offset : Int :=
            (changeSlice_int (ash_left_int (BitVec.toNatInt call_gate_offset63_32) 32) 0 32
              call_gate_offset31_0)
          let jmp_addr : (sbits 64) :=
            match offset_size with
            | 2 => (Sail.BitVec.zeroExtend (bits_of_int call_gate_offset 16) 64)
            | 4 => (Sail.BitVec.zeroExtend (bits_of_int call_gate_offset 32) 64)
            | _ => (bits_of_int call_gate_offset 64)
          if ((! (← (canonical_address_p (BitVec.toInt jmp_addr)))) : Bool)
          then (x86_model_error ":TARGET-OFFSET-VIRTUAL-MEMORY-ERROR")
          else (pure ())
          let new_cs_visible : segment_selectorbits :=
            (_update_segment_selectorbits_rpl (Mk_segment_selectorbits cs_selector) cpl)
          writeReg seg_visibles (vectorUpdate (← readReg seg_visibles) 1 new_cs_visible)
          writeReg seg_hidden_bases (vectorUpdate (← readReg seg_hidden_bases) 1 cs_dt_base_addr)
          writeReg seg_hidden_limits (vectorUpdate (← readReg seg_hidden_limits) 1 cs_dt_limit)
          writeReg seg_hidden_attrs (vectorUpdate (← readReg seg_hidden_attrs) 1
            (make_code_segment_attr_field cs_descriptor))
          (write_iptr proc_mode (Sail.BitVec.truncate jmp_addr 48)))
      else
        (x86_fault
          "(!!FAULT-FRESH :GP SEL-INDEX :EITHER-BOTH-CODE-SEGMENT-OR-CALL-GATE-ARE-ABSENT-OR-SOME-OTHER-DESCRIPTOR-IS-PRESENT (CONS REASON2 DESCRIPTOR))"))

def x86_loop (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-LOOP"
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b001#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let counter_size ← (( do (select_address_size proc_mode (some prefixes)) ) : SailM address_size
    )
  let counter ← (( do (rgfi_size (bits_of_int counter_size 4) 0x1#4 rex_byte) ) : SailM
    (BitVec 64) )
  let counter : (BitVec 64) :=
    (sail_mask 64 (trunc counter_size (bits_of_int ((BitVec.toNatInt counter) -i 1) 64)))
  let zf ← (( do
    let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
    (pure (_get_rflagsbits_zf rflags_var)) ) : SailM (BitVec 1) )
  let branch_cond : Bool :=
    if ((opcode == 0xE2#8) : Bool)
    then (! (counter == 0x0000000000000000#64))
    else
      (if ((opcode == 0xE1#8) : Bool)
      then ((zf == 1#1) && (! (counter == 0x0000000000000000#64)))
      else ((zf == 0#1) && (! (counter == 0x0000000000000000#64))))
  if (branch_cond : Bool)
  then
    (do
      let rel8 ← (( do
        (rime_size proc_mode 1 (Sail.BitVec.signExtend temp_rip 64) 1 ":X" false
          { mem_ptr? := false }) ) : SailM (sbits 64) )
      let next_rip ← (( do
        (add_to_iptr proc_mode temp_rip (bits_of_int (1 +i (BitVec.toInt rel8)) 48)) ) : SailM
        (sbits 48) )
      (write_rgfi_size (bits_of_int counter_size 4) 0x1#4 counter rex_byte)
      (write_iptr proc_mode next_rip))
  else
    (do
      let next_rip ← (( do (add_to_iptr proc_mode temp_rip 0x000000000001#48) ) : SailM (sbits 48)
        )
      (write_rgfi_size (bits_of_int counter_size 4) 0x1#4 counter rex_byte)
      (write_iptr proc_mode next_rip))

