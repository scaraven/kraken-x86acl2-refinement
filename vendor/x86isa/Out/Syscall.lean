import Out.Flow
import Out.Option
import Out.Prelude
import Out.Structures
import Out.Registers
import Out.RegisterAccessors
import Out.OpcodeExt
import Out.SegmentationStructures
import Out.RegisterReadersAndWriters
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

def x86_syscall (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-SYSCALL"
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let ia32_efer ← (( do (pure (Sail.BitVec.truncate (← (read_msr 0)) 12)) ) : SailM (BitVec 12)
    )
  let ia32_efer_sce : (BitVec 1) := (_get_ia32_eferbits_sce (Mk_ia32_eferbits ia32_efer))
  if ((eq_bits_nat ia32_efer_sce 0) : Bool)
  then (x86_fault "(!!FAULT-FRESH :UD NIL :IA32-EFER-SCE=0 (CONS 'IA32_EFER IA32-EFER))")
  else (pure ())
  let cs_attr ← (( do (pure (GetElem?.getElem! (← readReg seg_hidden_attrs) 1)) ) : SailM
    (BitVec 16) )
  (write_rgfi 1 (Sail.BitVec.signExtend temp_rip 64))
  let lstar ← (( do (read_msr 5) ) : SailM (BitVec 64) )
  let lstar_addr : (sbits 64) := lstar
  if ((! (← (canonical_address_p (BitVec.toInt lstar_addr)))) : Bool)
  then (x86_model_error ":LSTAR-NOT-CANONICAL")
  else (pure ())
  (write_rip (Sail.BitVec.truncate lstar_addr 48))
  let eflags ← (( do readReg rflags ) : SailM rflagsbits )
  (wr64 0xB#4 (Sail.BitVec.zeroExtend eflags 64))
  let fmask ← (( do (read_msr 6) ) : SailM (BitVec 64) )
  let not_fmask : (BitVec 64) := (Complement.complement fmask)
  let new_eflags : (BitVec 32) :=
    (Sail.BitVec.truncate ((Sail.BitVec.zeroExtend eflags 64) &&& not_fmask) 32)
  writeReg rflags (Mk_rflagsbits new_eflags)
  let star ← (( do (read_msr 4) ) : SailM (BitVec 64) )
  let new_cs_selector : (BitVec 16) := ((Sail.BitVec.extractLsb star 47 32) &&& 0xFFFC#16)
  writeReg seg_visibles (vectorUpdate (← readReg seg_visibles) 1 new_cs_selector)
  let cs_hidden_base_addr : Int := 0
  let cs_hidden_limit : Int := 4294967295
  let cs_attr : code_segment_descriptor_attributesbits :=
    (_update_code_segment_descriptor_attributesbits_g
      (_update_code_segment_descriptor_attributesbits_d
        (_update_code_segment_descriptor_attributesbits_l
          (_update_code_segment_descriptor_attributesbits_p
            (_update_code_segment_descriptor_attributesbits_dpl
              (_update_code_segment_descriptor_attributesbits_s
                (_update_code_segment_descriptor_attributesbits_msb_of_type
                  (_update_code_segment_descriptor_attributesbits_c
                    (_update_code_segment_descriptor_attributesbits_r
                      (_update_code_segment_descriptor_attributesbits_a
                        (Mk_code_segment_descriptor_attributesbits cs_attr) 1#1) 1#1) 0#1) 1#1) 1#1)
              0b00#2) 1#1) 1#1) 0#1) 1#1)
  writeReg seg_hidden_bases (vectorUpdate (← readReg seg_hidden_bases) 1
    (bits_of_int cs_hidden_base_addr 64))
  writeReg seg_hidden_limits (vectorUpdate (← readReg seg_hidden_limits) 1
    (bits_of_int cs_hidden_limit 32))
  writeReg seg_hidden_attrs (vectorUpdate (← readReg seg_hidden_attrs) 1 cs_attr)
  let new_ss_selector : Int := ((BitVec.toNatInt (Sail.BitVec.extractLsb star 47 32)) +i 8)
  if ((! (fits_in_signed_bitvector 16 new_ss_selector)) : Bool)
  then (x86_model_error ":NEW-SS-SELECTOR-TOO-LARGE")
  else (pure ())
  writeReg seg_visibles (vectorUpdate (← readReg seg_visibles) 2 (bits_of_int new_ss_selector 16))
  let ss_hidden_base_addr : Int := 0
  let ss_hidden_limit : Int := 4294967295
  let ss_attr ← (( do (pure (GetElem?.getElem! (← readReg seg_hidden_attrs) 2)) ) : SailM
    (BitVec 16) )
  let ss_attr : data_segment_descriptor_attributesbits :=
    (_update_data_segment_descriptor_attributesbits_g
      (_update_data_segment_descriptor_attributesbits_d_b
        (_update_data_segment_descriptor_attributesbits_p
          (_update_data_segment_descriptor_attributesbits_dpl
            (_update_data_segment_descriptor_attributesbits_s
              (_update_data_segment_descriptor_attributesbits_msb_of_type
                (_update_data_segment_descriptor_attributesbits_e
                  (_update_data_segment_descriptor_attributesbits_w
                    (_update_data_segment_descriptor_attributesbits_a
                      (Mk_data_segment_descriptor_attributesbits ss_attr) 1#1) 1#1) 0#1) 0#1) 1#1)
            0b00#2) 1#1) 1#1) 1#1)
  writeReg seg_hidden_bases (vectorUpdate (← readReg seg_hidden_bases) 2
    (bits_of_int ss_hidden_base_addr 64))
  writeReg seg_hidden_limits (vectorUpdate (← readReg seg_hidden_limits) 2
    (bits_of_int ss_hidden_limit 32))
  writeReg seg_hidden_attrs (vectorUpdate (← readReg seg_hidden_attrs) 2 ss_attr)

def x86_syscall_both_views (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-SYSCALL-BOTH-VIEWS"
  if ((← readReg app_view) : Bool)
  then
    (unimplemented_x86_syscall_app_view proc_mode start_rip temp_rip prefixes rex_byte opcode modr_m
      sib)
  else (x86_syscall proc_mode start_rip temp_rip prefixes rex_byte opcode modr_m sib)

def x86_sysret (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-SYSRET"
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  if ((! (logbitp_bits 3 rex_byte)) : Bool)
  then (x86_model_error ":UNSUPPORTED-SYSRET-BECAUSE-REX.W!=1")
  else (pure ())
  let ia32_efer ← (( do (pure (Sail.BitVec.truncate (← (read_msr 0)) 12)) ) : SailM (BitVec 12)
    )
  let ia32_efer_sce : (BitVec 1) := (_get_ia32_eferbits_sce (Mk_ia32_eferbits ia32_efer))
  if ((eq_bits_nat ia32_efer_sce 0) : Bool)
  then (x86_fault "(!!FAULT-FRESH :UD NIL :IA32-EFER-SCE=0 (CONS 'IA32_EFER IA32-EFER))")
  else (pure ())
  let current_cs_register ← (( do (pure (GetElem?.getElem! (← readReg seg_visibles) 1)) ) :
    SailM (BitVec 16) )
  let cpl : (BitVec 2) :=
    (_get_segment_selectorbits_rpl (Mk_segment_selectorbits current_cs_register))
  if ((! (0b00#2 == cpl)) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :CPL!=0 (CONS 'CS-REGISTER CURRENT-CS-REGISTER))")
  else (pure ())
  let rcx_var ← (( do (rgfi 1) ) : SailM (sbits 64) )
  if ((! (← (canonical_address_p (BitVec.toInt rcx_var)))) : Bool)
  then (x86_model_error ":RCX-NON-CANONICAL")
  else (pure ())
  (write_rip (Sail.BitVec.truncate rcx_var 48))
  let r11_var ← (( do (pure (Sail.BitVec.truncate (← (rgfi 11)) 32)) ) : SailM (BitVec 32) )
  writeReg rflags (Mk_rflagsbits ((r11_var &&& 0x003C7FD7#32) ||| 0x00000002#32))
  let star ← (( do (read_msr 4) ) : SailM (BitVec 64) )
  let new_cs_selector : Int := ((BitVec.toNatInt (Sail.BitVec.extractLsb star 63 48)) +i 16)
  if ((! (fits_in_signed_bitvector 16 new_cs_selector)) : Bool)
  then (x86_model_error ":NEW-CS-SELECTOR-TOO-LARGE")
  else (pure ())
  let new_cs_selector : segment_selectorbits :=
    (_update_segment_selectorbits_rpl (Mk_segment_selectorbits (bits_of_int new_cs_selector 16))
      0b11#2)
  writeReg seg_visibles (vectorUpdate (← readReg seg_visibles) 1 new_cs_selector)
  let cs_base_addr : Int := 0
  let cs_limit : Int := 4294967295
  let cs_attr ← (( do (pure (GetElem?.getElem! (← readReg seg_hidden_attrs) 1)) ) : SailM
    (BitVec 16) )
  let cs_attr : code_segment_descriptor_attributesbits :=
    (_update_code_segment_descriptor_attributesbits_g
      (_update_code_segment_descriptor_attributesbits_d
        (_update_code_segment_descriptor_attributesbits_l
          (_update_code_segment_descriptor_attributesbits_p
            (_update_code_segment_descriptor_attributesbits_dpl
              (_update_code_segment_descriptor_attributesbits_s
                (_update_code_segment_descriptor_attributesbits_msb_of_type
                  (_update_code_segment_descriptor_attributesbits_c
                    (_update_code_segment_descriptor_attributesbits_r
                      (_update_code_segment_descriptor_attributesbits_a
                        (Mk_code_segment_descriptor_attributesbits cs_attr) 1#1) 1#1) 0#1) 1#1) 1#1)
              0b11#2) 1#1) 1#1) 0#1) 1#1)
  writeReg seg_hidden_bases (vectorUpdate (← readReg seg_hidden_bases) 1
    (bits_of_int cs_base_addr 64))
  writeReg seg_hidden_limits (vectorUpdate (← readReg seg_hidden_limits) 1
    (bits_of_int cs_limit 32))
  writeReg seg_hidden_attrs (vectorUpdate (← readReg seg_hidden_attrs) 1 cs_attr)
  let new_ss_selector : Int := ((BitVec.toNatInt (Sail.BitVec.extractLsb star 63 48)) +i 8)
  if ((! (fits_in_signed_bitvector 16 new_ss_selector)) : Bool)
  then (x86_model_error ":NEW-SS-SELECTOR-TOO-LARGE")
  else (pure ())
  let new_ss_selector : segment_selectorbits :=
    (_update_segment_selectorbits_rpl (Mk_segment_selectorbits (bits_of_int new_ss_selector 16))
      0b11#2)
  writeReg seg_visibles (vectorUpdate (← readReg seg_visibles) 2 new_ss_selector)
  let ss_base_addr : Int := 0
  let ss_limit : Int := 4294967295
  let ss_attr ← (( do (pure (GetElem?.getElem! (← readReg seg_hidden_attrs) 2)) ) : SailM
    (BitVec 16) )
  let ss_attr : data_segment_descriptor_attributesbits :=
    (_update_data_segment_descriptor_attributesbits_g
      (_update_data_segment_descriptor_attributesbits_d_b
        (_update_data_segment_descriptor_attributesbits_p
          (_update_data_segment_descriptor_attributesbits_dpl
            (_update_data_segment_descriptor_attributesbits_s
              (_update_data_segment_descriptor_attributesbits_msb_of_type
                (_update_data_segment_descriptor_attributesbits_e
                  (_update_data_segment_descriptor_attributesbits_w
                    (_update_data_segment_descriptor_attributesbits_a
                      (Mk_data_segment_descriptor_attributesbits ss_attr) 1#1) 1#1) 0#1) 0#1) 1#1)
            0b11#2) 1#1) 1#1) 1#1)
  writeReg seg_hidden_bases (vectorUpdate (← readReg seg_hidden_bases) 2
    (bits_of_int ss_base_addr 64))
  writeReg seg_hidden_limits (vectorUpdate (← readReg seg_hidden_limits) 2
    (bits_of_int ss_limit 32))
  writeReg seg_hidden_attrs (vectorUpdate (← readReg seg_hidden_attrs) 2 ss_attr)

