import Out.Prelude
import Out.Structures
import Out.Registers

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

def undefined_proc_mode (_ : Unit) : SailM proc_mode := do
  (internal_pick [Mode_64bit, Mode_Compatibility, Mode_Protected, Mode_Real, Mode_SMM])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 4 -/
def proc_mode_of_num (arg_ : Nat) : proc_mode :=
  match arg_ with
  | 0 => Mode_64bit
  | 1 => Mode_Compatibility
  | 2 => Mode_Protected
  | 3 => Mode_Real
  | _ => Mode_SMM

def num_of_proc_mode (arg_ : proc_mode) : Int :=
  match arg_ with
  | .Mode_64bit => 0
  | .Mode_Compatibility => 1
  | .Mode_Protected => 2
  | .Mode_Real => 3
  | .Mode_SMM => 4

def in_64bit_mode (proc_mode : proc_mode) : Bool :=
  match proc_mode with
  | .Mode_64bit => true
  | _ => false

def in_compatibility_mode (proc_mode : proc_mode) : Bool :=
  match proc_mode with
  | .Mode_Compatibility => true
  | _ => false

def in_protected_mode (proc_mode : proc_mode) : Bool :=
  match proc_mode with
  | .Mode_Protected => true
  | _ => false

def in_real_mode (proc_mode : proc_mode) : Bool :=
  match proc_mode with
  | .Mode_Real => true
  | _ => false

def in_system_management_mode (proc_mode : proc_mode) : Bool :=
  match proc_mode with
  | .Mode_SMM => true
  | _ => false

def Mk_code_segment_descriptor_attributesbits (v : (BitVec 16)) : (BitVec 16) :=
  v

def n64_bit_modep (_ : Unit) : SailM Bool := do
  let ia32_efer ← (( do (pure (Sail.BitVec.truncate (← (read_msr 0)) 12)) ) : SailM (BitVec 12)
    )
  let ia32_efer_lma : (BitVec 1) := (_get_ia32_eferbits_lma (Mk_ia32_eferbits ia32_efer))
  let cs_attr ← (( do (pure (GetElem?.getElem! (← readReg seg_hidden_attrs) 1)) ) : SailM
    (BitVec 16) )
  let cs_l : (BitVec 1) :=
    (_get_code_segment_descriptor_attributesbits_l
      (Mk_code_segment_descriptor_attributesbits cs_attr))
  (pure ((ia32_efer_lma == 1#1) && (cs_l == 1#1)))

def x86_operation_mode (_ : Unit) : SailM proc_mode := do
  if ((← (n64_bit_modep ())) : Bool)
  then (pure Mode_64bit)
  else (pure Mode_Compatibility)

def undefined_prefixes (_ : Unit) : SailM (BitVec 52) := do
  (undefined_bitvector 52)

def Mk_prefixes (v : (BitVec 52)) : (BitVec 52) :=
  v

def _get_prefixes_adr (v : (BitVec 52)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 43 36)

def _update_prefixes_adr (v : (BitVec 52)) (x : (BitVec 8)) : (BitVec 52) :=
  (Sail.BitVec.updateSubrange v 43 36 x)

def _set_prefixes_adr (r_ref : (RegisterRef (BitVec 52))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_prefixes_adr r v)

def _get_prefixes_lck (v : (BitVec 52)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 11 4)

def _update_prefixes_lck (v : (BitVec 52)) (x : (BitVec 8)) : (BitVec 52) :=
  (Sail.BitVec.updateSubrange v 11 4 x)

def _set_prefixes_lck (r_ref : (RegisterRef (BitVec 52))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_prefixes_lck r v)

def _get_prefixes_num (v : (BitVec 52)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 3 0)

def _update_prefixes_num (v : (BitVec 52)) (x : (BitVec 4)) : (BitVec 52) :=
  (Sail.BitVec.updateSubrange v 3 0 x)

def _set_prefixes_num (r_ref : (RegisterRef (BitVec 52))) (v : (BitVec 4)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_prefixes_num r v)

def _get_prefixes_nxt (v : (BitVec 52)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 51 44)

def _update_prefixes_nxt (v : (BitVec 52)) (x : (BitVec 8)) : (BitVec 52) :=
  (Sail.BitVec.updateSubrange v 51 44 x)

def _set_prefixes_nxt (r_ref : (RegisterRef (BitVec 52))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_prefixes_nxt r v)

def _get_prefixes_opr (v : (BitVec 52)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 35 28)

def _update_prefixes_opr (v : (BitVec 52)) (x : (BitVec 8)) : (BitVec 52) :=
  (Sail.BitVec.updateSubrange v 35 28 x)

def _set_prefixes_opr (r_ref : (RegisterRef (BitVec 52))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_prefixes_opr r v)

def _get_prefixes_rep (v : (BitVec 52)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 19 12)

def _update_prefixes_rep (v : (BitVec 52)) (x : (BitVec 8)) : (BitVec 52) :=
  (Sail.BitVec.updateSubrange v 19 12 x)

def _set_prefixes_rep (r_ref : (RegisterRef (BitVec 52))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_prefixes_rep r v)

def _get_prefixes_seg (v : (BitVec 52)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 27 20)

def _update_prefixes_seg (v : (BitVec 52)) (x : (BitVec 8)) : (BitVec 52) :=
  (Sail.BitVec.updateSubrange v 27 20 x)

def _set_prefixes_seg (r_ref : (RegisterRef (BitVec 52))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_prefixes_seg r v)

/-- Type quantifiers: cnt : Nat, 0 ≤ cnt ∧ cnt ≤ 15 -/
def is_ext_prefix_byte (proc_mode : proc_mode) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (cnt : Nat) (byte : (BitVec 8)) : Bool :=
  false

/-- Type quantifiers: cnt : Nat, 0 ≤ cnt ∧ cnt ≤ 15 -/
def process_ext_prefix_byte (proc_mode : proc_mode) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (cnt : Nat) (byte : (BitVec 8)) : ((BitVec 52) × (BitVec 8) × Bool) :=
  (prefixes, rex_byte, false)

def ext_one_byte_opcode_execute (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : Bool :=
  false

def ext_two_byte_opcode_execute (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (mandatory_prefix : (BitVec 8)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : Bool :=
  false

def ext_vex_0f_execute (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (vex_prefixes : (BitVec 24)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : Bool :=
  false

def ext_vex_0f38_execute (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (vex_prefixes : (BitVec 24)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : Bool :=
  false

def ext_vex_0f3a_execute (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (vex_prefixes : (BitVec 24)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : Bool :=
  false

def ext_evex_0f_execute (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (evex_prefixes : (BitVec 32)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : Bool :=
  false

def ext_evex_0f38_execute (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (evex_prefixes : (BitVec 32)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : Bool :=
  false

def ext_evex_0f3a_execute (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (evex_prefixes : (BitVec 32)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : Bool :=
  false

def unimplemented_x86_syscall_app_view (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  sailThrow ((Syscall ()))

/-- Type quantifiers: x_0 : Int -/
def unimplemented_mmx (x_0 : Int) : SailM (BitVec 64) := do
  (x86_model_error "MMX registers not modelled")

/-- Type quantifiers: x_0 : Int -/
def unimplemented_bang_mmx (x_0 : Int) (x_1 : (BitVec 64)) : SailM Unit := do
  (x86_model_error "MMX registers not modelled")

def unimplemented_mmx_instruction_updates (_ : Unit) : SailM Unit := do
  (x86_model_error "MMX registers not modelled")

def unimplemented_x86_crc32 (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "CRC32 not modelled")

/-- Type quantifiers: x_0 : Int -/
def unimplemented_get_segment_descriptor (x_0 : Int) (x_1 : (BitVec 16)) : SailM (BitVec 64) := do
  (x86_model_error "segment descriptor loads not modelled")

/-- Type quantifiers: x_0 : Int -/
def unimplemented_load_segment_reg (x_0 : Int) (x_1 : (BitVec 16)) (x_2 : (BitVec 64)) : SailM Unit := do
  (x86_model_error "segment descriptor loads not modelled")

def unimplemented_x86_ltr (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "LTR not modelled")

def unimplemented_three_byte_opcode_decode_and_execute (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : Unit) : SailM Unit := do
  (x86_model_error "three-byte opcodes (0F 38 / 0F 3A) not in translated slice")

def unimplemented_x86_exec_peripherals (_ : Unit) : SailM Unit := do
  (x86_model_error "peripherals not modelled")

def unimplemented_handle_faults (_ : Unit) : SailM Unit := do
  (x86_model_error "fault servicing not modelled")

