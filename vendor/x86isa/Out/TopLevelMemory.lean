import Out.Prelude
import Out.Structures
import Out.Registers
import Out.OpcodeExt
import Out.SegmentationStructures
import Out.LinearMemory
import Out.Segmentation
import Out.MemoryAccessors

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

/-- Type quantifiers: seg_reg : Nat, 0 ≤ seg_reg ∧ seg_reg ≤ 5 -/
def rme08 (proc_mode : proc_mode) (eff_addr : (BitVec 64)) (seg_reg : Nat) (r_x : String) : SailM (BitVec 8) := do
  if (((! (in_64bit_mode proc_mode)) && ((seg_reg == 1) && ((r_x == ":R") && (← do
             let attr ← (( do
               (pure (loghead_bits 16 (GetElem?.getElem! (← readReg seg_hidden_attrs) seg_reg))) )
               : SailM (BitVec 16) )
             let r : (BitVec 1) :=
               (_get_code_segment_descriptor_attributesbits_r
                 (Mk_code_segment_descriptor_attributesbits attr))
             (pure (r == 0#1)))))) : Bool)
  then (x86_model_error ":EXECUTE-ONLY-CODE-SEGMENT")
  else (pure ())
  let lin_addr ← (( do (ea_to_la proc_mode eff_addr seg_reg 1) ) : SailM (sbits 64) )
  (rml08 (Sail.BitVec.truncate lin_addr 48) r_x)

/-- Type quantifiers: seg_reg : Nat, 0 ≤ seg_reg ∧ seg_reg ≤ 5 -/
def rime08 (proc_mode : proc_mode) (eff_addr : (BitVec 64)) (seg_reg : Nat) (r_x : String) : SailM (BitVec 8) := do
  if (((! (in_64bit_mode proc_mode)) && ((seg_reg == 1) && ((r_x == ":R") && (← do
             let attr ← (( do
               (pure (loghead_bits 16 (GetElem?.getElem! (← readReg seg_hidden_attrs) seg_reg))) )
               : SailM (BitVec 16) )
             let r : (BitVec 1) :=
               (_get_code_segment_descriptor_attributesbits_r
                 (Mk_code_segment_descriptor_attributesbits attr))
             (pure (r == 0#1)))))) : Bool)
  then (x86_model_error ":EXECUTE-ONLY-CODE-SEGMENT")
  else (pure ())
  let lin_addr ← (( do (ea_to_la proc_mode eff_addr seg_reg 1) ) : SailM (sbits 64) )
  (riml08 (Sail.BitVec.truncate lin_addr 48) r_x)

/-- Type quantifiers: k_ex1110445_ : Bool, seg_reg : Nat, 0 ≤ seg_reg ∧ seg_reg ≤ 5 -/
def rme16 (proc_mode : proc_mode) (eff_addr : (BitVec 64)) (seg_reg : Nat) (r_x : String) (check_alignment? : Bool) : SailM (BitVec 16) := do
  if (((! (in_64bit_mode proc_mode)) && ((seg_reg == 1) && ((r_x == ":R") && (← do
             let attr ← (( do
               (pure (loghead_bits 16 (GetElem?.getElem! (← readReg seg_hidden_attrs) seg_reg))) )
               : SailM (BitVec 16) )
             let r : (BitVec 1) :=
               (_get_code_segment_descriptor_attributesbits_r
                 (Mk_code_segment_descriptor_attributesbits attr))
             (pure (r == 0#1)))))) : Bool)
  then (x86_model_error ":EXECUTE-ONLY-CODE-SEGMENT")
  else (pure ())
  let lin_addr ← (( do (ea_to_la proc_mode eff_addr seg_reg 2) ) : SailM (sbits 64) )
  if ((! ((! check_alignment?) || (← (address_aligned_p (Sail.BitVec.truncate lin_addr 48) 2 false)))) : Bool)
  then (x86_model_error ":UNALIGNED-LINEAR-ADDRESS")
  else (pure ())
  (rml16 (Sail.BitVec.truncate lin_addr 48) r_x)

/-- Type quantifiers: k_ex1110447_ : Bool, seg_reg : Nat, 0 ≤ seg_reg ∧ seg_reg ≤ 5 -/
def rime16 (proc_mode : proc_mode) (eff_addr : (BitVec 64)) (seg_reg : Nat) (r_x : String) (check_alignment? : Bool) : SailM (BitVec 16) := do
  if (((! (in_64bit_mode proc_mode)) && ((seg_reg == 1) && ((r_x == ":R") && (← do
             let attr ← (( do
               (pure (loghead_bits 16 (GetElem?.getElem! (← readReg seg_hidden_attrs) seg_reg))) )
               : SailM (BitVec 16) )
             let r : (BitVec 1) :=
               (_get_code_segment_descriptor_attributesbits_r
                 (Mk_code_segment_descriptor_attributesbits attr))
             (pure (r == 0#1)))))) : Bool)
  then (x86_model_error ":EXECUTE-ONLY-CODE-SEGMENT")
  else (pure ())
  let lin_addr ← (( do (ea_to_la proc_mode eff_addr seg_reg 2) ) : SailM (sbits 64) )
  if ((! ((! check_alignment?) || (← (address_aligned_p (Sail.BitVec.truncate lin_addr 48) 2 false)))) : Bool)
  then (x86_model_error ":UNALIGNED-LINEAR-ADDRESS")
  else (pure ())
  (riml16 (Sail.BitVec.truncate lin_addr 48) r_x)

def undefined_struct_rme32 (_ : Unit) : SailM struct_rme32 := do
  (pure { mem_ptr? := ← (undefined_bool ()) })

/-- Type quantifiers: k_ex1110449_ : Bool, seg_reg : Nat, 0 ≤ seg_reg ∧ seg_reg ≤ 5 -/
def rme32 (proc_mode : proc_mode) (eff_addr : (BitVec 64)) (seg_reg : Nat) (r_x : String) (check_alignment? : Bool) (keywords : struct_rme32) : SailM (BitVec 32) := do
  if (((! (in_64bit_mode proc_mode)) && ((seg_reg == 1) && ((r_x == ":R") && (← do
             let attr ← (( do
               (pure (loghead_bits 16 (GetElem?.getElem! (← readReg seg_hidden_attrs) seg_reg))) )
               : SailM (BitVec 16) )
             let r : (BitVec 1) :=
               (_get_code_segment_descriptor_attributesbits_r
                 (Mk_code_segment_descriptor_attributesbits attr))
             (pure (r == 0#1)))))) : Bool)
  then (x86_model_error ":EXECUTE-ONLY-CODE-SEGMENT")
  else (pure ())
  let lin_addr ← (( do (ea_to_la proc_mode eff_addr seg_reg 4) ) : SailM (sbits 64) )
  if ((! ((! check_alignment?) || (← (address_aligned_p (Sail.BitVec.truncate lin_addr 48) 4
             keywords.mem_ptr?)))) : Bool)
  then (x86_model_error ":UNALIGNED-LINEAR-ADDRESS")
  else (pure ())
  (rml32 (Sail.BitVec.truncate lin_addr 48) r_x)

def undefined_struct_rime32 (_ : Unit) : SailM struct_rime32 := do
  (pure { mem_ptr? := ← (undefined_bool ()) })

/-- Type quantifiers: k_ex1110451_ : Bool, seg_reg : Nat, 0 ≤ seg_reg ∧ seg_reg ≤ 5 -/
def rime32 (proc_mode : proc_mode) (eff_addr : (BitVec 64)) (seg_reg : Nat) (r_x : String) (check_alignment? : Bool) (keywords : struct_rime32) : SailM (BitVec 32) := do
  if (((! (in_64bit_mode proc_mode)) && ((seg_reg == 1) && ((r_x == ":R") && (← do
             let attr ← (( do
               (pure (loghead_bits 16 (GetElem?.getElem! (← readReg seg_hidden_attrs) seg_reg))) )
               : SailM (BitVec 16) )
             let r : (BitVec 1) :=
               (_get_code_segment_descriptor_attributesbits_r
                 (Mk_code_segment_descriptor_attributesbits attr))
             (pure (r == 0#1)))))) : Bool)
  then (x86_model_error ":EXECUTE-ONLY-CODE-SEGMENT")
  else (pure ())
  let lin_addr ← (( do (ea_to_la proc_mode eff_addr seg_reg 4) ) : SailM (sbits 64) )
  if ((! ((! check_alignment?) || (← (address_aligned_p (Sail.BitVec.truncate lin_addr 48) 4
             keywords.mem_ptr?)))) : Bool)
  then (x86_model_error ":UNALIGNED-LINEAR-ADDRESS")
  else (pure ())
  (riml32 (Sail.BitVec.truncate lin_addr 48) r_x)

/-- Type quantifiers: k_ex1110453_ : Bool, seg_reg : Nat, 0 ≤ seg_reg ∧ seg_reg ≤ 5 -/
def rme48 (proc_mode : proc_mode) (eff_addr : (BitVec 64)) (seg_reg : Nat) (r_x : String) (check_alignment? : Bool) : SailM (BitVec 48) := do
  if (((! (in_64bit_mode proc_mode)) && ((seg_reg == 1) && ((r_x == ":R") && (← do
             let attr ← (( do
               (pure (loghead_bits 16 (GetElem?.getElem! (← readReg seg_hidden_attrs) seg_reg))) )
               : SailM (BitVec 16) )
             let r : (BitVec 1) :=
               (_get_code_segment_descriptor_attributesbits_r
                 (Mk_code_segment_descriptor_attributesbits attr))
             (pure (r == 0#1)))))) : Bool)
  then (x86_model_error ":EXECUTE-ONLY-CODE-SEGMENT")
  else (pure ())
  let lin_addr ← (( do (ea_to_la proc_mode eff_addr seg_reg 6) ) : SailM (sbits 64) )
  if ((! ((! check_alignment?) || (← (address_aligned_p (Sail.BitVec.truncate lin_addr 48) 6 false)))) : Bool)
  then (x86_model_error ":UNALIGNED-LINEAR-ADDRESS")
  else (pure ())
  (rml48 (Sail.BitVec.truncate lin_addr 48) r_x)

/-- Type quantifiers: k_ex1110455_ : Bool, seg_reg : Nat, 0 ≤ seg_reg ∧ seg_reg ≤ 5 -/
def rme64 (proc_mode : proc_mode) (eff_addr : (BitVec 64)) (seg_reg : Nat) (r_x : String) (check_alignment? : Bool) : SailM (BitVec 64) := do
  if (((! (in_64bit_mode proc_mode)) && ((seg_reg == 1) && ((r_x == ":R") && (← do
             let attr ← (( do
               (pure (loghead_bits 16 (GetElem?.getElem! (← readReg seg_hidden_attrs) seg_reg))) )
               : SailM (BitVec 16) )
             let r : (BitVec 1) :=
               (_get_code_segment_descriptor_attributesbits_r
                 (Mk_code_segment_descriptor_attributesbits attr))
             (pure (r == 0#1)))))) : Bool)
  then (x86_model_error ":EXECUTE-ONLY-CODE-SEGMENT")
  else (pure ())
  let lin_addr ← (( do (ea_to_la proc_mode eff_addr seg_reg 8) ) : SailM (sbits 64) )
  if ((! ((! check_alignment?) || (← (address_aligned_p (Sail.BitVec.truncate lin_addr 48) 8 false)))) : Bool)
  then (x86_model_error ":UNALIGNED-LINEAR-ADDRESS")
  else (pure ())
  (rml64 (Sail.BitVec.truncate lin_addr 48) r_x)

/-- Type quantifiers: k_ex1110457_ : Bool, seg_reg : Nat, 0 ≤ seg_reg ∧ seg_reg ≤ 5 -/
def rime64 (proc_mode : proc_mode) (eff_addr : (BitVec 64)) (seg_reg : Nat) (r_x : String) (check_alignment? : Bool) : SailM (BitVec 64) := do
  if (((! (in_64bit_mode proc_mode)) && ((seg_reg == 1) && ((r_x == ":R") && (← do
             let attr ← (( do
               (pure (loghead_bits 16 (GetElem?.getElem! (← readReg seg_hidden_attrs) seg_reg))) )
               : SailM (BitVec 16) )
             let r : (BitVec 1) :=
               (_get_code_segment_descriptor_attributesbits_r
                 (Mk_code_segment_descriptor_attributesbits attr))
             (pure (r == 0#1)))))) : Bool)
  then (x86_model_error ":EXECUTE-ONLY-CODE-SEGMENT")
  else (pure ())
  let lin_addr ← (( do (ea_to_la proc_mode eff_addr seg_reg 8) ) : SailM (sbits 64) )
  if ((! ((! check_alignment?) || (← (address_aligned_p (Sail.BitVec.truncate lin_addr 48) 8 false)))) : Bool)
  then (x86_model_error ":UNALIGNED-LINEAR-ADDRESS")
  else (pure ())
  (riml64 (Sail.BitVec.truncate lin_addr 48) r_x)

/-- Type quantifiers: k_ex1110459_ : Bool, seg_reg : Nat, 0 ≤ seg_reg ∧ seg_reg ≤ 5 -/
def rme80 (proc_mode : proc_mode) (eff_addr : (BitVec 64)) (seg_reg : Nat) (r_x : String) (check_alignment? : Bool) : SailM (BitVec 80) := do
  if (((! (in_64bit_mode proc_mode)) && ((seg_reg == 1) && ((r_x == ":R") && (← do
             let attr ← (( do
               (pure (loghead_bits 16 (GetElem?.getElem! (← readReg seg_hidden_attrs) seg_reg))) )
               : SailM (BitVec 16) )
             let r : (BitVec 1) :=
               (_get_code_segment_descriptor_attributesbits_r
                 (Mk_code_segment_descriptor_attributesbits attr))
             (pure (r == 0#1)))))) : Bool)
  then (x86_model_error ":EXECUTE-ONLY-CODE-SEGMENT")
  else (pure ())
  let lin_addr ← (( do (ea_to_la proc_mode eff_addr seg_reg 10) ) : SailM (sbits 64) )
  if ((! ((! check_alignment?) || (← (address_aligned_p (Sail.BitVec.truncate lin_addr 48) 10
             false)))) : Bool)
  then (x86_model_error ":UNALIGNED-LINEAR-ADDRESS")
  else (pure ())
  (rml80 (Sail.BitVec.truncate lin_addr 48) r_x)

/-- Type quantifiers: k_ex1110461_ : Bool, seg_reg : Nat, 0 ≤ seg_reg ∧ seg_reg ≤ 5 -/
def rme128 (proc_mode : proc_mode) (eff_addr : (BitVec 64)) (seg_reg : Nat) (r_x : String) (check_alignment? : Bool) : SailM (BitVec 128) := do
  if (((! (in_64bit_mode proc_mode)) && ((seg_reg == 1) && ((r_x == ":R") && (← do
             let attr ← (( do
               (pure (loghead_bits 16 (GetElem?.getElem! (← readReg seg_hidden_attrs) seg_reg))) )
               : SailM (BitVec 16) )
             let r : (BitVec 1) :=
               (_get_code_segment_descriptor_attributesbits_r
                 (Mk_code_segment_descriptor_attributesbits attr))
             (pure (r == 0#1)))))) : Bool)
  then (x86_model_error ":EXECUTE-ONLY-CODE-SEGMENT")
  else (pure ())
  let lin_addr ← (( do (ea_to_la proc_mode eff_addr seg_reg 16) ) : SailM (sbits 64) )
  if ((! ((! check_alignment?) || (← (address_aligned_p (Sail.BitVec.truncate lin_addr 48) 16
             false)))) : Bool)
  then (x86_model_error ":UNALIGNED-LINEAR-ADDRESS")
  else (pure ())
  (rml128 (Sail.BitVec.truncate lin_addr 48) r_x)

/-- Type quantifiers: k_ex1110463_ : Bool, seg_reg : Nat, 0 ≤ seg_reg ∧ seg_reg ≤ 5 -/
def rme256 (proc_mode : proc_mode) (eff_addr : (BitVec 64)) (seg_reg : Nat) (r_x : String) (check_alignment? : Bool) : SailM (BitVec 256) := do
  if (((! (in_64bit_mode proc_mode)) && ((seg_reg == 1) && ((r_x == ":R") && (← do
             let attr ← (( do
               (pure (loghead_bits 16 (GetElem?.getElem! (← readReg seg_hidden_attrs) seg_reg))) )
               : SailM (BitVec 16) )
             let r : (BitVec 1) :=
               (_get_code_segment_descriptor_attributesbits_r
                 (Mk_code_segment_descriptor_attributesbits attr))
             (pure (r == 0#1)))))) : Bool)
  then (x86_model_error ":EXECUTE-ONLY-CODE-SEGMENT")
  else (pure ())
  let lin_addr ← (( do (ea_to_la proc_mode eff_addr seg_reg 32) ) : SailM (sbits 64) )
  if ((! ((! check_alignment?) || (← (address_aligned_p (Sail.BitVec.truncate lin_addr 48) 32
             false)))) : Bool)
  then (x86_model_error ":UNALIGNED-LINEAR-ADDRESS")
  else (pure ())
  (rml256 (Sail.BitVec.truncate lin_addr 48) r_x)

def undefined_struct_rme_size (_ : Unit) : SailM struct_rme_size := do
  (pure { mem_ptr? := ← (undefined_bool ()) })

/-- Type quantifiers: k_ex1110466_ : Bool, seg_reg : Nat, nbytes : Nat, List.elem nbytes
  [1, 2, 4, 6, 8, 10, 16, 32], 0 ≤ seg_reg ∧ seg_reg ≤ 5 -/
def rme_size (proc_mode : proc_mode) (nbytes : Nat) (eff_addr : (BitVec 64)) (seg_reg : Nat) (r_x : String) (check_alignment? : Bool) (keywords : struct_rme_size) : SailM (BitVec 256) := do
  if (((! (in_64bit_mode proc_mode)) && ((seg_reg == 1) && ((r_x == ":R") && (← do
             let attr ← (( do
               (pure (loghead_bits 16 (GetElem?.getElem! (← readReg seg_hidden_attrs) seg_reg))) )
               : SailM (BitVec 16) )
             let r : (BitVec 1) :=
               (_get_code_segment_descriptor_attributesbits_r
                 (Mk_code_segment_descriptor_attributesbits attr))
             (pure (r == 0#1)))))) : Bool)
  then (x86_model_error ":EXECUTE-ONLY-CODE-SEGMENT")
  else (pure ())
  let lin_addr ← (( do (ea_to_la proc_mode eff_addr seg_reg nbytes) ) : SailM (sbits 64) )
  if ((! ((! check_alignment?) || (← (address_aligned_p (Sail.BitVec.truncate lin_addr 48) nbytes
             keywords.mem_ptr?)))) : Bool)
  then (x86_model_error ":UNALIGNED-LINEAR-ADDRESS")
  else (pure ())
  (rml_size nbytes (Sail.BitVec.truncate lin_addr 48) r_x)

def undefined_struct_rime_size (_ : Unit) : SailM struct_rime_size := do
  (pure { mem_ptr? := ← (undefined_bool ()) })

/-- Type quantifiers: k_ex1110469_ : Bool, seg_reg : Nat, nbytes : Nat, List.elem nbytes
  [1, 2, 4, 8], 0 ≤ seg_reg ∧ seg_reg ≤ 5 -/
def rime_size (proc_mode : proc_mode) (nbytes : Nat) (eff_addr : (BitVec 64)) (seg_reg : Nat) (r_x : String) (check_alignment? : Bool) (keywords : struct_rime_size) : SailM (BitVec 64) := do
  if (((! (in_64bit_mode proc_mode)) && ((seg_reg == 1) && ((r_x == ":R") && (← do
             let attr ← (( do
               (pure (loghead_bits 16 (GetElem?.getElem! (← readReg seg_hidden_attrs) seg_reg))) )
               : SailM (BitVec 16) )
             let r : (BitVec 1) :=
               (_get_code_segment_descriptor_attributesbits_r
                 (Mk_code_segment_descriptor_attributesbits attr))
             (pure (r == 0#1)))))) : Bool)
  then (x86_model_error ":EXECUTE-ONLY-CODE-SEGMENT")
  else (pure ())
  let lin_addr ← (( do (ea_to_la proc_mode eff_addr seg_reg nbytes) ) : SailM (sbits 64) )
  if ((! ((! check_alignment?) || (← (address_aligned_p (Sail.BitVec.truncate lin_addr 48) nbytes
             keywords.mem_ptr?)))) : Bool)
  then (x86_model_error ":UNALIGNED-LINEAR-ADDRESS")
  else (pure ())
  (riml_size nbytes (Sail.BitVec.truncate lin_addr 48) r_x)

/-- Type quantifiers: seg_reg : Nat, 0 ≤ seg_reg ∧ seg_reg ≤ 5 -/
def wme08 (proc_mode : proc_mode) (eff_addr : (BitVec 64)) (seg_reg : Nat) (sailval : (BitVec 8)) : SailM Unit := do
  if (((! (in_64bit_mode proc_mode)) && ((seg_reg == 1) || (← do
           let attr ← (( do
             (pure (loghead_bits 16 (GetElem?.getElem! (← readReg seg_hidden_attrs) seg_reg))) ) :
             SailM (BitVec 16) )
           let w : (BitVec 1) :=
             (_get_data_segment_descriptor_attributesbits_w
               (Mk_data_segment_descriptor_attributesbits attr))
           (pure (w == 0#1))))) : Bool)
  then (x86_model_error ":NON-WRITABLE-SEGMENT")
  else (pure ())
  let lin_addr ← (( do (ea_to_la proc_mode eff_addr seg_reg 1) ) : SailM (sbits 64) )
  (wml08 (Sail.BitVec.truncate lin_addr 48) sailval)

/-- Type quantifiers: seg_reg : Nat, 0 ≤ seg_reg ∧ seg_reg ≤ 5 -/
def wime08 (proc_mode : proc_mode) (eff_addr : (BitVec 64)) (seg_reg : Nat) (sailval : (BitVec 8)) : SailM Unit := do
  if (((! (in_64bit_mode proc_mode)) && ((seg_reg == 1) || (← do
           let attr ← (( do
             (pure (loghead_bits 16 (GetElem?.getElem! (← readReg seg_hidden_attrs) seg_reg))) ) :
             SailM (BitVec 16) )
           let w : (BitVec 1) :=
             (_get_data_segment_descriptor_attributesbits_w
               (Mk_data_segment_descriptor_attributesbits attr))
           (pure (w == 0#1))))) : Bool)
  then (x86_model_error ":NON-WRITABLE-SEGMENT")
  else (pure ())
  let lin_addr ← (( do (ea_to_la proc_mode eff_addr seg_reg 1) ) : SailM (sbits 64) )
  (wiml08 (Sail.BitVec.truncate lin_addr 48) sailval)

/-- Type quantifiers: k_ex1110473_ : Bool, seg_reg : Nat, 0 ≤ seg_reg ∧ seg_reg ≤ 5 -/
def wme16 (proc_mode : proc_mode) (eff_addr : (BitVec 64)) (seg_reg : Nat) (sailval : (BitVec 16)) (check_alignment? : Bool) : SailM Unit := do
  if (((! (in_64bit_mode proc_mode)) && ((seg_reg == 1) || (← do
           let attr ← (( do
             (pure (loghead_bits 16 (GetElem?.getElem! (← readReg seg_hidden_attrs) seg_reg))) ) :
             SailM (BitVec 16) )
           let w : (BitVec 1) :=
             (_get_data_segment_descriptor_attributesbits_w
               (Mk_data_segment_descriptor_attributesbits attr))
           (pure (w == 0#1))))) : Bool)
  then (x86_model_error ":NON-WRITABLE-SEGMENT")
  else (pure ())
  let lin_addr ← (( do (ea_to_la proc_mode eff_addr seg_reg 2) ) : SailM (sbits 64) )
  if ((! ((! check_alignment?) || (← (address_aligned_p (Sail.BitVec.truncate lin_addr 48) 2 false)))) : Bool)
  then (x86_model_error ":UNALIGNED-LINEAR-ADDRESS")
  else (pure ())
  (wml16 (Sail.BitVec.truncate lin_addr 48) sailval)

/-- Type quantifiers: k_ex1110475_ : Bool, seg_reg : Nat, 0 ≤ seg_reg ∧ seg_reg ≤ 5 -/
def wime16 (proc_mode : proc_mode) (eff_addr : (BitVec 64)) (seg_reg : Nat) (sailval : (BitVec 16)) (check_alignment? : Bool) : SailM Unit := do
  if (((! (in_64bit_mode proc_mode)) && ((seg_reg == 1) || (← do
           let attr ← (( do
             (pure (loghead_bits 16 (GetElem?.getElem! (← readReg seg_hidden_attrs) seg_reg))) ) :
             SailM (BitVec 16) )
           let w : (BitVec 1) :=
             (_get_data_segment_descriptor_attributesbits_w
               (Mk_data_segment_descriptor_attributesbits attr))
           (pure (w == 0#1))))) : Bool)
  then (x86_model_error ":NON-WRITABLE-SEGMENT")
  else (pure ())
  let lin_addr ← (( do (ea_to_la proc_mode eff_addr seg_reg 2) ) : SailM (sbits 64) )
  if ((! ((! check_alignment?) || (← (address_aligned_p (Sail.BitVec.truncate lin_addr 48) 2 false)))) : Bool)
  then (x86_model_error ":UNALIGNED-LINEAR-ADDRESS")
  else (pure ())
  (wiml16 (Sail.BitVec.truncate lin_addr 48) sailval)

def undefined_struct_wme32 (_ : Unit) : SailM struct_wme32 := do
  (pure { mem_ptr? := ← (undefined_bool ()) })

/-- Type quantifiers: k_ex1110477_ : Bool, seg_reg : Nat, 0 ≤ seg_reg ∧ seg_reg ≤ 5 -/
def wme32 (proc_mode : proc_mode) (eff_addr : (BitVec 64)) (seg_reg : Nat) (sailval : (BitVec 32)) (check_alignment? : Bool) (keywords : struct_wme32) : SailM Unit := do
  if (((! (in_64bit_mode proc_mode)) && ((seg_reg == 1) || (← do
           let attr ← (( do
             (pure (loghead_bits 16 (GetElem?.getElem! (← readReg seg_hidden_attrs) seg_reg))) ) :
             SailM (BitVec 16) )
           let w : (BitVec 1) :=
             (_get_data_segment_descriptor_attributesbits_w
               (Mk_data_segment_descriptor_attributesbits attr))
           (pure (w == 0#1))))) : Bool)
  then (x86_model_error ":NON-WRITABLE-SEGMENT")
  else (pure ())
  let lin_addr ← (( do (ea_to_la proc_mode eff_addr seg_reg 4) ) : SailM (sbits 64) )
  if ((! ((! check_alignment?) || (← (address_aligned_p (Sail.BitVec.truncate lin_addr 48) 4
             keywords.mem_ptr?)))) : Bool)
  then (x86_model_error ":UNALIGNED-LINEAR-ADDRESS")
  else (pure ())
  (wml32 (Sail.BitVec.truncate lin_addr 48) sailval)

def undefined_struct_wime32 (_ : Unit) : SailM struct_wime32 := do
  (pure { mem_ptr? := ← (undefined_bool ()) })

/-- Type quantifiers: k_ex1110479_ : Bool, seg_reg : Nat, 0 ≤ seg_reg ∧ seg_reg ≤ 5 -/
def wime32 (proc_mode : proc_mode) (eff_addr : (BitVec 64)) (seg_reg : Nat) (sailval : (BitVec 32)) (check_alignment? : Bool) (keywords : struct_wime32) : SailM Unit := do
  if (((! (in_64bit_mode proc_mode)) && ((seg_reg == 1) || (← do
           let attr ← (( do
             (pure (loghead_bits 16 (GetElem?.getElem! (← readReg seg_hidden_attrs) seg_reg))) ) :
             SailM (BitVec 16) )
           let w : (BitVec 1) :=
             (_get_data_segment_descriptor_attributesbits_w
               (Mk_data_segment_descriptor_attributesbits attr))
           (pure (w == 0#1))))) : Bool)
  then (x86_model_error ":NON-WRITABLE-SEGMENT")
  else (pure ())
  let lin_addr ← (( do (ea_to_la proc_mode eff_addr seg_reg 4) ) : SailM (sbits 64) )
  if ((! ((! check_alignment?) || (← (address_aligned_p (Sail.BitVec.truncate lin_addr 48) 4
             keywords.mem_ptr?)))) : Bool)
  then (x86_model_error ":UNALIGNED-LINEAR-ADDRESS")
  else (pure ())
  (wiml32 (Sail.BitVec.truncate lin_addr 48) sailval)

/-- Type quantifiers: k_ex1110481_ : Bool, seg_reg : Nat, 0 ≤ seg_reg ∧ seg_reg ≤ 5 -/
def wme48 (proc_mode : proc_mode) (eff_addr : (BitVec 64)) (seg_reg : Nat) (sailval : (BitVec 48)) (check_alignment? : Bool) : SailM Unit := do
  if (((! (in_64bit_mode proc_mode)) && ((seg_reg == 1) || (← do
           let attr ← (( do
             (pure (loghead_bits 16 (GetElem?.getElem! (← readReg seg_hidden_attrs) seg_reg))) ) :
             SailM (BitVec 16) )
           let w : (BitVec 1) :=
             (_get_data_segment_descriptor_attributesbits_w
               (Mk_data_segment_descriptor_attributesbits attr))
           (pure (w == 0#1))))) : Bool)
  then (x86_model_error ":NON-WRITABLE-SEGMENT")
  else (pure ())
  let lin_addr ← (( do (ea_to_la proc_mode eff_addr seg_reg 6) ) : SailM (sbits 64) )
  if ((! ((! check_alignment?) || (← (address_aligned_p (Sail.BitVec.truncate lin_addr 48) 6 false)))) : Bool)
  then (x86_model_error ":UNALIGNED-LINEAR-ADDRESS")
  else (pure ())
  (wml48 (Sail.BitVec.truncate lin_addr 48) sailval)

/-- Type quantifiers: k_ex1110483_ : Bool, seg_reg : Nat, 0 ≤ seg_reg ∧ seg_reg ≤ 5 -/
def wme64 (proc_mode : proc_mode) (eff_addr : (BitVec 64)) (seg_reg : Nat) (sailval : (BitVec 64)) (check_alignment? : Bool) : SailM Unit := do
  if (((! (in_64bit_mode proc_mode)) && ((seg_reg == 1) || (← do
           let attr ← (( do
             (pure (loghead_bits 16 (GetElem?.getElem! (← readReg seg_hidden_attrs) seg_reg))) ) :
             SailM (BitVec 16) )
           let w : (BitVec 1) :=
             (_get_data_segment_descriptor_attributesbits_w
               (Mk_data_segment_descriptor_attributesbits attr))
           (pure (w == 0#1))))) : Bool)
  then (x86_model_error ":NON-WRITABLE-SEGMENT")
  else (pure ())
  let lin_addr ← (( do (ea_to_la proc_mode eff_addr seg_reg 8) ) : SailM (sbits 64) )
  if ((! ((! check_alignment?) || (← (address_aligned_p (Sail.BitVec.truncate lin_addr 48) 8 false)))) : Bool)
  then (x86_model_error ":UNALIGNED-LINEAR-ADDRESS")
  else (pure ())
  (wml64 (Sail.BitVec.truncate lin_addr 48) sailval)

/-- Type quantifiers: k_ex1110485_ : Bool, seg_reg : Nat, 0 ≤ seg_reg ∧ seg_reg ≤ 5 -/
def wime64 (proc_mode : proc_mode) (eff_addr : (BitVec 64)) (seg_reg : Nat) (sailval : (BitVec 64)) (check_alignment? : Bool) : SailM Unit := do
  if (((! (in_64bit_mode proc_mode)) && ((seg_reg == 1) || (← do
           let attr ← (( do
             (pure (loghead_bits 16 (GetElem?.getElem! (← readReg seg_hidden_attrs) seg_reg))) ) :
             SailM (BitVec 16) )
           let w : (BitVec 1) :=
             (_get_data_segment_descriptor_attributesbits_w
               (Mk_data_segment_descriptor_attributesbits attr))
           (pure (w == 0#1))))) : Bool)
  then (x86_model_error ":NON-WRITABLE-SEGMENT")
  else (pure ())
  let lin_addr ← (( do (ea_to_la proc_mode eff_addr seg_reg 8) ) : SailM (sbits 64) )
  if ((! ((! check_alignment?) || (← (address_aligned_p (Sail.BitVec.truncate lin_addr 48) 8 false)))) : Bool)
  then (x86_model_error ":UNALIGNED-LINEAR-ADDRESS")
  else (pure ())
  (wiml64 (Sail.BitVec.truncate lin_addr 48) sailval)

/-- Type quantifiers: k_ex1110487_ : Bool, seg_reg : Nat, 0 ≤ seg_reg ∧ seg_reg ≤ 5 -/
def wme80 (proc_mode : proc_mode) (eff_addr : (BitVec 64)) (seg_reg : Nat) (sailval : (BitVec 80)) (check_alignment? : Bool) : SailM Unit := do
  if (((! (in_64bit_mode proc_mode)) && ((seg_reg == 1) || (← do
           let attr ← (( do
             (pure (loghead_bits 16 (GetElem?.getElem! (← readReg seg_hidden_attrs) seg_reg))) ) :
             SailM (BitVec 16) )
           let w : (BitVec 1) :=
             (_get_data_segment_descriptor_attributesbits_w
               (Mk_data_segment_descriptor_attributesbits attr))
           (pure (w == 0#1))))) : Bool)
  then (x86_model_error ":NON-WRITABLE-SEGMENT")
  else (pure ())
  let lin_addr ← (( do (ea_to_la proc_mode eff_addr seg_reg 10) ) : SailM (sbits 64) )
  if ((! ((! check_alignment?) || (← (address_aligned_p (Sail.BitVec.truncate lin_addr 48) 10
             false)))) : Bool)
  then (x86_model_error ":UNALIGNED-LINEAR-ADDRESS")
  else (pure ())
  (wml80 (Sail.BitVec.truncate lin_addr 48) sailval)

/-- Type quantifiers: k_ex1110489_ : Bool, seg_reg : Nat, 0 ≤ seg_reg ∧ seg_reg ≤ 5 -/
def wme128 (proc_mode : proc_mode) (eff_addr : (BitVec 64)) (seg_reg : Nat) (sailval : (BitVec 128)) (check_alignment? : Bool) : SailM Unit := do
  if (((! (in_64bit_mode proc_mode)) && ((seg_reg == 1) || (← do
           let attr ← (( do
             (pure (loghead_bits 16 (GetElem?.getElem! (← readReg seg_hidden_attrs) seg_reg))) ) :
             SailM (BitVec 16) )
           let w : (BitVec 1) :=
             (_get_data_segment_descriptor_attributesbits_w
               (Mk_data_segment_descriptor_attributesbits attr))
           (pure (w == 0#1))))) : Bool)
  then (x86_model_error ":NON-WRITABLE-SEGMENT")
  else (pure ())
  let lin_addr ← (( do (ea_to_la proc_mode eff_addr seg_reg 16) ) : SailM (sbits 64) )
  if ((! ((! check_alignment?) || (← (address_aligned_p (Sail.BitVec.truncate lin_addr 48) 16
             false)))) : Bool)
  then (x86_model_error ":UNALIGNED-LINEAR-ADDRESS")
  else (pure ())
  (wml128 (Sail.BitVec.truncate lin_addr 48) sailval)

/-- Type quantifiers: k_ex1110491_ : Bool, seg_reg : Nat, 0 ≤ seg_reg ∧ seg_reg ≤ 5 -/
def wme256 (proc_mode : proc_mode) (eff_addr : (BitVec 64)) (seg_reg : Nat) (sailval : (BitVec 256)) (check_alignment? : Bool) : SailM Unit := do
  if (((! (in_64bit_mode proc_mode)) && ((seg_reg == 1) || (← do
           let attr ← (( do
             (pure (loghead_bits 16 (GetElem?.getElem! (← readReg seg_hidden_attrs) seg_reg))) ) :
             SailM (BitVec 16) )
           let w : (BitVec 1) :=
             (_get_data_segment_descriptor_attributesbits_w
               (Mk_data_segment_descriptor_attributesbits attr))
           (pure (w == 0#1))))) : Bool)
  then (x86_model_error ":NON-WRITABLE-SEGMENT")
  else (pure ())
  let lin_addr ← (( do (ea_to_la proc_mode eff_addr seg_reg 32) ) : SailM (sbits 64) )
  if ((! ((! check_alignment?) || (← (address_aligned_p (Sail.BitVec.truncate lin_addr 48) 32
             false)))) : Bool)
  then (x86_model_error ":UNALIGNED-LINEAR-ADDRESS")
  else (pure ())
  (wml256 (Sail.BitVec.truncate lin_addr 48) sailval)

def undefined_struct_wme_size (_ : Unit) : SailM struct_wme_size := do
  (pure { mem_ptr? := ← (undefined_bool ()) })

/-- Type quantifiers: k_ex1110494_ : Bool, seg_reg : Nat, nbytes : Nat, List.elem nbytes
  [1, 2, 4, 6, 8, 10, 16, 32], 0 ≤ seg_reg ∧ seg_reg ≤ 5 -/
def wme_size (proc_mode : proc_mode) (nbytes : Nat) (eff_addr : (BitVec 64)) (seg_reg : Nat) (sailval : (BitVec 256)) (check_alignment? : Bool) (keywords : struct_wme_size) : SailM Unit := do
  if (((! (in_64bit_mode proc_mode)) && ((seg_reg == 1) || (← do
           let attr ← (( do
             (pure (loghead_bits 16 (GetElem?.getElem! (← readReg seg_hidden_attrs) seg_reg))) ) :
             SailM (BitVec 16) )
           let w : (BitVec 1) :=
             (_get_data_segment_descriptor_attributesbits_w
               (Mk_data_segment_descriptor_attributesbits attr))
           (pure (w == 0#1))))) : Bool)
  then (x86_model_error ":NON-WRITABLE-SEGMENT")
  else (pure ())
  let lin_addr ← (( do (ea_to_la proc_mode eff_addr seg_reg nbytes) ) : SailM (sbits 64) )
  if ((! ((! check_alignment?) || (← (address_aligned_p (Sail.BitVec.truncate lin_addr 48) nbytes
             keywords.mem_ptr?)))) : Bool)
  then (x86_model_error ":UNALIGNED-LINEAR-ADDRESS")
  else (pure ())
  (wml_size nbytes (Sail.BitVec.truncate lin_addr 48) (BitVec.toNatInt sailval))

def undefined_struct_wime_size (_ : Unit) : SailM struct_wime_size := do
  (pure { mem_ptr? := ← (undefined_bool ()) })

/-- Type quantifiers: k_ex1110497_ : Bool, seg_reg : Nat, nbytes : Nat, List.elem nbytes
  [1, 2, 4, 8], 0 ≤ seg_reg ∧ seg_reg ≤ 5 -/
def wime_size (proc_mode : proc_mode) (nbytes : Nat) (eff_addr : (BitVec 64)) (seg_reg : Nat) (sailval : (BitVec 128)) (check_alignment? : Bool) (keywords : struct_wime_size) : SailM Unit := do
  if (((! (in_64bit_mode proc_mode)) && ((seg_reg == 1) || (← do
           let attr ← (( do
             (pure (loghead_bits 16 (GetElem?.getElem! (← readReg seg_hidden_attrs) seg_reg))) ) :
             SailM (BitVec 16) )
           let w : (BitVec 1) :=
             (_get_data_segment_descriptor_attributesbits_w
               (Mk_data_segment_descriptor_attributesbits attr))
           (pure (w == 0#1))))) : Bool)
  then (x86_model_error ":NON-WRITABLE-SEGMENT")
  else (pure ())
  let lin_addr ← (( do (ea_to_la proc_mode eff_addr seg_reg nbytes) ) : SailM (sbits 64) )
  if ((! ((! check_alignment?) || (← (address_aligned_p (Sail.BitVec.truncate lin_addr 48) nbytes
             keywords.mem_ptr?)))) : Bool)
  then (x86_model_error ":UNALIGNED-LINEAR-ADDRESS")
  else (pure ())
  (wiml_size nbytes (Sail.BitVec.truncate lin_addr 48) (BitVec.toNatInt sailval))

