import Out.Option
import Out.Prelude
import Out.Structures
import Out.Registers
import Out.RegisterAccessors
import Out.OpcodeExt
import Out.SegmentationStructures
import Out.RegisterReadersAndWriters
import Out.MemoryAccessors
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

def x86_call_e8_op_en_m (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-CALL-E8-OP/EN-M"
  let offset_size ← (( do
    (check_range 0 4
      (← (select_operand_size proc_mode false rex_byte false prefixes false true true))) ) : SailM
    Int )
  let rel16_32 ← (( do
    (pure (Sail.BitVec.truncate
        (← (rime_size proc_mode offset_size (Sail.BitVec.signExtend temp_rip 64) 1 ":X" false
            { mem_ptr? := false })) 32)) ) : SailM (sbits 32) )
  let next_rip ← (( do
    (pure (Sail.BitVec.signExtend
        (← (add_to_iptr proc_mode temp_rip (bits_of_int offset_size 48))) 49)) ) : SailM
    (sbits 49) )
  let badlength? : (Option Int) :=
    (check_instruction_length start_rip (Sail.BitVec.truncate next_rip 48) 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let call_rip ← (( do
    (add_to_iptr proc_mode (Sail.BitVec.truncate next_rip 48) (Sail.BitVec.signExtend rel16_32 48))
    ) : SailM (sbits 48) )
  let rsp_var ← (( do (read_sptr proc_mode) ) : SailM (sbits 64) )
  let addr_size ← (( do (select_address_size proc_mode none) ) : SailM address_size )
  let new_rsp ← (( do (add_to_sptr proc_mode rsp_var (bits_of_int (Neg.neg addr_size) 64)) ) :
    SailM (sbits 64) )
  if ((in_64bit_mode proc_mode) : Bool)
  then
    (wime_size Mode_64bit addr_size (Sail.BitVec.signExtend (Sail.BitVec.truncate new_rsp 48) 64) 2
      (Sail.BitVec.signExtend next_rip 128) (← (alignment_checking_enabled_p ()))
      { mem_ptr? := false })
  else
    (wme_size proc_mode addr_size (Sail.BitVec.signExtend (Sail.BitVec.truncate new_rsp 48) 64) 2
      (if ((addr_size == 2) : Bool)
      then
        (Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend (Sail.BitVec.truncate next_rip 16) 32) 128)
      else (Sail.BitVec.zeroExtend (Sail.BitVec.truncate next_rip 32) 128))
      (← (alignment_checking_enabled_p ())) { mem_ptr? := false })
  (write_iptr proc_mode call_rip)
  (write_sptr proc_mode new_rsp)

def x86_call_ff_2_op_en_m (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-CALL-FF/2-OP/EN-M"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let operand_size ← (( do
    (check_range 2 8
      (← (select_operand_size proc_mode false rex_byte false prefixes true true true))) ) : SailM
    Int )
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
  let (call_rip, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 0 operand_size inst_ac? false seg_reg p4?
      temp_rip rex_byte r_m mod_var sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let call_rip : (sbits 64) := (Sail.BitVec.truncate call_rip 64)
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let next_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip next_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let call_rip : (sbits 64) :=
    if ((in_64bit_mode proc_mode) : Bool)
    then call_rip
    else call_rip
  if ((! (← do
         if ((in_64bit_mode proc_mode) : Bool)
         then (canonical_address_p (BitVec.toInt call_rip))
         else
           (pure ((0 ≤b (BitVec.toInt call_rip)) && (← do
                 (pure ((BitVec.toInt call_rip) ≤b (BitVec.toNatInt
                       (GetElem?.getElem! (← readReg seg_hidden_limits) 1))))))))) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :BAD-RETURN-ADDRESS CALL-RIP)")
  else (pure ())
  let rsp_var ← (( do (read_sptr proc_mode) ) : SailM (sbits 64) )
  let rip_size ← (( do
    if ((in_64bit_mode proc_mode) : Bool)
    then (pure 8)
    else
      (do
        if ((in_compatibility_mode proc_mode) : Bool)
        then
          (do
            let cs_attr ← (( do (pure (GetElem?.getElem! (← readReg seg_hidden_attrs) 1)) ) :
              SailM (BitVec 16) )
            let cs_d : (BitVec 1) :=
              (_get_code_segment_descriptor_attributesbits_d
                (Mk_code_segment_descriptor_attributesbits cs_attr))
            if ((cs_d == 1#1) : Bool)
            then (pure 4)
            else (pure 2))
        else (pure 0)) ) : SailM Int )
  let new_rsp ← (( do (add_to_sptr proc_mode rsp_var (bits_of_int (Neg.neg rip_size) 64)) ) :
    SailM (sbits 64) )
  let check_alignment? ← (( do (alignment_checking_enabled_p ()) ) : SailM Bool )
  match rip_size with
  | 8 =>
    (wime_size proc_mode (← (member_check_1_2_4_8 rip_size)) new_rsp 2
      (Sail.BitVec.signExtend next_rip 128) check_alignment? { mem_ptr? := false })
  | 4 =>
    (wme_size proc_mode (← (member_check_1_2_4_6_8_10_16_32 rip_size)) new_rsp 2
      (Sail.BitVec.zeroExtend (Sail.BitVec.truncate next_rip 32) 128) check_alignment?
      { mem_ptr? := false })
  | 2 =>
    (wme_size proc_mode (← (member_check_1_2_4_6_8_10_16_32 rip_size)) new_rsp 2
      (Sail.BitVec.zeroExtend (Sail.BitVec.truncate next_rip 16) 128) check_alignment?
      { mem_ptr? := false })
  | _ => (x86_model_error ":NOT-IMPLEMENTED")
  (write_iptr proc_mode (Sail.BitVec.truncate call_rip 48))
  (write_sptr proc_mode new_rsp)

def x86_ret (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-RET"
  let rsp_var ← (( do (read_sptr proc_mode) ) : SailM (sbits 64) )
  let operand_size ← (( do
    (check_range 2 8
      (← (select_operand_size proc_mode false rex_byte false (Mk_prefixes 0x0000000000000#52) true
          true true))) ) : SailM Int )
  let new_rsp ← (( do
    if ((! (opcode == 0xC2#8)) : Bool)
    then
      (do
        let new_rsp ← (( do (add_to_sptr proc_mode rsp_var (bits_of_int operand_size 64)) ) :
          SailM (sbits 64) )
        (pure (Sail.BitVec.truncate new_rsp 48)))
    else
      (do
        let imm16 ← (( do (rme16 proc_mode (Sail.BitVec.signExtend temp_rip 64) 1 ":X" false) ) :
          SailM (BitVec 16) )
        let new_rsp ← (( do
          (add_to_sptr proc_mode rsp_var (bits_of_int (operand_size +i (BitVec.toNatInt imm16)) 64))
          ) : SailM (sbits 64) )
        (pure (Sail.BitVec.truncate new_rsp 48))) ) : SailM (sbits 48) )
  let badlength? : Bool :=
    ((opcode == 0xC2#8) && (is_some (check_instruction_length start_rip temp_rip 0b010#3)))
  if (badlength? : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let check_alignment? ← (( do (alignment_checking_enabled_p ()) ) : SailM Bool )
  let tos ← (( do
    if ((operand_size == 8) : Bool)
    then (rime_size proc_mode operand_size rsp_var 2 ":R" check_alignment? { mem_ptr? := false })
    else
      (pure (Sail.BitVec.truncate
          (← (rme_size proc_mode operand_size rsp_var 2 ":R" check_alignment?
              { mem_ptr? := false })) 64)) ) : SailM (sbits 64) )
  if ((! (← do
         if ((in_64bit_mode proc_mode) : Bool)
         then (canonical_address_p (BitVec.toInt tos))
         else
           (do
             let cs_limit ← (( do (pure (GetElem?.getElem! (← readReg seg_hidden_limits) 1)) ) :
               SailM (BitVec 32) )
             (pure ((opcode == 0xCB#8) || (((0 ≤b (BitVec.toInt tos)) && (((BitVec.toInt tos) ≤b (BitVec.toNatInt
                       cs_limit)) : Bool)) : Bool)))))) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :BAD-RETURN-ADDRESS TOS)")
  else (pure ())
  let new_rsp ← (( do
    if ((opcode == 0xCB#8) : Bool)
    then
      (do
        let cs_selector ← (( do
          (rme_size proc_mode operand_size (Sail.BitVec.signExtend new_rsp 64) 2 ":R"
            check_alignment? { mem_ptr? := false }) ) : SailM (BitVec 256) )
        let cs_selector : (BitVec 16) := (loghead_bits 16 cs_selector)
        let cs_descriptor ← (( do (unimplemented_get_segment_descriptor 1 cs_selector) ) : SailM
          (BitVec 64) )
        (unimplemented_load_segment_reg 1 cs_selector cs_descriptor)
        (add_to_sptr proc_mode (Sail.BitVec.signExtend new_rsp 64) (bits_of_int operand_size 64)))
    else (pure (Sail.BitVec.signExtend new_rsp 64)) ) : SailM (sbits 64) )
  if (((← (fault ())) || (← (ms ()))) : Bool)
  then (pure ())
  else
    (do
      (write_sptr proc_mode new_rsp)
      (write_rip (Sail.BitVec.truncate tos 48)))

def x86_leave (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-LEAVE"
  let operand_size ← (( do
    (check_range 2 8
      (← (select_operand_size proc_mode false rex_byte false prefixes true true false))) ) : SailM
    Int )
  let stack_address_size ← (( do (select_stack_address_size proc_mode) ) : SailM Int )
  let rbp_ebp_bp ← (( do (rgfi_size (bits_of_int stack_address_size 4) 0x5#4 0x00#8) ) : SailM
    (BitVec 64) )
  let inst_ac? ← (( do (alignment_checking_enabled_p ()) ) : SailM Bool )
  let sailval ← (( do
    (rme_size proc_mode operand_size rbp_ebp_bp 2 ":R" inst_ac? { mem_ptr? := false }) ) : SailM
    (BitVec 256) )
  let new_rsp ← (( do (add_to_sptr proc_mode rbp_ebp_bp (bits_of_int operand_size 64)) ) : SailM
    (sbits 64) )
  (write_rgfi_size (bits_of_int operand_size 4) 0x5#4 (Sail.BitVec.truncate sailval 64) rex_byte)
  (write_sptr proc_mode new_rsp)
  (write_iptr proc_mode temp_rip)

/-- Type quantifiers: k_ex1100577_ : Bool, operand_size : Nat, count : Nat, fuel : Int, 0 ≤ count
  ∧ count ≤ 31, 2 ≤ operand_size ∧ operand_size ≤ 8 -/
def x86_enter_copy_nested_frame_pointers_fuel (fuel : Int) (proc_mode : proc_mode) (count : Nat) (operand_size : Nat) (frame_ptr : (BitVec 64)) (rsp_var : (BitVec 64)) (check_alignment? : Bool) : SailM (BitVec 64) := do
  if ((fuel ≤b 0) : Bool)
  then (x86_model_error "recursion fuel exhausted in x86_enter_copy_nested_frame_pointers")
  else
    (do
      if ((count == 0) : Bool)
      then (pure rsp_var)
      else
        (do
          let frame_ptr ← (( do
            (add_to_sptr proc_mode frame_ptr (bits_of_int (Neg.neg operand_size) 64)) ) : SailM
            (sbits 64) )
          let sailval ← (( do
            (rme_size proc_mode (← (member_check_1_2_4_6_8_10_16_32 operand_size)) frame_ptr 2
              ":R" check_alignment? { mem_ptr? := false }) ) : SailM (BitVec 256) )
          let rsp_var ← (( do
            (add_to_sptr proc_mode rsp_var (bits_of_int (Neg.neg operand_size) 64)) ) : SailM
            (sbits 64) )
          (wme_size proc_mode (← (member_check_1_2_4_6_8_10_16_32 operand_size)) rsp_var 2
            (Sail.BitVec.truncate sailval 128) check_alignment? { mem_ptr? := false })
          (x86_enter_copy_nested_frame_pointers_fuel (fuel -i 1) proc_mode
            (← (check_range 0 31 (count -i 1))) operand_size frame_ptr rsp_var check_alignment?)))
termination_by (let (fuel, _, _, _, _, _, _) :=
  (fuel, proc_mode, count, operand_size, frame_ptr, rsp_var, check_alignment?)
fuel).toNat

/-- Type quantifiers: k_ex1100581_ : Bool, operand_size : Nat, count : Nat, 0 ≤ count ∧
  count ≤ 31, 2 ≤ operand_size ∧ operand_size ≤ 8 -/
def x86_enter_copy_nested_frame_pointers (proc_mode : proc_mode) (count : Nat) (operand_size : Nat) (frame_ptr : (BitVec 64)) (rsp_var : (BitVec 64)) (check_alignment? : Bool) : SailM (BitVec 64) := do
  (x86_enter_copy_nested_frame_pointers_fuel 1024 proc_mode count operand_size frame_ptr rsp_var
    check_alignment?)

def x86_enter (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-ENTER"
  let operand_size ← (( do
    (check_range 2 8
      (← (select_operand_size proc_mode false rex_byte false prefixes true true false))) ) : SailM
    Int )
  let alloc_size ← (( do (rme16 proc_mode (Sail.BitVec.signExtend temp_rip 64) 1 ":X" false) ) :
    SailM (BitVec 16) )
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip 0x000000000002#48) ) : SailM (sbits 48) )
  let nesting_byte ← (( do (rme08 proc_mode (Sail.BitVec.signExtend temp_rip 64) 1 ":X") ) : SailM
    (BitVec 8) )
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip 0x000000000001#48) ) : SailM (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let nesting_level : Nat := (BitVec.toNatInt (loghead_bits 5 nesting_byte))
  let check_alignment? ← (( do (alignment_checking_enabled_p ()) ) : SailM Bool )
  let rbp_var ← (( do (rgfi_size (bits_of_int operand_size 4) 0x5#4 0x00#8) ) : SailM (BitVec 64)
    )
  let rsp_var ← (( do (read_sptr proc_mode) ) : SailM (sbits 64) )
  let rsp_var ← (( do (add_to_sptr proc_mode rsp_var (bits_of_int (Neg.neg operand_size) 64)) ) :
    SailM (sbits 64) )
  (wme_size proc_mode operand_size rsp_var 2 (Sail.BitVec.zeroExtend rbp_var 128) check_alignment?
    { mem_ptr? := false })
  let frame_temp : (sbits 64) := rsp_var
  let rsp_var ← (( do
    if ((nesting_level == 0) : Bool)
    then (pure rsp_var)
    else
      (do
        let stack_address_size ← (( do (select_stack_address_size proc_mode) ) : SailM Int )
        let frame_ptr ← (( do (rgfi_size (bits_of_int stack_address_size 4) 0x5#4 0x00#8) ) :
          SailM (sbits 64) )
        let rsp_var ← (( do
          (x86_enter_copy_nested_frame_pointers proc_mode
            (← (check_range 0 31 (nesting_level -i 1))) operand_size frame_ptr rsp_var
            check_alignment?) ) : SailM (sbits 64) )
        let rsp_var ← (( do
          (add_to_sptr proc_mode rsp_var (bits_of_int (Neg.neg operand_size) 64)) ) : SailM
          (sbits 64) )
        (wme_size proc_mode operand_size rsp_var 2
          (bits_of_int (loghead_int (ash_left_int operand_size 3) (BitVec.toInt frame_temp)) 128)
          check_alignment? { mem_ptr? := false })
        (pure rsp_var)) ) : SailM (sbits 64) )
  let rsp_var ← (( do
    (add_to_sptr proc_mode rsp_var (bits_of_int (Neg.neg (BitVec.toNatInt alloc_size)) 64)) ) :
    SailM (sbits 64) )
  (write_rgfi_size (bits_of_int operand_size 4) 0x5#4
    (bits_of_int (loghead_int (ash_left_int operand_size 3) (BitVec.toInt frame_temp)) 64) rex_byte)
  (write_sptr proc_mode rsp_var)
  (write_iptr proc_mode temp_rip)

