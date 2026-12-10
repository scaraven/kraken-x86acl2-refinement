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

def x86_push_general_register (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-PUSH-GENERAL-REGISTER"
  let operand_size ← (( do
    (select_operand_size proc_mode false rex_byte false prefixes true true false) ) : SailM Int )
  let rsp_var ← (( do (read_sptr proc_mode) ) : SailM (sbits 64) )
  let new_rsp ← (( do (add_to_sptr proc_mode rsp_var (bits_of_int (Neg.neg operand_size) 64)) ) :
    SailM (sbits 64) )
  let reg : (BitVec 3) := (loghead_bits 3 opcode)
  let sailval ← (( do
    (rgfi_size (bits_of_int operand_size 4) (reg_index reg rex_byte 0b00#2) rex_byte) ) : SailM
    (BitVec 64) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  (wme_size proc_mode operand_size (Sail.BitVec.signExtend (Sail.BitVec.truncate new_rsp 48) 64) 2
    (Sail.BitVec.zeroExtend sailval 256) (← (alignment_checking_enabled_p ()))
    { mem_ptr? := false })
  (write_sptr proc_mode new_rsp)
  (write_iptr proc_mode temp_rip)

def x86_push_ev (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-PUSH-EV"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let operand_size ← (( do
    (select_operand_size proc_mode false rex_byte false prefixes true true false) ) : SailM Int )
  let rsp_var ← (( do (read_sptr proc_mode) ) : SailM (sbits 64) )
  let new_rsp ← (( do (add_to_sptr proc_mode rsp_var (bits_of_int (Neg.neg operand_size) 64)) ) :
    SailM (sbits 64) )
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let (e, increment_rip_by, e_addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 0 operand_size true false seg_reg p4? temp_rip
      rex_byte r_m mod_var sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  (wme_size proc_mode operand_size (Sail.BitVec.signExtend (Sail.BitVec.truncate new_rsp 48) 64) 2
    (Sail.BitVec.truncate e 256) (← (alignment_checking_enabled_p ())) { mem_ptr? := false })
  (write_sptr proc_mode new_rsp)
  (write_iptr proc_mode temp_rip)

def x86_push_i (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-PUSH-I"
  let byte_imm? : Bool := (opcode == 0x6A#8)
  let imm_size ← (( do
    (select_operand_size proc_mode byte_imm? rex_byte true prefixes false false false) ) : SailM Int
    )
  let operand_size ← (( do
    (select_operand_size proc_mode false rex_byte false prefixes true true false) ) : SailM Int )
  let rsp_var ← (( do (read_sptr proc_mode) ) : SailM (sbits 64) )
  let new_rsp ← (( do (add_to_sptr proc_mode rsp_var (bits_of_int (Neg.neg operand_size) 64)) ) :
    SailM (sbits 64) )
  let imm ← (( do
    (pure (Sail.BitVec.truncate
        (← (rime_size proc_mode imm_size (Sail.BitVec.signExtend temp_rip 64) 1 ":X" false
            { mem_ptr? := false })) 32)) ) : SailM (sbits 32) )
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int imm_size 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  (wme_size proc_mode operand_size new_rsp 2
    (bits_of_int (loghead_int (ash_left_int operand_size 3) (BitVec.toInt imm)) 256)
    (← (alignment_checking_enabled_p ())) { mem_ptr? := false })
  (write_sptr proc_mode new_rsp)
  (write_iptr proc_mode temp_rip)

def x86_push_segment_register (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-PUSH-SEGMENT-REGISTER"
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let operand_size ← (( do
    (select_operand_size proc_mode false rex_byte false prefixes true true false) ) : SailM Int )
  let rsp_var ← (( do (read_sptr proc_mode) ) : SailM (sbits 64) )
  let new_rsp ← (( do (add_to_sptr proc_mode rsp_var (bits_of_int (Neg.neg operand_size) 64)) ) :
    SailM (sbits 64) )
  let sailval ← (( do
    (pure (GetElem?.getElem! (← readReg seg_visibles)
        (let v_134 := opcode
        if ((eq_bits_nat v_134 14) : Bool)
        then 1
        else
          (if ((eq_bits_nat v_134 22) : Bool)
          then 2
          else
            (if ((eq_bits_nat v_134 30) : Bool)
            then 3
            else
              (if ((eq_bits_nat v_134 6) : Bool)
              then 0
              else
                (if ((eq_bits_nat v_134 160) : Bool)
                then 4
                else 5)))) : Int))) ) : SailM (BitVec 16) )
  (wme_size proc_mode
    (if ((operand_size == 4) : Bool)
    then 2
    else operand_size) (Sail.BitVec.signExtend (Sail.BitVec.truncate new_rsp 48) 64) 2
    (Sail.BitVec.zeroExtend sailval 256) (← (alignment_checking_enabled_p ()))
    { mem_ptr? := false })
  (write_sptr proc_mode new_rsp)
  (write_iptr proc_mode temp_rip)

def x86_pop_general_register (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-POP-GENERAL-REGISTER"
  let operand_size ← (( do
    (select_operand_size proc_mode false rex_byte false prefixes true true false) ) : SailM Int )
  let rsp_var ← (( do (read_sptr proc_mode) ) : SailM (sbits 64) )
  let new_rsp ← (( do (add_to_sptr proc_mode rsp_var (bits_of_int operand_size 64)) ) : SailM
    (sbits 64) )
  let sailval ← (( do
    (rme_size proc_mode operand_size rsp_var 2 ":R" (← (alignment_checking_enabled_p ()))
      { mem_ptr? := false }) ) : SailM (BitVec 256) )
  let reg : (BitVec 8) := (opcode &&& 0x07#8)
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  (write_sptr proc_mode new_rsp)
  (write_rgfi_size (bits_of_int operand_size 4)
    (reg_index (Sail.BitVec.truncate reg 3) rex_byte 0b00#2) (Sail.BitVec.truncate sailval 64)
    rex_byte)
  (write_iptr proc_mode temp_rip)

def x86_pop_ev (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-POP-EV"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let operand_size ← (( do
    (select_operand_size proc_mode false rex_byte false prefixes true true false) ) : SailM Int )
  let rsp_var ← (( do (read_sptr proc_mode) ) : SailM (sbits 64) )
  let new_rsp ← (( do (add_to_sptr proc_mode rsp_var (bits_of_int operand_size 64)) ) : SailM
    (sbits 64) )
  let check_alignment? ← (( do (alignment_checking_enabled_p ()) ) : SailM Bool )
  let sailval ← (( do
    (rme_size proc_mode operand_size rsp_var 2 ":R" check_alignment? { mem_ptr? := false }) ) :
    SailM (BitVec 256) )
  let (_, increment_rip_by) ← (( do
    if ((mod_var == 0b11#2) : Bool)
    then (pure (0x0000000000000000#64, 0))
    else (x86_effective_addr proc_mode p4? temp_rip rex_byte r_m mod_var sib 0b000#3) ) : SailM
    ((sbits 64) × Int) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let next_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip next_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  (write_sptr proc_mode new_rsp)
  let (addr, _) ← (( do
    if ((mod_var == 0b11#2) : Bool)
    then (pure (0x0000000000000000#64, 0))
    else (x86_effective_addr proc_mode p4? temp_rip rex_byte r_m mod_var sib 0b000#3) ) : SailM
    ((sbits 64) × Int) )
  (x86_operand_to_reg_mem proc_mode operand_size check_alignment? false
    (Sail.BitVec.truncate sailval 128) seg_reg addr rex_byte r_m mod_var)
  (write_iptr proc_mode next_rip)

def x86_pop_segment_register (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-POP-SEGMENT-REGISTER"
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let operand_size ← (( do
    (check_range 2 8
      (← (select_operand_size proc_mode false rex_byte false prefixes true true false))) ) : SailM
    Int )
  let rsp_var ← (( do (read_sptr proc_mode) ) : SailM (sbits 64) )
  let check_alignment? ← (( do (alignment_checking_enabled_p ()) ) : SailM Bool )
  let sailval ← (( do
    (rme_size proc_mode operand_size rsp_var 2 ":R" check_alignment? { mem_ptr? := false }) ) :
    SailM (BitVec 256) )
  let selector : (BitVec 16) := (Sail.BitVec.truncate sailval 16)
  let seg_reg ← (( do
    let v_139 := opcode
    if ((eq_bits_nat v_139 31) : Bool)
    then (pure 3)
    else
      (do
        if ((eq_bits_nat v_139 7) : Bool)
        then (pure 0)
        else
          (do
            if ((eq_bits_nat v_139 23) : Bool)
            then (pure 2)
            else
              (do
                if ((eq_bits_nat v_139 161) : Bool)
                then (pure 4)
                else
                  (do
                    if ((eq_bits_nat v_139 169) : Bool)
                    then (pure 5)
                    else
                      (do
                        (assert false "Pattern match failure at ./push_and_pop.sail:237.37-243.1")
                        throw Error.Exit))))) ) : SailM Int )
  let descriptor ← (( do (unimplemented_get_segment_descriptor seg_reg selector) ) : SailM
    (BitVec 64) )
  let new_rsp ← (( do (add_to_sptr proc_mode rsp_var (bits_of_int operand_size 64)) ) : SailM
    (sbits 64) )
  (write_sptr proc_mode new_rsp)
  (unimplemented_load_segment_reg seg_reg selector descriptor)
  (write_iptr proc_mode temp_rip)

def x86_pushf (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-PUSHF"
  let operand_size ← (( do
    (select_operand_size proc_mode false rex_byte false prefixes true true false) ) : SailM Int )
  let rsp_var ← (( do (read_sptr proc_mode) ) : SailM (sbits 64) )
  let new_rsp ← (( do (add_to_sptr proc_mode rsp_var (bits_of_int (Neg.neg operand_size) 64)) ) :
    SailM (sbits 64) )
  let eflags ← (( do readReg rflags ) : SailM rflagsbits )
  let eflags : (BitVec 32) :=
    match operand_size with
    | 2 => (bits_of_int (logand_int 65535 (BitVec.toNatInt eflags)) 32)
    | _ => (bits_of_int (logand_int 3997695 (BitVec.toNatInt eflags)) 32)
  (wme_size proc_mode operand_size (Sail.BitVec.signExtend (Sail.BitVec.truncate new_rsp 48) 64) 2
    (Sail.BitVec.zeroExtend eflags 256) (← (alignment_checking_enabled_p ()))
    { mem_ptr? := false })
  (write_sptr proc_mode new_rsp)
  (write_iptr proc_mode temp_rip)

def x86_popf (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-POPF"
  let operand_size ← (( do
    (select_operand_size proc_mode false rex_byte false prefixes true true false) ) : SailM Int )
  let rsp_var ← (( do (read_sptr proc_mode) ) : SailM (sbits 64) )
  let new_rsp ← (( do (add_to_sptr proc_mode rsp_var (bits_of_int operand_size 64)) ) : SailM
    (sbits 64) )
  let sailval ← (( do
    (rme_size proc_mode operand_size rsp_var 2 ":R" (← (alignment_checking_enabled_p ()))
      { mem_ptr? := false }) ) : SailM (BitVec 256) )
  let sailval : (BitVec 32) :=
    (0x00000002#32 ||| (Sail.BitVec.truncate
        (0x00000000000000000000000000000000000000000000000000000000003F7FD7#256 &&& sailval) 32))
  (write_sptr proc_mode new_rsp)
  match operand_size with
  | 2 => writeReg rflags (Mk_rflagsbits sailval)
  | _ =>
    (do
      let rf ← (( do
        let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
        (pure (_get_rflagsbits_rf rflags_var)) ) : SailM (BitVec 1) )
      let vm ← (( do
        let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
        (pure (_get_rflagsbits_vm rflags_var)) ) : SailM (BitVec 1) )
      writeReg rflags (Mk_rflagsbits sailval)
      let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
      let new_rflags : rflagsbits := (_update_rflagsbits_rf rflags_var rf)
      writeReg rflags new_rflags
      let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
      let new_rflags : rflagsbits := (_update_rflagsbits_vm rflags_var vm)
      writeReg rflags new_rflags
      let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
      let new_rflags : rflagsbits := (_update_rflagsbits_vip rflags_var 0#1)
      writeReg rflags new_rflags
      let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
      let new_rflags : rflagsbits := (_update_rflagsbits_vif rflags_var 0#1)
      writeReg rflags new_rflags)
  (write_iptr proc_mode temp_rip)

def x86_pusha (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-PUSHA"
  let operand_size ← (( do
    (check_range 2 4
      (← (select_operand_size proc_mode false 0x00#8 false prefixes false false false))) ) : SailM
    Int )
  let rsp_var ← (( do (read_sptr proc_mode) ) : SailM (sbits 64) )
  let eax_ax ← (( do (rgfi_size (bits_of_int operand_size 4) 0x0#4 0x00#8) ) : SailM (BitVec 64) )
  let ecx_cx ← (( do (rgfi_size (bits_of_int operand_size 4) 0x1#4 0x00#8) ) : SailM (BitVec 64) )
  let edx_dx ← (( do (rgfi_size (bits_of_int operand_size 4) 0x2#4 0x00#8) ) : SailM (BitVec 64) )
  let ebx_bx ← (( do (rgfi_size (bits_of_int operand_size 4) 0x3#4 0x00#8) ) : SailM (BitVec 64) )
  let esp_sp ← (( do (rgfi_size (bits_of_int operand_size 4) 0x4#4 0x00#8) ) : SailM (BitVec 64) )
  let ebp_bp ← (( do (rgfi_size (bits_of_int operand_size 4) 0x5#4 0x00#8) ) : SailM (BitVec 64) )
  let esi_si ← (( do (rgfi_size (bits_of_int operand_size 4) 0x6#4 0x00#8) ) : SailM (BitVec 64) )
  let edi_di ← (( do (rgfi_size (bits_of_int operand_size 4) 0x7#4 0x00#8) ) : SailM (BitVec 64) )
  let check_alignment? ← (( do (alignment_checking_enabled_p ()) ) : SailM Bool )
  let rsp_var ← (( do (add_to_sptr proc_mode rsp_var (bits_of_int (Neg.neg operand_size) 64)) ) :
    SailM (sbits 64) )
  (wme_size proc_mode operand_size rsp_var 2 (Sail.BitVec.zeroExtend eax_ax 256) check_alignment?
    { mem_ptr? := false })
  let check_alignment? : Bool := false
  let rsp_var ← (( do (add_to_sptr proc_mode rsp_var (bits_of_int (Neg.neg operand_size) 64)) ) :
    SailM (sbits 64) )
  (wme_size proc_mode operand_size rsp_var 2 (Sail.BitVec.zeroExtend ecx_cx 256) check_alignment?
    { mem_ptr? := false })
  let rsp_var ← (( do (add_to_sptr proc_mode rsp_var (bits_of_int (Neg.neg operand_size) 64)) ) :
    SailM (sbits 64) )
  (wme_size proc_mode operand_size rsp_var 2 (Sail.BitVec.zeroExtend edx_dx 256) check_alignment?
    { mem_ptr? := false })
  let rsp_var ← (( do (add_to_sptr proc_mode rsp_var (bits_of_int (Neg.neg operand_size) 64)) ) :
    SailM (sbits 64) )
  (wme_size proc_mode operand_size rsp_var 2 (Sail.BitVec.zeroExtend ebx_bx 256) check_alignment?
    { mem_ptr? := false })
  let rsp_var ← (( do (add_to_sptr proc_mode rsp_var (bits_of_int (Neg.neg operand_size) 64)) ) :
    SailM (sbits 64) )
  (wme_size proc_mode operand_size rsp_var 2 (Sail.BitVec.zeroExtend esp_sp 256) check_alignment?
    { mem_ptr? := false })
  let rsp_var ← (( do (add_to_sptr proc_mode rsp_var (bits_of_int (Neg.neg operand_size) 64)) ) :
    SailM (sbits 64) )
  (wme_size proc_mode operand_size rsp_var 2 (Sail.BitVec.zeroExtend ebp_bp 256) check_alignment?
    { mem_ptr? := false })
  let rsp_var ← (( do (add_to_sptr proc_mode rsp_var (bits_of_int (Neg.neg operand_size) 64)) ) :
    SailM (sbits 64) )
  (wme_size proc_mode operand_size rsp_var 2 (Sail.BitVec.zeroExtend esi_si 256) check_alignment?
    { mem_ptr? := false })
  let rsp_var ← (( do (add_to_sptr proc_mode rsp_var (bits_of_int (Neg.neg operand_size) 64)) ) :
    SailM (sbits 64) )
  (wme_size proc_mode operand_size rsp_var 2 (Sail.BitVec.zeroExtend edi_di 256) check_alignment?
    { mem_ptr? := false })
  (write_sptr proc_mode rsp_var)
  (write_iptr proc_mode temp_rip)

def x86_popa (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-POPA"
  let operand_size ← (( do
    (check_range 2 4
      (← (select_operand_size proc_mode false 0x00#8 false prefixes false false false))) ) : SailM
    Int )
  let rsp_var ← (( do (read_sptr proc_mode) ) : SailM (sbits 64) )
  let check_alignment? ← (( do (alignment_checking_enabled_p ()) ) : SailM Bool )
  let edi_di ← (( do
    (rme_size proc_mode operand_size rsp_var 2 ":R" check_alignment? { mem_ptr? := false }) ) :
    SailM (BitVec 256) )
  let rsp_var ← (( do (add_to_sptr proc_mode rsp_var (bits_of_int operand_size 64)) ) : SailM
    (sbits 64) )
  let check_alignment? : Bool := false
  let esi_si ← (( do
    (rme_size proc_mode operand_size rsp_var 2 ":R" check_alignment? { mem_ptr? := false }) ) :
    SailM (BitVec 256) )
  let rsp_var ← (( do (add_to_sptr proc_mode rsp_var (bits_of_int operand_size 64)) ) : SailM
    (sbits 64) )
  let ebp_bp ← (( do
    (rme_size proc_mode operand_size rsp_var 2 ":R" check_alignment? { mem_ptr? := false }) ) :
    SailM (BitVec 256) )
  let rsp_var ← (( do (add_to_sptr proc_mode rsp_var (bits_of_int operand_size 64)) ) : SailM
    (sbits 64) )
  let rsp_var ← (( do (add_to_sptr proc_mode rsp_var (bits_of_int operand_size 64)) ) : SailM
    (sbits 64) )
  let ebx_bx ← (( do
    (rme_size proc_mode operand_size rsp_var 2 ":R" check_alignment? { mem_ptr? := false }) ) :
    SailM (BitVec 256) )
  let rsp_var ← (( do (add_to_sptr proc_mode rsp_var (bits_of_int operand_size 64)) ) : SailM
    (sbits 64) )
  let edx_dx ← (( do
    (rme_size proc_mode operand_size rsp_var 2 ":R" check_alignment? { mem_ptr? := false }) ) :
    SailM (BitVec 256) )
  let rsp_var ← (( do (add_to_sptr proc_mode rsp_var (bits_of_int operand_size 64)) ) : SailM
    (sbits 64) )
  let ecx_cx ← (( do
    (rme_size proc_mode operand_size rsp_var 2 ":R" check_alignment? { mem_ptr? := false }) ) :
    SailM (BitVec 256) )
  let rsp_var ← (( do (add_to_sptr proc_mode rsp_var (bits_of_int operand_size 64)) ) : SailM
    (sbits 64) )
  let eax_ax ← (( do
    (rme_size proc_mode operand_size rsp_var 2 ":R" check_alignment? { mem_ptr? := false }) ) :
    SailM (BitVec 256) )
  let rsp_var ← (( do (add_to_sptr proc_mode rsp_var (bits_of_int operand_size 64)) ) : SailM
    (sbits 64) )
  (write_rgfi_size (bits_of_int operand_size 4) 0x7#4 (Sail.BitVec.truncate edi_di 64) 0x00#8)
  (write_rgfi_size (bits_of_int operand_size 4) 0x6#4 (Sail.BitVec.truncate esi_si 64) 0x00#8)
  (write_rgfi_size (bits_of_int operand_size 4) 0x5#4 (Sail.BitVec.truncate ebp_bp 64) 0x00#8)
  (write_rgfi_size (bits_of_int operand_size 4) 0x3#4 (Sail.BitVec.truncate ebx_bx 64) 0x00#8)
  (write_rgfi_size (bits_of_int operand_size 4) 0x2#4 (Sail.BitVec.truncate edx_dx 64) 0x00#8)
  (write_rgfi_size (bits_of_int operand_size 4) 0x1#4 (Sail.BitVec.truncate ecx_cx 64) 0x00#8)
  (write_rgfi_size (bits_of_int operand_size 4) 0x0#4 (Sail.BitVec.truncate eax_ax 64) 0x00#8)
  (write_sptr proc_mode rsp_var)
  (write_iptr proc_mode temp_rip)

