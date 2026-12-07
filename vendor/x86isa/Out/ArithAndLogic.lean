import Out.Flow
import Out.Vector
import Out.Option
import Out.Prelude
import Out.Structures
import Out.OpcodeExt
import Out.RegisterReadersAndWriters
import Out.MemoryAccessors
import Out.AddSpec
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

/-- Type quantifiers: operation : Nat, 0 ≤ operation ∧ operation ≤ 38 -/
def x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g (operation : Nat) (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-ADD/XADD/ADC/SUB/SBB/OR/AND/XOR/CMP/TEST-E-G"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let byte_operand? : Bool := (0#1 == (Sail.BitVec.truncate (0x01#8 &&& opcode) 1))
  let operand_size ← (( do
    (select_operand_size proc_mode byte_operand? rex_byte false prefixes false false false) ) :
    SailM Int )
  let g ← (( do (rgfi_size (bits_of_int operand_size 4) (reg_index reg rex_byte 0b10#2) rex_byte)
    ) : SailM (BitVec 64) )
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
  let (e, increment_rip_by, e_addr) ← (( do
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
  let input_rflags ← (( do readReg rflags ) : SailM rflagsbits )
  let (result, output_rflags, undefined_flags) ← (( do
    (gpr_arith_logic_spec operand_size operation (Sail.BitVec.truncate e 64) g input_rflags) ) :
    SailM ((BitVec 64) × rflagsbits × rflagsbits) )
  if ((operation == 38) : Bool)
  then
    (write_rgfi_size (bits_of_int operand_size 4) (reg_index reg rex_byte 0b10#2)
      (Sail.BitVec.truncate e 64) rex_byte)
  else (pure ())
  if (((operation == 8) || (operation == 7)) : Bool)
  then (pure ())
  else
    (x86_operand_to_reg_mem proc_mode operand_size inst_ac? false
      (Sail.BitVec.zeroExtend result 128) seg_reg e_addr rex_byte r_m mod_var)
  (write_user_rflags output_rflags undefined_flags)
  (write_iptr proc_mode temp_rip)

/-- Type quantifiers: k_ex1100441_ : Bool -/
def x86_adcx_adox (adcx : Bool) (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-ADCX/ADOX"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let operand_size : Int :=
    if ((logbitp_bits 3 rex_byte) : Bool)
    then 8
    else 4
  let g ← (( do (rgfi_size (bits_of_int operand_size 4) (reg_index reg rex_byte 0b10#2) rex_byte)
    ) : SailM (BitVec 64) )
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
  let (e, increment_rip_by, e_addr) ← (( do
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
  let input_rflags ← (( do readReg rflags ) : SailM rflagsbits )
  let (result, output_rflags, undefined_flags) ← (( do
    match operand_size with
    | 8 => (gpr_adcx_adox_spec_8 adcx g (Sail.BitVec.truncate e 64) input_rflags)
    | _ =>
      (do
        let (elem0, elem1, elem2) ← (( do
          (gpr_adcx_adox_spec_4 adcx (Sail.BitVec.truncate g 32) (Sail.BitVec.truncate e 32)
            input_rflags) ) : SailM ((BitVec 32) × rflagsbits × rflagsbits) )
        (pure ((Sail.BitVec.zeroExtend elem0 64), elem1, elem2))) ) : SailM
    ((BitVec 64) × rflagsbits × rflagsbits) )
  (write_rgfi_size (bits_of_int operand_size 4) (reg_index reg rex_byte 0b10#2) result rex_byte)
  (write_user_rflags output_rflags undefined_flags)
  (write_iptr proc_mode temp_rip)

/-- Type quantifiers: operation : Nat, 0 ≤ operation ∧ operation ≤ 8 -/
def x86_add_adc_sub_sbb_or_and_xor_cmp_g_e (operation : Nat) (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-ADD/ADC/SUB/SBB/OR/AND/XOR/CMP-G-E"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let byte_operand? : Bool := (0#1 == (Sail.BitVec.truncate (0x01#8 &&& opcode) 1))
  let operand_size ← (( do
    (select_operand_size proc_mode byte_operand? rex_byte false prefixes false false false) ) :
    SailM Int )
  let g ← (( do (rgfi_size (bits_of_int operand_size 4) (reg_index reg rex_byte 0b10#2) rex_byte)
    ) : SailM (BitVec 64) )
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
  let (e, increment_rip_by, e_addr) ← (( do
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
  let input_rflags ← (( do readReg rflags ) : SailM rflagsbits )
  let (result, output_rflags, undefined_flags) ← (( do
    (gpr_arith_logic_spec operand_size operation g (Sail.BitVec.truncate e 64) input_rflags) ) :
    SailM ((BitVec 64) × rflagsbits × rflagsbits) )
  if ((operation == 8) : Bool)
  then (pure ())
  else
    (write_rgfi_size (bits_of_int operand_size 4) (reg_index reg rex_byte 0b10#2) result rex_byte)
  (write_user_rflags output_rflags undefined_flags)
  (write_iptr proc_mode temp_rip)

/-- Type quantifiers: operation : Nat, 0 ≤ operation ∧ operation ≤ 8 -/
def x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i (operation : Nat) (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-ADD/ADC/SUB/SBB/OR/AND/XOR/CMP-TEST-E-I"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let e_byte_operand? : Bool := ((opcode == 0x80#8) || ((opcode == 0x82#8) || (opcode == 0xF6#8)))
  let e_size ← (( do
    (select_operand_size proc_mode e_byte_operand? rex_byte false prefixes false false false) ) :
    SailM Int )
  let imm_byte_operand? : Bool :=
    ((opcode == 0x80#8) || ((opcode == 0x82#8) || ((opcode == 0x83#8) || (opcode == 0xF6#8))))
  let imm_size ← (( do
    (check_range 1 4
      (← (select_operand_size proc_mode imm_byte_operand? rex_byte true prefixes false false false)))
    ) : SailM Int )
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
  let (e, increment_rip_by, e_addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 0 e_size inst_ac? false seg_reg p4? temp_rip
      rex_byte r_m mod_var sib (bits_of_int imm_size 3)) ) : SailM
    ((BitVec 512) × Int × (sbits 64)) )
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int increment_rip_by 48)) ) :
    SailM (sbits 48) )
  let imm ← (( do
    (pure (Sail.BitVec.truncate
        (← (rme_size proc_mode imm_size (Sail.BitVec.signExtend temp_rip 64) 1 ":X" false
            { mem_ptr? := false })) 32)) ) : SailM (BitVec 32) )
  let imm ← (( do
    (pure (loghead_int (ash_left_int e_size 3)
        (← (binary_logext (ash_left_int imm_size 3) (BitVec.toNatInt imm))))) ) : SailM Int )
  let temp_rip ← (( do
    (pure (Sail.BitVec.signExtend (← (add_to_iptr proc_mode temp_rip (bits_of_int imm_size 48)))
        49)) ) : SailM (sbits 49) )
  let badlength? : (Option Int) :=
    (check_instruction_length start_rip (Sail.BitVec.truncate temp_rip 48) 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let input_rflags ← (( do readReg rflags ) : SailM rflagsbits )
  let (result, output_rflags, undefined_flags) ← (( do
    (gpr_arith_logic_spec e_size operation (Sail.BitVec.truncate e 64) (bits_of_int imm 64)
      input_rflags) ) : SailM ((BitVec 64) × rflagsbits × rflagsbits) )
  if (((operation == 8) || (operation == 7)) : Bool)
  then (pure ())
  else
    (x86_operand_to_reg_mem proc_mode e_size inst_ac? false (Sail.BitVec.zeroExtend result 128)
      seg_reg e_addr rex_byte r_m mod_var)
  (write_user_rflags output_rflags undefined_flags)
  (write_iptr proc_mode (Sail.BitVec.truncate temp_rip 48))

/-- Type quantifiers: operation : Nat, 0 ≤ operation ∧ operation ≤ 8 -/
def x86_add_adc_sub_sbb_or_and_xor_cmp_test_rax_i (operation : Nat) (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-ADD/ADC/SUB/SBB/OR/AND/XOR/CMP-TEST-RAX-I"
  let byte_operand? : Bool := (0x00#8 == (0x01#8 &&& opcode))
  let operand_size ← (( do
    (select_operand_size proc_mode byte_operand? rex_byte true prefixes false false false) ) : SailM
    Int )
  let rax_size : Int :=
    if (((! byte_operand?) && (logbitp_bits 3 rex_byte)) : Bool)
    then 8
    else operand_size
  let rax_var ← (( do (rgfi_size (bits_of_int rax_size 4) 0x0#4 rex_byte) ) : SailM (BitVec 64) )
  let imm ← (( do
    (rme_size proc_mode operand_size (Sail.BitVec.signExtend temp_rip 64) 1 ":X" false
      { mem_ptr? := false }) ) : SailM (BitVec 256) )
  let imm : (BitVec 64) :=
    if (((! byte_operand?) && (rax_size == 8)) : Bool)
    then (Sail.BitVec.signExtend (Sail.BitVec.truncate imm 32) 64)
    else (Sail.BitVec.zeroExtend (Sail.BitVec.truncate imm 32) 64)
  let temp_rip ← (( do
    (pure (Sail.BitVec.signExtend
        (← (add_to_iptr proc_mode temp_rip (bits_of_int operand_size 48))) 49)) ) : SailM
    (sbits 49) )
  let badlength? : (Option Int) :=
    (check_instruction_length start_rip (Sail.BitVec.truncate temp_rip 48) 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let input_rflags ← (( do readReg rflags ) : SailM rflagsbits )
  let (result, output_rflags, undefined_flags) ← (( do
    (gpr_arith_logic_spec rax_size operation rax_var imm input_rflags) ) : SailM
    ((BitVec 64) × rflagsbits × rflagsbits) )
  if (((operation == 8) || (operation == 7)) : Bool)
  then (pure ())
  else (write_rgfi_size (bits_of_int rax_size 4) 0x0#4 result rex_byte)
  (write_user_rflags output_rflags undefined_flags)
  (write_iptr proc_mode (Sail.BitVec.truncate temp_rip 48))

def x86_inc_dec_fe_ff (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-INC/DEC-FE-FF"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let select_byte_operand : Bool := (0x00#8 == (0x01#8 &&& opcode))
  let r_mem_size ← (( do
    (select_operand_size proc_mode select_byte_operand rex_byte false prefixes false false false) )
    : SailM Int )
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
  let (r_mem, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 0 r_mem_size inst_ac? false seg_reg p4?
      temp_rip rex_byte r_m mod_var sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let input_rflags ← (( do readReg rflags ) : SailM rflagsbits )
  let old_cf : (BitVec 1) := (_get_rflagsbits_cf input_rflags)
  let (result, output_rflags, undefined_flags) ← (( do
    (gpr_arith_logic_spec r_mem_size
      (if ((reg == 0b000#3) : Bool)
      then 0
      else 4) (Sail.BitVec.truncate r_mem 64) 0x0000000000000001#64 input_rflags) ) : SailM
    ((BitVec 64) × rflagsbits × rflagsbits) )
  let output_rflags : rflagsbits := (_update_rflagsbits_cf output_rflags old_cf)
  (write_user_rflags output_rflags undefined_flags)
  (x86_operand_to_reg_mem proc_mode r_mem_size inst_ac? false (Sail.BitVec.zeroExtend result 128)
    seg_reg addr rex_byte r_m mod_var)
  (write_iptr proc_mode temp_rip)

def x86_inc_dec_4x (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-INC/DEC-4X"
  let operand_size ← (( do
    (check_range 2 4
      (← (select_operand_size proc_mode false 0x00#8 false prefixes false false false))) ) : SailM
    Int )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let reg : (BitVec 3) := (Sail.BitVec.truncate (0x07#8 &&& opcode) 3)
  let operand ← (( do
    (rgfi_size (bits_of_int operand_size 4) (Sail.BitVec.zeroExtend reg 4) 0x00#8) ) : SailM
    (BitVec 64) )
  let input_rflags ← (( do readReg rflags ) : SailM rflagsbits )
  let old_cf : (BitVec 1) := (_get_rflagsbits_cf input_rflags)
  let (result, output_rflags, undefined_flags) ← (( do
    (gpr_arith_logic_spec operand_size
      (if ((logbitp_bits 3 opcode) : Bool)
      then 4
      else 0) operand 0x0000000000000001#64 input_rflags) ) : SailM
    ((BitVec 64) × rflagsbits × rflagsbits) )
  let output_rflags : rflagsbits := (_update_rflagsbits_cf output_rflags old_cf)
  (write_user_rflags output_rflags undefined_flags)
  (write_rgfi_size (bits_of_int operand_size 4) (Sail.BitVec.zeroExtend reg 4) result 0x00#8)
  (write_iptr proc_mode temp_rip)

def x86_not_neg_f6_f7 (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-NOT/NEG-F6-F7"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let select_byte_operand : Bool := (0x00#8 == (0x01#8 &&& opcode))
  let r_mem_size ← (( do
    (select_operand_size proc_mode select_byte_operand rex_byte false prefixes false false false) )
    : SailM Int )
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
  let (r_mem, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 0 r_mem_size inst_ac? false seg_reg p4?
      temp_rip rex_byte r_m mod_var sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let input_rflags ← (( do readReg rflags ) : SailM rflagsbits )
  let (result, output_rflags, undefined_flags) ← (( do
    let v_72 := reg
    if ((eq_bits_nat v_72 3) : Bool)
    then
      (gpr_arith_logic_spec r_mem_size 4 0x0000000000000000#64 (Sail.BitVec.truncate r_mem 64)
        input_rflags)
    else
      (pure ((sail_mask 64 (trunc r_mem_size (Complement.complement r_mem))), (Mk_rflagsbits
          0x00000000#32), (Mk_rflagsbits 0x00000000#32))) ) : SailM
    ((BitVec 64) × rflagsbits × rflagsbits) )
  if ((reg == 0b011#3) : Bool)
  then
    (do
      let cf : (BitVec 1) :=
        if ((0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#512 == r_mem) : Bool)
        then 0#1
        else 1#1
      let output_rflags : rflagsbits := (_update_rflagsbits_cf output_rflags cf)
      (write_user_rflags output_rflags undefined_flags))
  else (pure ())
  (x86_operand_to_reg_mem proc_mode r_mem_size inst_ac? false (Sail.BitVec.zeroExtend result 128)
    seg_reg addr rex_byte r_m mod_var)
  (write_iptr proc_mode temp_rip)

