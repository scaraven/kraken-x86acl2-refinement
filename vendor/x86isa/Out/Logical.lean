import Out.Flow
import Out.Option
import Out.Prelude
import Out.Structures
import Out.OpcodeExt
import Out.RegisterReadersAndWriters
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

def x86_andn (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (vex_prefixes : (BitVec 24)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-ANDN"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let n64_bit_mode? : Bool := (in_64bit_mode proc_mode)
  let operand_size : Int :=
    if ((n64_bit_mode? && ((vex_get_w vex_prefixes) == 1#1)) : Bool)
    then 8
    else 4
  let rex_byte ← (( do
    if (n64_bit_mode? : Bool)
    then (rex_byte_from_vex_prefixes vex_prefixes)
    else (pure 0) ) : SailM Int )
  let src1_index ← (( do (pure (vex_vvvv_reg_index (← (vex_get_vvvv vex_prefixes)))) ) : SailM
    (BitVec 4) )
  let src1_index : (BitVec 4) :=
    if (n64_bit_mode? : Bool)
    then src1_index
    else (Sail.BitVec.zeroExtend (loghead_bits 3 src1_index) 4)
  let src1 ← (( do (rgfi_size (bits_of_int operand_size 4) src1_index (bits_of_int rex_byte 8)) )
    : SailM (BitVec 64) )
  let (src2, increment_rip_by, _) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 0 operand_size true false seg_reg p4? temp_rip
      (bits_of_int rex_byte 8) r_m mod_var sib 0b000#3) ) : SailM
    ((BitVec 512) × Int × (sbits 64)) )
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int increment_rip_by 48)) ) :
    SailM (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let result : (BitVec 512) := ((Sail.BitVec.zeroExtend (Complement.complement src1) 512) &&& src2)
  let result : (BitVec 64) :=
    if ((operand_size == 8) : Bool)
    then (Sail.BitVec.truncate result 64)
    else (Sail.BitVec.zeroExtend (Sail.BitVec.truncate result 32) 64)
  let input_rflags ← (( do readReg rflags ) : SailM rflagsbits )
  let sf : (BitVec 1) := (logbit_bits ((8 *i operand_size) -i 1) result)
  let zf : (BitVec 1) := (bool_to_bits (result == 0x0000000000000000#64))
  let output_rflags : rflagsbits :=
    (_update_rflagsbits_zf
      (_update_rflagsbits_sf (_update_rflagsbits_of (_update_rflagsbits_cf input_rflags 0#1) 0#1) sf)
      zf)
  let undefined_flags : rflagsbits :=
    (_update_rflagsbits_pf (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1) 1#1)
  (write_rgfi_size (bits_of_int operand_size 4) (reg_index reg (bits_of_int rex_byte 8) 0b10#2)
    result (bits_of_int rex_byte 8))
  (write_user_rflags output_rflags undefined_flags)
  (write_iptr proc_mode temp_rip)

def x86_pand_pandn_por_pxor_mmx (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-PAND/PANDN/POR/PXOR-MMX"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let operand_size : Int := 8
  let src1_dst_index : (BitVec 4) := (Sail.BitVec.zeroExtend reg 4)
  let src1 ← (( do (unimplemented_mmx (BitVec.toNatInt src1_dst_index)) ) : SailM (BitVec 64) )
  let inst_ac? : Bool := true
  let (src2, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 5 operand_size inst_ac? false seg_reg p4?
      temp_rip rex_byte r_m mod_var sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let src2 : (BitVec 64) := (Sail.BitVec.truncate src2 64)
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int increment_rip_by 48)) ) :
    SailM (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let result : (BitVec 64) :=
    let v_99 := opcode
    if ((eq_bits_nat v_99 219) : Bool)
    then (src1 &&& src2)
    else
      (if ((eq_bits_nat v_99 223) : Bool)
      then ((Complement.complement src1) &&& src2)
      else
        (if ((eq_bits_nat v_99 235) : Bool)
        then (src1 ||| src2)
        else
          (if ((eq_bits_nat v_99 239) : Bool)
          then (logxor src1 src2)
          else 0x0000000000000000#64)))
  (unimplemented_bang_mmx (BitVec.toNatInt src1_dst_index) result)
  (unimplemented_mmx_instruction_updates ())
  (write_iptr proc_mode temp_rip)

/-- Type quantifiers: operation : Nat, 0 ≤ operation ∧ operation ≤ 38 -/
def x86_andp?_andnp?_orp?_xorp?_pand_pandn_por_pxor_op_en_rm (operation : Nat) (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-ANDP?/ANDNP?/ORP?/XORP?/PAND/PANDN/POR/PXOR-OP/EN-RM"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let xmm_index : (BitVec 4) := (reg_index reg rex_byte 0b10#2)
  let xmm ← (( do (xmmi_size 0b10000#5 xmm_index) ) : SailM (BitVec 128) )
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := false
  let (xmm_mem, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 1 16 inst_ac? false seg_reg p4? temp_rip
      rex_byte r_m mod_var sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let xmm_mem : (BitVec 128) := (Sail.BitVec.truncate xmm_mem 128)
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int increment_rip_by 48)) ) :
    SailM (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  if ((! ((mod (BitVec.toInt addr) 16) == 0)) : Bool)
  then (x86_model_error ":MEMORY-ADDRESS-IS-NOT-16-BYTE-ALIGNED")
  else (pure ())
  let result : (BitVec 128) :=
    match operation with
    | 3 => (xmm &&& xmm_mem)
    | 13 => ((Complement.complement xmm) &&& xmm_mem)
    | 1 => (xmm ||| xmm_mem)
    | 5 => (logxor xmm xmm_mem)
    | _ => 0x00000000000000000000000000000000#128
  (write_xmmi_size 0b10000#5 xmm_index (BitVec.toNatInt result))
  (write_iptr proc_mode temp_rip)

/-- Type quantifiers: operation : Nat, 0 ≤ operation ∧ operation ≤ 38 -/
def x86_vandp?_vandnp?_vorp?_vxorp?_vpand_vpandn_vpor_vpxor_vex (operation : Nat) (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (vex_prefixes : (BitVec 24)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-VANDP?/VANDNP?/VORP?/VXORP?/VPAND/VPANDN/VPOR/VPXOR-VEX"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let rex_byte ← (( do (rex_byte_from_vex_prefixes vex_prefixes) ) : SailM Int )
  let operand_size ← (( do
    if (((← (vex_get_l vex_prefixes)) == 1#1) : Bool)
    then (pure 32)
    else (pure 16) ) : SailM Int )
  let src1_index ← (( do (pure (vex_vvvv_reg_index (← (vex_get_vvvv vex_prefixes)))) ) : SailM
    (BitVec 4) )
  let src1 ← (( do
    (pure (Sail.BitVec.truncate
        (← (zmmi_size (bits_of_int operand_size 7) (Sail.BitVec.zeroExtend src1_index 5))) 256)) )
    : SailM (BitVec 256) )
  let inst_ac? : Bool := false
  let (src2, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode
      (if ((operand_size == 16) : Bool)
      then 2
      else 3) operand_size inst_ac? false seg_reg p4? temp_rip (bits_of_int rex_byte 8) r_m mod_var
      sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let dst_index : (BitVec 4) := (reg_index reg (bits_of_int rex_byte 8) 0b10#2)
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int increment_rip_by 48)) ) :
    SailM (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let result : (BitVec 512) :=
    match operation with
    | 3 => ((Sail.BitVec.zeroExtend src1 512) &&& src2)
    | 13 => ((Sail.BitVec.zeroExtend (Complement.complement src1) 512) &&& src2)
    | 1 => ((Sail.BitVec.zeroExtend src1 512) ||| src2)
    | 5 => (logxor (Sail.BitVec.zeroExtend src1 512) src2)
    | _ =>
      0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#512
  let result : (BitVec 256) :=
    if ((operand_size == 16) : Bool)
    then (Sail.BitVec.zeroExtend (Sail.BitVec.truncate result 128) 256)
    else (Sail.BitVec.truncate result 256)
  (write_zmmi_size (bits_of_int operand_size 7) (Sail.BitVec.zeroExtend dst_index 5)
    (BitVec.toNatInt result)
    { regtype := if ((operand_size == 16) : Bool)
        then 2
        else 3 })
  (write_iptr proc_mode temp_rip)

