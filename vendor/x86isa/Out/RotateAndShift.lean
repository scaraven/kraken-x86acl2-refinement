import Out.Flow
import Out.Vector
import Out.Option
import Out.Prelude
import Out.Structures
import Out.OpcodeExt
import Out.RegisterReadersAndWriters
import Out.MemoryAccessors
import Out.TopLevelMemory
import Out.DecodingAndSpecUtils
import Out.ShiftsSpec
import Out.RotatesSpec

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

def x86_sal_sar_shl_shr_rcl_rcr_rol_ror (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-SAL/SAR/SHL/SHR/RCL/RCR/ROL/ROR"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let byte_operand? : Bool := ((opcode == 0xC0#8) || ((opcode == 0xD0#8) || (opcode == 0xD2#8)))
  let reg_mem_size ← (( do
    (select_operand_size proc_mode byte_operand? rex_byte false prefixes false false false) ) :
    SailM Int )
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
  let (reg_mem, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 0 reg_mem_size inst_ac? false seg_reg p4?
      temp_rip rex_byte r_m mod_var sib
      (if (((opcode == 0xC0#8) || (opcode == 0xC1#8)) : Bool)
      then 0b001#3
      else 0b000#3)) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let shift_rotate_by ← (( do
    let v_212 := opcode
    if ((eq_bits_nat v_212 208) : Bool)
    then (pure 0x0000000000000000000000000000000000000000000000000000000000000001#256)
    else
      (do
        if ((eq_bits_nat v_212 209) : Bool)
        then (pure 0x0000000000000000000000000000000000000000000000000000000000000001#256)
        else
          (do
            if ((eq_bits_nat v_212 210) : Bool)
            then (pure (Sail.BitVec.zeroExtend (← (rr08 0x1#4 rex_byte)) 256))
            else
              (do
                if ((eq_bits_nat v_212 211) : Bool)
                then (pure (Sail.BitVec.zeroExtend (← (rr08 0x1#4 rex_byte)) 256))
                else
                  (do
                    if ((eq_bits_nat v_212 192) : Bool)
                    then
                      (rme_size proc_mode 1 (Sail.BitVec.signExtend temp_rip 64) 1 ":X" false
                        { mem_ptr? := false })
                    else
                      (do
                        if ((eq_bits_nat v_212 193) : Bool)
                        then
                          (rme_size proc_mode 1 (Sail.BitVec.signExtend temp_rip 64) 1 ":X" false
                            { mem_ptr? := false })
                        else
                          (pure 0x0000000000000000000000000000000000000000000000000000000000000000#256))))))
    ) : SailM (BitVec 256) )
  let countmask : Int :=
    if (((! byte_operand?) && (logbitp_bits 3 rex_byte)) : Bool)
    then 63
    else 31
  let shift_rotate_by : (BitVec 256) := ((bits_of_int countmask 256) &&& shift_rotate_by)
  let temp_rip ← (( do
    if (((opcode == 0xC0#8) || (opcode == 0xC1#8)) : Bool)
    then (pure (Sail.BitVec.signExtend (← (add_to_iptr proc_mode temp_rip 0x000000000001#48)) 49))
    else (pure (Sail.BitVec.signExtend temp_rip 49)) ) : SailM (sbits 49) )
  let badlength? : (Option Int) :=
    (check_instruction_length start_rip (Sail.BitVec.truncate temp_rip 48) 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let input_rflags ← (( do readReg rflags ) : SailM rflagsbits )
  let (result, output_rflags, undefined_flags) ← (( do
    let v_218 := reg
    if ((eq_bits_nat v_218 0) : Bool)
    then
      (rol_spec reg_mem_size (Sail.BitVec.truncate reg_mem 64)
        (Sail.BitVec.truncate shift_rotate_by 6) input_rflags)
    else
      (do
        if ((eq_bits_nat v_218 1) : Bool)
        then
          (ror_spec reg_mem_size (Sail.BitVec.truncate reg_mem 64)
            (Sail.BitVec.truncate shift_rotate_by 6) input_rflags)
        else
          (do
            if ((eq_bits_nat v_218 2) : Bool)
            then
              (rcl_spec reg_mem_size (Sail.BitVec.truncate reg_mem 64)
                (Sail.BitVec.truncate shift_rotate_by 6) input_rflags)
            else
              (do
                if ((eq_bits_nat v_218 3) : Bool)
                then
                  (rcr_spec reg_mem_size (Sail.BitVec.truncate reg_mem 64)
                    (Sail.BitVec.truncate shift_rotate_by 6) input_rflags)
                else
                  (do
                    if ((eq_bits_nat v_218 4) : Bool)
                    then
                      (sal_shl_spec reg_mem_size (Sail.BitVec.truncate reg_mem 64)
                        (Sail.BitVec.truncate shift_rotate_by 6) input_rflags)
                    else
                      (do
                        if ((eq_bits_nat v_218 5) : Bool)
                        then
                          (shr_spec reg_mem_size (Sail.BitVec.truncate reg_mem 64)
                            (Sail.BitVec.truncate shift_rotate_by 6) input_rflags)
                        else
                          (do
                            if ((eq_bits_nat v_218 7) : Bool)
                            then
                              (sar_spec reg_mem_size (Sail.BitVec.truncate reg_mem 64)
                                (Sail.BitVec.truncate shift_rotate_by 6) input_rflags)
                            else
                              (pure (0x0000000000000000#64, (Mk_rflagsbits 0x00000000#32), (Mk_rflagsbits
                                  0x00000000#32))))))))) ) : SailM
    ((BitVec 64) × rflagsbits × rflagsbits) )
  (write_user_rflags output_rflags undefined_flags)
  (x86_operand_to_reg_mem proc_mode reg_mem_size inst_ac? false
    (Sail.BitVec.zeroExtend (sail_mask 64 (trunc reg_mem_size result)) 128) seg_reg addr rex_byte
    r_m mod_var)
  (write_iptr proc_mode (Sail.BitVec.truncate temp_rip 48))

def x86_shld_shrd (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-SHLD/SHRD"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let operand_size ← (( do
    (check_range 2 8
      (← (select_operand_size proc_mode false rex_byte false prefixes false false false))) ) :
    SailM Int )
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
  let num_imm_bytes : Int :=
    if (((opcode == 0xA4#8) || (opcode == 0xAC#8)) : Bool)
    then 1
    else 0
  let (dst_value, increment_rip_by, dst_addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 0 operand_size inst_ac? false seg_reg p4?
      temp_rip rex_byte r_m mod_var sib (bits_of_int num_imm_bytes 3)) ) : SailM
    ((BitVec 512) × Int × (sbits 64)) )
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int increment_rip_by 48)) ) :
    SailM (sbits 48) )
  let src_value ← (( do
    (rgfi_size (bits_of_int operand_size 4) (reg_index reg rex_byte 0b10#2) rex_byte) ) : SailM
    (BitVec 64) )
  let count ← (( do
    let v_225 := opcode
    if ((eq_bits_nat v_225 164) : Bool)
    then
      (rme_size proc_mode 1 (Sail.BitVec.signExtend temp_rip 64) 1 ":X" false { mem_ptr? := false })
    else
      (do
        if ((eq_bits_nat v_225 172) : Bool)
        then
          (rme_size proc_mode 1 (Sail.BitVec.signExtend temp_rip 64) 1 ":X" false
            { mem_ptr? := false })
        else
          (do
            if ((eq_bits_nat v_225 165) : Bool)
            then (pure (Sail.BitVec.zeroExtend (← (rr08 0x1#4 rex_byte)) 256))
            else
              (do
                if ((eq_bits_nat v_225 173) : Bool)
                then (pure (Sail.BitVec.zeroExtend (← (rr08 0x1#4 rex_byte)) 256))
                else (pure 0x0000000000000000000000000000000000000000000000000000000000000000#256))))
    ) : SailM (BitVec 256) )
  let temp_rip ← (( do
    let v_229 := opcode
    if ((eq_bits_nat v_229 164) : Bool)
    then (add_to_iptr proc_mode temp_rip 0x000000000001#48)
    else
      (do
        if ((eq_bits_nat v_229 172) : Bool)
        then (add_to_iptr proc_mode temp_rip 0x000000000001#48)
        else
          (if ((eq_bits_nat v_229 165) : Bool)
          then (pure temp_rip)
          else
            (if ((eq_bits_nat v_229 173) : Bool)
            then (pure temp_rip)
            else (pure 0x000000000000#48)))) ) : SailM (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let count_mask : Int :=
    if ((logbitp_bits 3 rex_byte) : Bool)
    then 63
    else 31
  let count : (BitVec 256) := ((bits_of_int count_mask 256) &&& count)
  let input_rflags ← (( do readReg rflags ) : SailM rflagsbits )
  let (result, result_undefined?, output_rflags, undefined_flags) ← (( do
    let v_233 := opcode
    if ((eq_bits_nat v_233 164) : Bool)
    then
      (shld_spec operand_size (Sail.BitVec.truncate dst_value 64) src_value
        (Sail.BitVec.truncate count 6) input_rflags)
    else
      (do
        if ((eq_bits_nat v_233 165) : Bool)
        then
          (shld_spec operand_size (Sail.BitVec.truncate dst_value 64) src_value
            (Sail.BitVec.truncate count 6) input_rflags)
        else
          (do
            if ((eq_bits_nat v_233 172) : Bool)
            then
              (shrd_spec operand_size (Sail.BitVec.truncate dst_value 64) src_value
                (Sail.BitVec.truncate count 6) input_rflags)
            else
              (do
                if ((eq_bits_nat v_233 173) : Bool)
                then
                  (shrd_spec operand_size (Sail.BitVec.truncate dst_value 64) src_value
                    (Sail.BitVec.truncate count 6) input_rflags)
                else
                  (pure (0x0000000000000000#64, false, (Mk_rflagsbits 0x00000000#32), (Mk_rflagsbits
                      0x00000000#32)))))) ) : SailM
    ((BitVec 64) × Bool × rflagsbits × rflagsbits) )
  let result ← (( do
    if (result_undefined? : Bool)
    then (undef_read ())
    else (pure (BitVec.toNatInt result)) ) : SailM Int )
  (write_user_rflags output_rflags undefined_flags)
  (x86_operand_to_reg_mem proc_mode operand_size inst_ac? false
    (Sail.BitVec.zeroExtend (sail_mask 64 (trunc operand_size (bits_of_int result 64))) 128) seg_reg
    dst_addr rex_byte r_m mod_var)
  (write_iptr proc_mode temp_rip)

def x86_sarx_shlx_shrx (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (vex_prefixes : (BitVec 24)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-SARX/SHLX/SHRX"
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
  let inst_ac? : Bool := true
  let (val_to_shift, increment_rip_by, _) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 0 operand_size inst_ac? false seg_reg p4?
      temp_rip (bits_of_int rex_byte 8) r_m mod_var sib 0b000#3) ) : SailM
    ((BitVec 512) × Int × (sbits 64)) )
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int increment_rip_by 48)) ) :
    SailM (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let cnt_reg ← (( do (pure (vex_vvvv_reg_index (← (vex_get_vvvv vex_prefixes)))) ) : SailM
    (BitVec 4) )
  let cnt_reg : (BitVec 4) :=
    if (n64_bit_mode? : Bool)
    then cnt_reg
    else (Sail.BitVec.zeroExtend (loghead_bits 3 cnt_reg) 4)
  let cnt_to_shift ← (( do
    (rgfi_size (bits_of_int operand_size 4) cnt_reg (bits_of_int rex_byte 8)) ) : SailM (BitVec 64)
    )
  let cnt_mask : Int :=
    if ((operand_size == 4) : Bool)
    then 31
    else 63
  let cnt_to_shift : (BitVec 64) := (cnt_to_shift &&& (bits_of_int cnt_mask 64))
  let result ← (( do
    let v_237 ← do (vex_get_pp vex_prefixes)
    if ((eq_bits_nat v_237 1) : Bool)
    then
      (pure (shlx_spec operand_size (Sail.BitVec.truncate val_to_shift 64)
          (Sail.BitVec.truncate cnt_to_shift 6)))
    else
      (do
        if ((eq_bits_nat v_237 2) : Bool)
        then
          (sarx_spec operand_size (Sail.BitVec.truncate val_to_shift 64)
            (Sail.BitVec.truncate cnt_to_shift 6))
        else
          (if ((eq_bits_nat v_237 3) : Bool)
          then
            (pure (shrx_spec operand_size (Sail.BitVec.truncate val_to_shift 64)
                (Sail.BitVec.truncate cnt_to_shift 6)))
          else (pure 0x0000000000000000#64))) ) : SailM (BitVec 64) )
  (write_rgfi_size (bits_of_int operand_size 4) (reg_index reg (bits_of_int rex_byte 8) 0b10#2)
    result (bits_of_int rex_byte 8))
  (write_iptr proc_mode temp_rip)

def x86_rorx (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (vex_prefixes : (BitVec 24)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-RORX"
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
  let (src, increment_rip_by, _) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 0 operand_size true false seg_reg p4? temp_rip
      (bits_of_int rex_byte 8) r_m mod_var sib 0b001#3) ) : SailM
    ((BitVec 512) × Int × (sbits 64)) )
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int increment_rip_by 48)) ) :
    SailM (sbits 48) )
  let cnt ← (( do (rme08 proc_mode (Sail.BitVec.signExtend temp_rip 64) 1 ":X") ) : SailM
    (BitVec 8) )
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip 0x000000000001#48) ) : SailM (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let result : (BitVec 64) := (rorx_spec operand_size (Sail.BitVec.truncate src 64) cnt)
  (write_rgfi_size (bits_of_int operand_size 4) (reg_index reg (bits_of_int rex_byte 8) 0b10#2)
    result (bits_of_int rex_byte 8))
  (write_iptr proc_mode temp_rip)

