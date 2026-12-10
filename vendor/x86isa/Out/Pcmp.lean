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

/-- Type quantifiers: b : Nat, a : Nat, el_width : Nat, result_width : Nat, fuel : Int, 0 ≤
  result_width, 0 ≤ el_width, 0 ≤ a, 0 ≤ b -/
def pcmpeq_fuel (fuel : Int) (result_width : Nat) (el_width : Nat) (a : Nat) (b : Nat) : SailM Nat := do
  if ((fuel ≤b 0) : Bool)
  then (x86_model_error "recursion fuel exhausted in pcmpeq")
  else
    (do
      let el_width : Int := (pos_fix el_width)
      if ((result_width == 0) : Bool)
      then (pure 0)
      else
        (do
          let el_equal? : Bool := ((loghead_int el_width a) == (loghead_int el_width b))
          (nat_of_int
            (logapp (← (nat_of_int el_width))
              (if (el_equal? : Bool)
              then (Neg.neg 1)
              else 0)
              (← (pcmpeq_fuel (fuel -i 1) (← (nat_of_int (result_width -i el_width)))
                  (← (nat_of_int el_width)) (← (nat_of_int (logtail_int el_width a)))
                  (← (nat_of_int (logtail_int el_width b)))))))))
termination_by (let (fuel, _, _, _, _) := (fuel, result_width, el_width, a, b)
fuel).toNat

/-- Type quantifiers: b : Nat, a : Nat, el_width : Nat, result_width : Nat, 0 ≤ result_width, 0
  ≤ el_width, 0 ≤ a, 0 ≤ b -/
def pcmpeq (result_width : Nat) (el_width : Nat) (a : Nat) (b : Nat) : SailM Nat := do
  (pcmpeq_fuel 1024 result_width el_width a b)

def x86_pcmpeqb_pcmpeqw_pcmpeqd_mmx (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-PCMPEQB/PCMPEQW/PCMPEQD-MMX"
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
  let result ← (( do
    let v_484 := opcode
    if ((eq_bits_nat v_484 116) : Bool)
    then
      (pcmpeq (← (nat_of_int (8 *i operand_size))) 8 (BitVec.toNatInt src1) (BitVec.toNatInt src2))
    else
      (do
        if ((eq_bits_nat v_484 117) : Bool)
        then
          (pcmpeq (← (nat_of_int (8 *i operand_size))) 16 (BitVec.toNatInt src1)
            (BitVec.toNatInt src2))
        else
          (do
            if ((eq_bits_nat v_484 118) : Bool)
            then
              (pcmpeq (← (nat_of_int (8 *i operand_size))) 32 (BitVec.toNatInt src1)
                (BitVec.toNatInt src2))
            else (pure 0))) ) : SailM Int )
  (unimplemented_bang_mmx (BitVec.toNatInt src1_dst_index) (bits_of_int result 64))
  (unimplemented_mmx_instruction_updates ())
  (write_iptr proc_mode temp_rip)

def x86_pcmpeqb_pcmpeqw_pcmpeqd_sse (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-PCMPEQB/PCMPEQW/PCMPEQD-SSE"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let operand_size : Int := 16
  let src1_dst_index : (BitVec 4) := (reg_index reg rex_byte 0b10#2)
  let src1 ← (( do (xmmi_size (bits_of_int operand_size 5) src1_dst_index) ) : SailM (BitVec 128)
    )
  let inst_ac? : Bool := true
  let (src2, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 1 operand_size inst_ac? false seg_reg p4?
      temp_rip rex_byte r_m mod_var sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let src2 : (BitVec 128) := (Sail.BitVec.truncate src2 128)
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int increment_rip_by 48)) ) :
    SailM (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let result ← (( do
    let v_487 := opcode
    if ((eq_bits_nat v_487 116) : Bool)
    then
      (pcmpeq (← (nat_of_int (8 *i operand_size))) 8 (BitVec.toNatInt src1) (BitVec.toNatInt src2))
    else
      (do
        if ((eq_bits_nat v_487 117) : Bool)
        then
          (pcmpeq (← (nat_of_int (8 *i operand_size))) 16 (BitVec.toNatInt src1)
            (BitVec.toNatInt src2))
        else
          (do
            if ((eq_bits_nat v_487 118) : Bool)
            then
              (pcmpeq (← (nat_of_int (8 *i operand_size))) 32 (BitVec.toNatInt src1)
                (BitVec.toNatInt src2))
            else (pure 0))) ) : SailM Int )
  (write_xmmi_size (bits_of_int operand_size 5) src1_dst_index (← (nat_of_int result)))
  (write_iptr proc_mode temp_rip)

def x86_vpcmpeqb_vpcmpeqw_vpcmpeqd_vpcmpeqq_vex (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (vex_prefixes : (BitVec 24)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-VPCMPEQB/VPCMPEQW/VPCMPEQD/VPCMPEQQ-VEX"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let rex_byte ← (( do (rex_byte_from_vex_prefixes proc_mode vex_prefixes) ) : SailM Int )
  let operand_size ← (( do
    if (((← (vex_get_l vex_prefixes)) == 1#1) : Bool)
    then (pure 32)
    else (pure 16) ) : SailM Int )
  let src1_index ← (( do (pure (vex_vvvv_reg_index proc_mode (← (vex_get_vvvv vex_prefixes)))) )
    : SailM (BitVec 4) )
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
  let result ← (( do
    let v_490 := opcode
    if ((eq_bits_nat v_490 116) : Bool)
    then
      (pcmpeq (← (nat_of_int (8 *i operand_size))) 8 (BitVec.toNatInt src1) (BitVec.toNatInt src2))
    else
      (do
        if ((eq_bits_nat v_490 117) : Bool)
        then
          (pcmpeq (← (nat_of_int (8 *i operand_size))) 16 (BitVec.toNatInt src1)
            (BitVec.toNatInt src2))
        else
          (do
            if ((eq_bits_nat v_490 118) : Bool)
            then
              (pcmpeq (← (nat_of_int (8 *i operand_size))) 32 (BitVec.toNatInt src1)
                (BitVec.toNatInt src2))
            else
              (do
                if ((eq_bits_nat v_490 41) : Bool)
                then
                  (pcmpeq (← (nat_of_int (8 *i operand_size))) 64 (BitVec.toNatInt src1)
                    (BitVec.toNatInt src2))
                else (pure 0)))) ) : SailM Int )
  (write_zmmi_size (bits_of_int operand_size 7) (Sail.BitVec.zeroExtend dst_index 5)
    (← (nat_of_int result))
    { regtype := if ((operand_size == 16) : Bool)
        then 2
        else 3 })
  (write_iptr proc_mode temp_rip)

/-- Type quantifiers: b : Nat, a : Nat, el_width : Nat, result_width : Nat, fuel : Int, 0 ≤
  result_width, 0 ≤ el_width, 0 ≤ a, 0 ≤ b -/
def pcmpgt_fuel (fuel : Int) (result_width : Nat) (el_width : Nat) (a : Nat) (b : Nat) : SailM Nat := do
  if ((fuel ≤b 0) : Bool)
  then (x86_model_error "recursion fuel exhausted in pcmpgt")
  else
    (do
      let el_width : Int := (pos_fix el_width)
      if ((result_width == 0) : Bool)
      then (pure 0)
      else
        (do
          let el_greater? ← (( do
            (pure ((← (binary_logext el_width a)) >b (← (binary_logext el_width b)))) ) : SailM
            Bool )
          (nat_of_int
            (logapp (← (nat_of_int el_width))
              (if (el_greater? : Bool)
              then (Neg.neg 1)
              else 0)
              (← (pcmpgt_fuel (fuel -i 1) (← (nat_of_int (result_width -i el_width)))
                  (← (nat_of_int el_width)) (← (nat_of_int (logtail_int el_width a)))
                  (← (nat_of_int (logtail_int el_width b)))))))))
termination_by (let (fuel, _, _, _, _) := (fuel, result_width, el_width, a, b)
fuel).toNat

/-- Type quantifiers: b : Nat, a : Nat, el_width : Nat, result_width : Nat, 0 ≤ result_width, 0
  ≤ el_width, 0 ≤ a, 0 ≤ b -/
def pcmpgt (result_width : Nat) (el_width : Nat) (a : Nat) (b : Nat) : SailM Nat := do
  (pcmpgt_fuel 1024 result_width el_width a b)

def x86_pcmpgtb_pcmpgtw_pcmpgtd_mmx (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-PCMPGTB/PCMPGTW/PCMPGTD-MMX"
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
  let result ← (( do
    let v_494 := opcode
    if ((eq_bits_nat v_494 100) : Bool)
    then
      (pcmpgt (← (nat_of_int (8 *i operand_size))) 8 (BitVec.toNatInt src1) (BitVec.toNatInt src2))
    else
      (do
        if ((eq_bits_nat v_494 101) : Bool)
        then
          (pcmpgt (← (nat_of_int (8 *i operand_size))) 16 (BitVec.toNatInt src1)
            (BitVec.toNatInt src2))
        else
          (do
            if ((eq_bits_nat v_494 102) : Bool)
            then
              (pcmpgt (← (nat_of_int (8 *i operand_size))) 32 (BitVec.toNatInt src1)
                (BitVec.toNatInt src2))
            else (pure 0))) ) : SailM Int )
  (unimplemented_bang_mmx (BitVec.toNatInt src1_dst_index) (bits_of_int result 64))
  (unimplemented_mmx_instruction_updates ())
  (write_iptr proc_mode temp_rip)

def x86_pcmpgtb_pcmpgtw_pcmpgtd_sse (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-PCMPGTB/PCMPGTW/PCMPGTD-SSE"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let operand_size : Int := 16
  let src1_dst_index : (BitVec 4) := (reg_index reg rex_byte 0b10#2)
  let src1 ← (( do (xmmi_size (bits_of_int operand_size 5) src1_dst_index) ) : SailM (BitVec 128)
    )
  let inst_ac? : Bool := true
  let (src2, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 1 operand_size inst_ac? false seg_reg p4?
      temp_rip rex_byte r_m mod_var sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let src2 : (BitVec 128) := (Sail.BitVec.truncate src2 128)
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int increment_rip_by 48)) ) :
    SailM (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let result ← (( do
    let v_497 := opcode
    if ((eq_bits_nat v_497 100) : Bool)
    then
      (pcmpgt (← (nat_of_int (8 *i operand_size))) 8 (BitVec.toNatInt src1) (BitVec.toNatInt src2))
    else
      (do
        if ((eq_bits_nat v_497 101) : Bool)
        then
          (pcmpgt (← (nat_of_int (8 *i operand_size))) 16 (BitVec.toNatInt src1)
            (BitVec.toNatInt src2))
        else
          (do
            if ((eq_bits_nat v_497 102) : Bool)
            then
              (pcmpgt (← (nat_of_int (8 *i operand_size))) 32 (BitVec.toNatInt src1)
                (BitVec.toNatInt src2))
            else (pure 0))) ) : SailM Int )
  (write_xmmi_size (bits_of_int operand_size 5) src1_dst_index (← (nat_of_int result)))
  (write_iptr proc_mode temp_rip)

def x86_vpcmpgtb_vpcmpgtw_vpcmpgtd_vpcmpgtq_vex (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (vex_prefixes : (BitVec 24)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-VPCMPGTB/VPCMPGTW/VPCMPGTD/VPCMPGTQ-VEX"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let rex_byte ← (( do (rex_byte_from_vex_prefixes proc_mode vex_prefixes) ) : SailM Int )
  let operand_size ← (( do
    if (((← (vex_get_l vex_prefixes)) == 1#1) : Bool)
    then (pure 32)
    else (pure 16) ) : SailM Int )
  let src1_index ← (( do (pure (vex_vvvv_reg_index proc_mode (← (vex_get_vvvv vex_prefixes)))) )
    : SailM (BitVec 4) )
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
  let result ← (( do
    let v_500 := opcode
    if ((eq_bits_nat v_500 100) : Bool)
    then
      (pcmpgt (← (nat_of_int (8 *i operand_size))) 8 (BitVec.toNatInt src1) (BitVec.toNatInt src2))
    else
      (do
        if ((eq_bits_nat v_500 101) : Bool)
        then
          (pcmpgt (← (nat_of_int (8 *i operand_size))) 16 (BitVec.toNatInt src1)
            (BitVec.toNatInt src2))
        else
          (do
            if ((eq_bits_nat v_500 102) : Bool)
            then
              (pcmpgt (← (nat_of_int (8 *i operand_size))) 32 (BitVec.toNatInt src1)
                (BitVec.toNatInt src2))
            else
              (do
                if ((eq_bits_nat v_500 55) : Bool)
                then
                  (pcmpgt (← (nat_of_int (8 *i operand_size))) 64 (BitVec.toNatInt src1)
                    (BitVec.toNatInt src2))
                else (pure 0)))) ) : SailM Int )
  (write_zmmi_size (bits_of_int operand_size 7) (Sail.BitVec.zeroExtend dst_index 5)
    (← (nat_of_int result))
    { regtype := if ((operand_size == 16) : Bool)
        then 2
        else 3 })
  (write_iptr proc_mode temp_rip)

