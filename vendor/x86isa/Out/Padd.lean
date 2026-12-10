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

/-- Type quantifiers: y : Nat, x : Nat, chunk_size : Nat, total_size : Nat, fuel : Int, 0 ≤
  total_size, 0 ≤ chunk_size, 0 ≤ x, 0 ≤ y -/
def simd_add_spec_fuel (fuel : Int) (total_size : Nat) (chunk_size : Nat) (x : Nat) (y : Nat) : SailM Nat := do
  if ((fuel ≤b 0) : Bool)
  then (x86_model_error "recursion fuel exhausted in simd_add_spec")
  else
    (do
      if ((total_size == 0) : Bool)
      then (pure 0)
      else
        (do
          let x_lo : Int := (loghead_int chunk_size x)
          let y_lo : Int := (loghead_int chunk_size y)
          let result_lo : Int := (loghead_int chunk_size (x_lo +i y_lo))
          let x_hi : Int := (logtail_int chunk_size x)
          let y_hi : Int := (logtail_int chunk_size y)
          let result_hi ← (( do
            (simd_add_spec_fuel (fuel -i 1) (← (nat_of_int (total_size -i chunk_size))) chunk_size
              (← (nat_of_int x_hi)) (← (nat_of_int y_hi))) ) : SailM Nat )
          (nat_of_int (logapp chunk_size result_lo result_hi))))
termination_by (let (fuel, _, _, _, _) := (fuel, total_size, chunk_size, x, y)
fuel).toNat

/-- Type quantifiers: y : Nat, x : Nat, chunk_size : Nat, total_size : Nat, 0 ≤ total_size, 0 ≤
  chunk_size, 0 ≤ x, 0 ≤ y -/
def simd_add_spec (total_size : Nat) (chunk_size : Nat) (x : Nat) (y : Nat) : SailM Nat := do
  (simd_add_spec_fuel 1024 total_size chunk_size x y)

/-- Type quantifiers: y : Nat, x : Nat, chunk_size : Nat, total_size : Nat, fuel : Int, 0 ≤
  total_size, 0 ≤ chunk_size, 0 ≤ x, 0 ≤ y -/
def simd_add_unsigned_sat_spec_fuel (fuel : Int) (total_size : Nat) (chunk_size : Nat) (x : Nat) (y : Nat) : SailM Nat := do
  if ((fuel ≤b 0) : Bool)
  then (x86_model_error "recursion fuel exhausted in simd_add_unsigned_sat_spec")
  else
    (do
      if ((total_size == 0) : Bool)
      then (pure 0)
      else
        (do
          let x_lo : Int := (loghead_int chunk_size x)
          let y_lo : Int := (loghead_int chunk_size y)
          let result_lo : Int := (x_lo +i y_lo)
          let max_chunk_val : Int := ((2 ^i chunk_size) -i 1)
          let result_lo : Int :=
            if ((result_lo <b max_chunk_val) : Bool)
            then result_lo
            else max_chunk_val
          let x_hi : Int := (logtail_int chunk_size x)
          let y_hi : Int := (logtail_int chunk_size y)
          let result_hi ← (( do
            (simd_add_unsigned_sat_spec_fuel (fuel -i 1)
              (← (nat_of_int (total_size -i chunk_size))) chunk_size (← (nat_of_int x_hi))
              (← (nat_of_int y_hi))) ) : SailM Nat )
          (nat_of_int (logapp chunk_size result_lo result_hi))))
termination_by (let (fuel, _, _, _, _) := (fuel, total_size, chunk_size, x, y)
fuel).toNat

/-- Type quantifiers: y : Nat, x : Nat, chunk_size : Nat, total_size : Nat, 0 ≤ total_size, 0 ≤
  chunk_size, 0 ≤ x, 0 ≤ y -/
def simd_add_unsigned_sat_spec (total_size : Nat) (chunk_size : Nat) (x : Nat) (y : Nat) : SailM Nat := do
  (simd_add_unsigned_sat_spec_fuel 1024 total_size chunk_size x y)

/-- Type quantifiers: y : Nat, x : Nat, chunk_size : Nat, total_size : Nat, fuel : Int, 0 ≤
  total_size, 0 ≤ chunk_size, 0 ≤ x, 0 ≤ y -/
def simd_add_signed_sat_spec_fuel (fuel : Int) (total_size : Nat) (chunk_size : Nat) (x : Nat) (y : Nat) : SailM Nat := do
  if ((fuel ≤b 0) : Bool)
  then (x86_model_error "recursion fuel exhausted in simd_add_signed_sat_spec")
  else
    (do
      if ((total_size == 0) : Bool)
      then (pure 0)
      else
        (do
          let x_lo ← (( do (binary_logext chunk_size x) ) : SailM Int )
          let y_lo ← (( do (binary_logext chunk_size y) ) : SailM Int )
          let result_lo : Int := (x_lo +i y_lo)
          let min_chunk_val : Int := (Neg.neg (2 ^i (chunk_size -i 1)))
          let max_chunk_val : Int := ((2 ^i (chunk_size -i 1)) -i 1)
          let result_lo : Int :=
            if ((result_lo <b min_chunk_val) : Bool)
            then min_chunk_val
            else
              (if ((result_lo >b max_chunk_val) : Bool)
              then max_chunk_val
              else result_lo)
          let result_lo : Int := (loghead_int chunk_size result_lo)
          let x_hi : Int := (logtail_int chunk_size x)
          let y_hi : Int := (logtail_int chunk_size y)
          let result_hi ← (( do
            (simd_add_signed_sat_spec_fuel (fuel -i 1) (← (nat_of_int (total_size -i chunk_size)))
              chunk_size (← (nat_of_int x_hi)) (← (nat_of_int y_hi))) ) : SailM Nat )
          (nat_of_int (logapp chunk_size result_lo result_hi))))
termination_by (let (fuel, _, _, _, _) := (fuel, total_size, chunk_size, x, y)
fuel).toNat

/-- Type quantifiers: y : Nat, x : Nat, chunk_size : Nat, total_size : Nat, 0 ≤ total_size, 0 ≤
  chunk_size, 0 ≤ x, 0 ≤ y -/
def simd_add_signed_sat_spec (total_size : Nat) (chunk_size : Nat) (x : Nat) (y : Nat) : SailM Nat := do
  (simd_add_signed_sat_spec_fuel 1024 total_size chunk_size x y)

def x86_paddb_paddw_paddd_paddq_mmx (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-PADDB/PADDW/PADDD/PADDQ-MMX"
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
    let v_103 := opcode
    if ((eq_bits_nat v_103 252) : Bool)
    then
      (simd_add_spec (← (nat_of_int (8 *i operand_size))) 8 (BitVec.toNatInt src1)
        (BitVec.toNatInt src2))
    else
      (do
        if ((eq_bits_nat v_103 253) : Bool)
        then
          (simd_add_spec (← (nat_of_int (8 *i operand_size))) 16 (BitVec.toNatInt src1)
            (BitVec.toNatInt src2))
        else
          (do
            if ((eq_bits_nat v_103 254) : Bool)
            then
              (simd_add_spec (← (nat_of_int (8 *i operand_size))) 32 (BitVec.toNatInt src1)
                (BitVec.toNatInt src2))
            else
              (do
                if ((eq_bits_nat v_103 212) : Bool)
                then
                  (simd_add_spec (← (nat_of_int (8 *i operand_size))) 64 (BitVec.toNatInt src1)
                    (BitVec.toNatInt src2))
                else (pure 0)))) ) : SailM Int )
  (unimplemented_bang_mmx (BitVec.toNatInt src1_dst_index) (bits_of_int result 64))
  (unimplemented_mmx_instruction_updates ())
  (write_iptr proc_mode temp_rip)

def x86_paddusb_paddusw_mmx (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-PADDUSB/PADDUSW-MMX"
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
    let v_107 := opcode
    if ((eq_bits_nat v_107 220) : Bool)
    then
      (simd_add_unsigned_sat_spec (← (nat_of_int (8 *i operand_size))) 8 (BitVec.toNatInt src1)
        (BitVec.toNatInt src2))
    else
      (do
        if ((eq_bits_nat v_107 221) : Bool)
        then
          (simd_add_unsigned_sat_spec (← (nat_of_int (8 *i operand_size))) 16
            (BitVec.toNatInt src1) (BitVec.toNatInt src2))
        else (pure 0)) ) : SailM Int )
  (unimplemented_bang_mmx (BitVec.toNatInt src1_dst_index) (bits_of_int result 64))
  (unimplemented_mmx_instruction_updates ())
  (write_iptr proc_mode temp_rip)

def x86_paddsb_paddsw_mmx (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-PADDSB/PADDSW-MMX"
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
    let v_109 := opcode
    if ((eq_bits_nat v_109 236) : Bool)
    then
      (simd_add_signed_sat_spec (← (nat_of_int (8 *i operand_size))) 8 (BitVec.toNatInt src1)
        (BitVec.toNatInt src2))
    else
      (do
        if ((eq_bits_nat v_109 237) : Bool)
        then
          (simd_add_signed_sat_spec (← (nat_of_int (8 *i operand_size))) 16 (BitVec.toNatInt src1)
            (BitVec.toNatInt src2))
        else (pure 0)) ) : SailM Int )
  (unimplemented_bang_mmx (BitVec.toNatInt src1_dst_index) (bits_of_int result 64))
  (unimplemented_mmx_instruction_updates ())
  (write_iptr proc_mode temp_rip)

def x86_paddb_paddw_paddd_paddq_sse (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-PADDB/PADDW/PADDD/PADDQ-SSE"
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
    let v_111 := opcode
    if ((eq_bits_nat v_111 252) : Bool)
    then
      (simd_add_spec (← (nat_of_int (8 *i operand_size))) 8 (BitVec.toNatInt src1)
        (BitVec.toNatInt src2))
    else
      (do
        if ((eq_bits_nat v_111 253) : Bool)
        then
          (simd_add_spec (← (nat_of_int (8 *i operand_size))) 16 (BitVec.toNatInt src1)
            (BitVec.toNatInt src2))
        else
          (do
            if ((eq_bits_nat v_111 254) : Bool)
            then
              (simd_add_spec (← (nat_of_int (8 *i operand_size))) 32 (BitVec.toNatInt src1)
                (BitVec.toNatInt src2))
            else
              (do
                if ((eq_bits_nat v_111 212) : Bool)
                then
                  (simd_add_spec (← (nat_of_int (8 *i operand_size))) 64 (BitVec.toNatInt src1)
                    (BitVec.toNatInt src2))
                else (pure 0)))) ) : SailM Int )
  (write_xmmi_size (bits_of_int operand_size 5) src1_dst_index (← (nat_of_int result)))
  (write_iptr proc_mode temp_rip)

def x86_vpaddb_vpaddw_vpaddd_vpaddq_vex (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (vex_prefixes : (BitVec 24)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-VPADDB/VPADDW/VPADDD/VPADDQ-VEX"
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
    let v_115 := opcode
    if ((eq_bits_nat v_115 252) : Bool)
    then
      (simd_add_spec (← (nat_of_int (8 *i operand_size))) 8 (BitVec.toNatInt src1)
        (BitVec.toNatInt src2))
    else
      (do
        if ((eq_bits_nat v_115 253) : Bool)
        then
          (simd_add_spec (← (nat_of_int (8 *i operand_size))) 16 (BitVec.toNatInt src1)
            (BitVec.toNatInt src2))
        else
          (do
            if ((eq_bits_nat v_115 254) : Bool)
            then
              (simd_add_spec (← (nat_of_int (8 *i operand_size))) 32 (BitVec.toNatInt src1)
                (BitVec.toNatInt src2))
            else
              (do
                if ((eq_bits_nat v_115 212) : Bool)
                then
                  (simd_add_spec (← (nat_of_int (8 *i operand_size))) 64 (BitVec.toNatInt src1)
                    (BitVec.toNatInt src2))
                else (pure 0)))) ) : SailM Int )
  (write_zmmi_size (bits_of_int operand_size 7) (Sail.BitVec.zeroExtend dst_index 5)
    (← (nat_of_int result))
    { regtype := if ((operand_size == 16) : Bool)
        then 2
        else 3 })
  (write_iptr proc_mode temp_rip)

