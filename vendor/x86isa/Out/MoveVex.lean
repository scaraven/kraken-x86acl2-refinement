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

def x86_vmovups_vmovupd_vmovdqu_vex_a (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (vex_prefixes : (BitVec 24)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-VMOVUPS/VMOVUPD/VMOVDQU-VEX-A"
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
  let inst_ac? : Bool := false
  let (reg_mem_value, increment_rip_by, _) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode
      (if ((operand_size == 16) : Bool)
      then 2
      else 3) operand_size inst_ac? false seg_reg p4? temp_rip (bits_of_int rex_byte 8) r_m mod_var
      sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let reg_mem_value : (BitVec 256) := (Sail.BitVec.truncate reg_mem_value 256)
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int increment_rip_by 48)) ) :
    SailM (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  (write_zmmi_size (bits_of_int operand_size 7)
    (Sail.BitVec.zeroExtend (reg_index reg (bits_of_int rex_byte 8) 0b10#2) 5)
    (BitVec.toNatInt reg_mem_value)
    { regtype := if ((operand_size == 16) : Bool)
        then 2
        else 3 })
  (write_iptr proc_mode temp_rip)

def x86_vmovups_vmovupd_vmovdqu_vex_b (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (vex_prefixes : (BitVec 24)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-VMOVUPS/VMOVUPD/VMOVDQU-VEX-B"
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
  let reg_value ← (( do
    (pure (Sail.BitVec.truncate
        (← (zmmi_size (bits_of_int operand_size 7)
            (Sail.BitVec.zeroExtend (reg_index reg (bits_of_int rex_byte 8) 0b10#2) 5))) 256)) ) :
    SailM (BitVec 256) )
  let inst_ac? : Bool := false
  let (_, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode
      (if ((operand_size == 16) : Bool)
      then 2
      else 3) operand_size inst_ac? false seg_reg p4? temp_rip (bits_of_int rex_byte 8) r_m mod_var
      sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int increment_rip_by 48)) ) :
    SailM (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  (x86_operand_to_zmm_mem proc_mode
    (if ((operand_size == 16) : Bool)
    then 2
    else 3) operand_size inst_ac? (BitVec.toNatInt reg_value) seg_reg addr (bits_of_int rex_byte 8)
    r_m mod_var)
  (write_iptr proc_mode temp_rip)

def x86_vmovaps_vmovapd_vmovdqa_vex_a (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (vex_prefixes : (BitVec 24)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-VMOVAPS/VMOVAPD/VMOVDQA-VEX-A"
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
  let inst_ac? : Bool := true
  let (reg_mem_value, increment_rip_by, _) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode
      (if ((operand_size == 16) : Bool)
      then 2
      else 3) operand_size inst_ac? false seg_reg p4? temp_rip (bits_of_int rex_byte 8) r_m mod_var
      sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let reg_mem_value : (BitVec 256) := (Sail.BitVec.truncate reg_mem_value 256)
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int increment_rip_by 48)) ) :
    SailM (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  (write_zmmi_size (bits_of_int operand_size 7)
    (Sail.BitVec.zeroExtend (reg_index reg (bits_of_int rex_byte 8) 0b10#2) 5)
    (BitVec.toNatInt reg_mem_value)
    { regtype := if ((operand_size == 16) : Bool)
        then 2
        else 3 })
  (write_iptr proc_mode temp_rip)

def x86_vmovaps_vmovapd_vmovdqa_vex_b (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (vex_prefixes : (BitVec 24)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-VMOVAPS/VMOVAPD/VMOVDQA-VEX-B"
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
  let reg_value ← (( do
    (pure (Sail.BitVec.truncate
        (← (zmmi_size (bits_of_int operand_size 7)
            (Sail.BitVec.zeroExtend (reg_index reg (bits_of_int rex_byte 8) 0b10#2) 5))) 256)) ) :
    SailM (BitVec 256) )
  let inst_ac? : Bool := true
  let (_, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode
      (if ((operand_size == 16) : Bool)
      then 2
      else 3) operand_size inst_ac? false seg_reg p4? temp_rip (bits_of_int rex_byte 8) r_m mod_var
      sib 0b000#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int increment_rip_by 48)) ) :
    SailM (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  (x86_operand_to_zmm_mem proc_mode
    (if ((operand_size == 16) : Bool)
    then 2
    else 3) operand_size inst_ac? (BitVec.toNatInt reg_value) seg_reg addr (bits_of_int rex_byte 8)
    r_m mod_var)
  (write_iptr proc_mode temp_rip)

def x86_vmovddup_vex (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (vex_prefixes : (BitVec 24)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-VMOVDDUP-VEX"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let rex_byte ← (( do (rex_byte_from_vex_prefixes proc_mode vex_prefixes) ) : SailM Int )
  let xmm_ymm_index : (BitVec 4) := (reg_index reg (bits_of_int rex_byte 8) 0b10#2)
  let operand_size ← (( do
    if (((← (vex_get_l vex_prefixes)) == 1#1) : Bool)
    then (pure 32)
    else (pure 16) ) : SailM Int )
  let inst_ac? : Bool := true
  let (sailval, increment_rip_by, _) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode
      (if ((operand_size == 16) : Bool)
      then 2
      else 3)
      (if ((operand_size == 16) : Bool)
      then 8
      else 32) inst_ac? false seg_reg p4? temp_rip (bits_of_int rex_byte 8) r_m mod_var sib 0b000#3)
    ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let sailval : (BitVec 256) := (Sail.BitVec.truncate sailval 256)
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int increment_rip_by 48)) ) :
    SailM (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let dup_val : Int :=
    if ((operand_size == 16) : Bool)
    then (logior_int (ash_left_int (BitVec.toNatInt sailval) 64) (BitVec.toNatInt sailval))
    else
      (let x0 : (BitVec 64) := (Sail.BitVec.extractLsb sailval 63 0)
      let x2 : (BitVec 64) := (Sail.BitVec.extractLsb sailval 191 128)
      let x0x0 : Int := (logior_int (ash_left_int (BitVec.toNatInt x0) 64) (BitVec.toNatInt x0))
      let x2x2 : Int := (logior_int (ash_left_int (BitVec.toNatInt x2) 64) (BitVec.toNatInt x2))
      (logior_int (ash_left_int x2x2 128) x0x0))
  (write_zmmi_size (bits_of_int operand_size 7) (Sail.BitVec.zeroExtend xmm_ymm_index 5)
    (← (nat_of_int dup_val))
    { regtype := if ((operand_size == 16) : Bool)
        then 2
        else 3 })
  (write_iptr proc_mode temp_rip)

def x86_vmovmskps_vex (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (vex_prefixes : (BitVec 24)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-VMOVMSKPS-VEX"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let rex_byte ← (( do (rex_byte_from_vex_prefixes proc_mode vex_prefixes) ) : SailM Int )
  let xmm_ymm_index : (BitVec 4) := (reg_index r_m (bits_of_int rex_byte 8) 0b00#2)
  let reg_index_var : (BitVec 4) := (reg_index reg (bits_of_int rex_byte 8) 0b10#2)
  let operand_size ← (( do
    if (((← (vex_get_l vex_prefixes)) == 1#1) : Bool)
    then (pure 32)
    else (pure 16) ) : SailM Int )
  let src ← (( do
    (pure (Sail.BitVec.truncate
        (← (zmmi_size (bits_of_int operand_size 7) (Sail.BitVec.zeroExtend xmm_ymm_index 5))) 256))
    ) : SailM (BitVec 256) )
  let dst : (BitVec 8) :=
    if ((operand_size == 16) : Bool)
    then
      (let sign0 : (BitVec 1) := (logbit_bits 31 src)
      let sign1 : (BitVec 1) := (logbit_bits 63 src)
      let sign2 : (BitVec 1) := (logbit_bits 95 src)
      let sign3 : (BitVec 1) := (logbit_bits 127 src)
      (bits_of_int
        (logapp 1 (BitVec.toNatInt sign0)
          (logapp 1 (BitVec.toNatInt sign1)
            (logapp 1 (BitVec.toNatInt sign2) (logapp 1 (BitVec.toNatInt sign3) 0)))) 8))
    else
      (let sign0 : (BitVec 1) := (logbit_bits 31 src)
      let sign1 : (BitVec 1) := (logbit_bits 63 src)
      let sign2 : (BitVec 1) := (logbit_bits 95 src)
      let sign3 : (BitVec 1) := (logbit_bits 127 src)
      let sign4 : (BitVec 1) := (logbit_bits 159 src)
      let sign5 : (BitVec 1) := (logbit_bits 191 src)
      let sign6 : (BitVec 1) := (logbit_bits 223 src)
      let sign7 : (BitVec 1) := (logbit_bits 255 src)
      (bits_of_int
        (logapp 1 (BitVec.toNatInt sign0)
          (logapp 1 (BitVec.toNatInt sign1)
            (logapp 1 (BitVec.toNatInt sign2)
              (logapp 1 (BitVec.toNatInt sign3)
                (logapp 1 (BitVec.toNatInt sign4)
                  (logapp 1 (BitVec.toNatInt sign5)
                    (logapp 1 (BitVec.toNatInt sign6) (logapp 1 (BitVec.toNatInt sign7) 0)))))))) 8))
  (wr64 reg_index_var (Sail.BitVec.zeroExtend dst 64))
  (write_iptr proc_mode temp_rip)

def x86_vmovmskpd_vex (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (vex_prefixes : (BitVec 24)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-VMOVMSKPD-VEX"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let rex_byte ← (( do (rex_byte_from_vex_prefixes proc_mode vex_prefixes) ) : SailM Int )
  let xmm_ymm_index : (BitVec 4) := (reg_index r_m (bits_of_int rex_byte 8) 0b00#2)
  let reg_index_var : (BitVec 4) := (reg_index reg (bits_of_int rex_byte 8) 0b10#2)
  let operand_size ← (( do
    if (((← (vex_get_l vex_prefixes)) == 1#1) : Bool)
    then (pure 32)
    else (pure 16) ) : SailM Int )
  let src ← (( do
    (pure (Sail.BitVec.truncate
        (← (zmmi_size (bits_of_int operand_size 7) (Sail.BitVec.zeroExtend xmm_ymm_index 5))) 256))
    ) : SailM (BitVec 256) )
  let dst : (BitVec 4) :=
    if ((operand_size == 16) : Bool)
    then
      (let sign0 : (BitVec 1) := (logbit_bits 63 src)
      let sign1 : (BitVec 1) := (logbit_bits 127 src)
      (bits_of_int (logapp 1 (BitVec.toNatInt sign0) (logapp 1 (BitVec.toNatInt sign1) 0)) 4))
    else
      (let sign0 : (BitVec 1) := (logbit_bits 63 src)
      let sign1 : (BitVec 1) := (logbit_bits 127 src)
      let sign2 : (BitVec 1) := (logbit_bits 191 src)
      let sign3 : (BitVec 1) := (logbit_bits 255 src)
      (bits_of_int
        (logapp 1 (BitVec.toNatInt sign0)
          (logapp 1 (BitVec.toNatInt sign1)
            (logapp 1 (BitVec.toNatInt sign2) (logapp 1 (BitVec.toNatInt sign3) 0)))) 4))
  (wr64 reg_index_var (Sail.BitVec.zeroExtend dst 64))
  (write_iptr proc_mode temp_rip)

