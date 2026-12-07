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

def extract_32_bits (x : (BitVec 128)) (n : (BitVec 2)) : (BitVec 32) :=
  (let v_240 := n
  if ((eq_bits_nat v_240 0) : Bool)
  then (Sail.BitVec.extractLsb x 31 0)
  else
    (if ((eq_bits_nat v_240 1) : Bool)
    then (Sail.BitVec.extractLsb x 63 32)
    else
      (if ((eq_bits_nat v_240 2) : Bool)
      then (Sail.BitVec.extractLsb x 95 64)
      else (Sail.BitVec.extractLsb x 127 96))) : (BitVec 32))

/-- Type quantifiers: n : Nat, 0 ≤ n ∧ n ≤ 1 -/
def extract_64_bits (x : (BitVec 128)) (n : Nat) : (BitVec 64) :=
  (match n with
  | 0 => (Sail.BitVec.extractLsb x 63 0)
  | _ => (Sail.BitVec.extractLsb x 127 64) : (BitVec 64))

def x86_shufps_op_en_rmi (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-SHUFPS-OP/EN-RMI"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let xmm_index : (BitVec 4) := (reg_index reg rex_byte 0b10#2)
  let xmm ← (( do (xmmi_size 0b10000#5 xmm_index) ) : SailM (BitVec 128) )
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
  let (xmm_mem, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 1 16 inst_ac? false seg_reg p4? temp_rip
      rex_byte r_m mod_var sib 0b001#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let xmm_mem : (BitVec 128) := (Sail.BitVec.truncate xmm_mem 128)
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int increment_rip_by 48)) ) :
    SailM (sbits 48) )
  let imm ← (( do
    (pure (Sail.BitVec.truncate
        (← (rme_size proc_mode 1 (Sail.BitVec.signExtend temp_rip 64) 1 ":X" false
            { mem_ptr? := false })) 8)) ) : SailM (BitVec 8) )
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip 0x000000000001#48) ) : SailM (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let imm0 : (BitVec 2) := (Sail.BitVec.extractLsb imm 1 0)
  let imm1 : (BitVec 2) := (Sail.BitVec.extractLsb imm 3 2)
  let imm2 : (BitVec 2) := (Sail.BitVec.extractLsb imm 5 4)
  let imm3 : (BitVec 2) := (Sail.BitVec.extractLsb imm 7 6)
  let dword0 : (BitVec 32) := (extract_32_bits xmm imm0)
  let dword1 : (BitVec 32) := (extract_32_bits xmm imm1)
  let dword2 : (BitVec 32) := (extract_32_bits xmm_mem imm2)
  let dword3 : (BitVec 32) := (extract_32_bits xmm_mem imm3)
  let result : (BitVec 128) := (dword3 +++ (dword2 +++ (dword1 +++ dword0)))
  (write_xmmi_size 0b10000#5 xmm_index (BitVec.toNatInt result))
  (write_iptr proc_mode temp_rip)

def x86_shufpd_op_en_rmi (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-SHUFPD-OP/EN-RMI"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let xmm_index : (BitVec 4) := (reg_index reg rex_byte 0b10#2)
  let xmm ← (( do (xmmi_size 0b10000#5 xmm_index) ) : SailM (BitVec 128) )
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
  let (xmm_mem, increment_rip_by, addr) ← (( do
    (x86_operand_from_modr_m_and_sib_bytes proc_mode 1 16 inst_ac? false seg_reg p4? temp_rip
      rex_byte r_m mod_var sib 0b001#3) ) : SailM ((BitVec 512) × Int × (sbits 64)) )
  let xmm_mem : (BitVec 128) := (Sail.BitVec.truncate xmm_mem 128)
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int increment_rip_by 48)) ) :
    SailM (sbits 48) )
  let imm ← (( do
    (pure (Sail.BitVec.truncate
        (← (rme_size proc_mode 1 (Sail.BitVec.signExtend temp_rip 64) 1 ":X" false
            { mem_ptr? := false })) 8)) ) : SailM (BitVec 8) )
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip 0x000000000001#48) ) : SailM (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let imm0 : (BitVec 1) := (logbit_bits 0 imm)
  let imm1 : (BitVec 1) := (logbit_bits 1 imm)
  let qword0 : (BitVec 64) := (extract_64_bits xmm (BitVec.toNatInt imm0))
  let qword1 : (BitVec 64) := (extract_64_bits xmm_mem (BitVec.toNatInt imm1))
  let result : (BitVec 128) := (qword1 +++ qword0)
  (write_xmmi_size 0b10000#5 xmm_index (BitVec.toNatInt result))
  (write_iptr proc_mode temp_rip)

/-- Type quantifiers: high_low : Nat, 0 ≤ high_low ∧ high_low ≤ 1 -/
def x86_unpck?ps_op_en_rm (high_low : Nat) (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-UNPCK?PS-OP/EN-RM"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let xmm_index : (BitVec 4) := (reg_index reg rex_byte 0b10#2)
  let xmm ← (( do (xmmi_size 0b10000#5 xmm_index) ) : SailM (BitVec 128) )
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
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
  let dword0 : (BitVec 32) :=
    if ((high_low == 1) : Bool)
    then (Sail.BitVec.extractLsb xmm 95 64)
    else (Sail.BitVec.extractLsb xmm 31 0)
  let dword1 : (BitVec 32) :=
    if ((high_low == 1) : Bool)
    then (Sail.BitVec.extractLsb xmm_mem 95 64)
    else (Sail.BitVec.extractLsb xmm_mem 31 0)
  let dword2 : (BitVec 32) :=
    if ((high_low == 1) : Bool)
    then (Sail.BitVec.extractLsb xmm 127 96)
    else (Sail.BitVec.extractLsb xmm 63 32)
  let dword3 : (BitVec 32) :=
    if ((high_low == 1) : Bool)
    then (Sail.BitVec.extractLsb xmm_mem 127 96)
    else (Sail.BitVec.extractLsb xmm_mem 63 32)
  let result : (BitVec 128) := (dword3 +++ (dword2 +++ (dword1 +++ dword0)))
  (write_xmmi_size 0b10000#5 xmm_index (BitVec.toNatInt result))
  (write_iptr proc_mode temp_rip)

/-- Type quantifiers: high_low : Nat, 0 ≤ high_low ∧ high_low ≤ 1 -/
def x86_unpck?pd_op_en_rm (high_low : Nat) (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-UNPCK?PD-OP/EN-RM"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let xmm_index : (BitVec 4) := (reg_index reg rex_byte 0b10#2)
  let xmm ← (( do (xmmi_size 0b10000#5 xmm_index) ) : SailM (BitVec 128) )
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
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
  let qword0 : (BitVec 64) :=
    if ((high_low == 1) : Bool)
    then (Sail.BitVec.extractLsb xmm 127 64)
    else (Sail.BitVec.extractLsb xmm 63 0)
  let qword1 : (BitVec 64) :=
    if ((high_low == 1) : Bool)
    then (Sail.BitVec.extractLsb xmm_mem 127 64)
    else (Sail.BitVec.extractLsb xmm_mem 63 0)
  let result : (BitVec 128) := (qword1 +++ qword0)
  (write_xmmi_size 0b10000#5 xmm_index (BitVec.toNatInt result))
  (write_iptr proc_mode temp_rip)

