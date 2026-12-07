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

def jcc_cmovcc_setcc_spec (opcode : (BitVec 8)) : SailM Bool := do
  let low_nibble : (BitVec 4) := (Sail.BitVec.truncate (opcode &&& 0x0F#8) 4)
  let v_79 := low_nibble
  if ((eq_bits_nat v_79 0) : Bool)
  then
    (pure (1#1 == (← do
          let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
          (pure (_get_rflagsbits_of rflags_var)))))
  else
    (do
      if ((eq_bits_nat v_79 1) : Bool)
      then
        (pure (0#1 == (← do
              let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
              (pure (_get_rflagsbits_of rflags_var)))))
      else
        (do
          if ((eq_bits_nat v_79 2) : Bool)
          then
            (pure (1#1 == (← do
                  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
                  (pure (_get_rflagsbits_cf rflags_var)))))
          else
            (do
              if ((eq_bits_nat v_79 3) : Bool)
              then
                (pure (0#1 == (← do
                      let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
                      (pure (_get_rflagsbits_cf rflags_var)))))
              else
                (do
                  if ((eq_bits_nat v_79 4) : Bool)
                  then
                    (pure (1#1 == (← do
                          let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
                          (pure (_get_rflagsbits_zf rflags_var)))))
                  else
                    (do
                      if ((eq_bits_nat v_79 5) : Bool)
                      then
                        (pure (0#1 == (← do
                              let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
                              (pure (_get_rflagsbits_zf rflags_var)))))
                      else
                        (do
                          if ((eq_bits_nat v_79 6) : Bool)
                          then
                            (pure ((1#1 == (← do
                                    let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
                                    (pure (_get_rflagsbits_cf rflags_var)))) || (1#1 == (← do
                                    let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
                                    (pure (_get_rflagsbits_zf rflags_var))))))
                          else
                            (do
                              if ((eq_bits_nat v_79 7) : Bool)
                              then
                                (pure ((0#1 == (← do
                                        let rflags_var ← (( do readReg rflags ) : SailM rflagsbits
                                          )
                                        (pure (_get_rflagsbits_cf rflags_var)))) && (0#1 == (← do
                                        let rflags_var ← (( do readReg rflags ) : SailM rflagsbits
                                          )
                                        (pure (_get_rflagsbits_zf rflags_var))))))
                              else
                                (do
                                  if ((eq_bits_nat v_79 8) : Bool)
                                  then
                                    (pure (1#1 == (← do
                                          let rflags_var ← (( do readReg rflags ) : SailM
                                            rflagsbits )
                                          (pure (_get_rflagsbits_sf rflags_var)))))
                                  else
                                    (do
                                      if ((eq_bits_nat v_79 9) : Bool)
                                      then
                                        (pure (0#1 == (← do
                                              let rflags_var ← (( do readReg rflags ) : SailM
                                                rflagsbits )
                                              (pure (_get_rflagsbits_sf rflags_var)))))
                                      else
                                        (do
                                          if ((eq_bits_nat v_79 10) : Bool)
                                          then
                                            (pure (1#1 == (← do
                                                  let rflags_var ← (( do readReg rflags ) : SailM
                                                    rflagsbits )
                                                  (pure (_get_rflagsbits_pf rflags_var)))))
                                          else
                                            (do
                                              if ((eq_bits_nat v_79 11) : Bool)
                                              then
                                                (pure (0#1 == (← do
                                                      let rflags_var ← (( do readReg rflags ) :
                                                        SailM rflagsbits )
                                                      (pure (_get_rflagsbits_pf rflags_var)))))
                                              else
                                                (do
                                                  if ((eq_bits_nat v_79 12) : Bool)
                                                  then
                                                    (pure (! ((← do
                                                            let rflags_var ← (( do readReg rflags
                                                              ) : SailM rflagsbits )
                                                            (pure (_get_rflagsbits_sf rflags_var))) == (← do
                                                            let rflags_var ← (( do readReg rflags
                                                              ) : SailM rflagsbits )
                                                            (pure (_get_rflagsbits_of rflags_var))))))
                                                  else
                                                    (do
                                                      if ((eq_bits_nat v_79 13) : Bool)
                                                      then
                                                        (pure ((← do
                                                              let rflags_var ← (( do
                                                                readReg rflags ) : SailM rflagsbits
                                                                )
                                                              (pure (_get_rflagsbits_sf rflags_var))) == (← do
                                                              let rflags_var ← (( do
                                                                readReg rflags ) : SailM rflagsbits
                                                                )
                                                              (pure (_get_rflagsbits_of rflags_var)))))
                                                      else
                                                        (do
                                                          if ((eq_bits_nat v_79 14) : Bool)
                                                          then
                                                            (pure ((1#1 == (← do
                                                                    let rflags_var ← (( do
                                                                      readReg rflags ) : SailM
                                                                      rflagsbits )
                                                                    (pure (_get_rflagsbits_zf
                                                                        rflags_var)))) || (! ((← do
                                                                      let rflags_var ← (( do
                                                                        readReg rflags ) : SailM
                                                                        rflagsbits )
                                                                      (pure (_get_rflagsbits_sf
                                                                          rflags_var))) == (← do
                                                                      let rflags_var ← (( do
                                                                        readReg rflags ) : SailM
                                                                        rflagsbits )
                                                                      (pure (_get_rflagsbits_of
                                                                          rflags_var)))))))
                                                          else
                                                            (do
                                                              if ((eq_bits_nat v_79 15) : Bool)
                                                              then
                                                                (pure ((0#1 == (← do
                                                                        let rflags_var ← (( do
                                                                          readReg rflags ) : SailM
                                                                          rflagsbits )
                                                                        (pure (_get_rflagsbits_zf
                                                                            rflags_var)))) && ((← do
                                                                        let rflags_var ← (( do
                                                                          readReg rflags ) : SailM
                                                                          rflagsbits )
                                                                        (pure (_get_rflagsbits_sf
                                                                            rflags_var))) == (← do
                                                                        let rflags_var ← (( do
                                                                          readReg rflags ) : SailM
                                                                          rflagsbits )
                                                                        (pure (_get_rflagsbits_of
                                                                            rflags_var))))))
                                                              else (pure false))))))))))))))))

def x86_one_byte_jcc (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-ONE-BYTE-JCC"
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b001#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let branch_cond ← (( do (jcc_cmovcc_setcc_spec opcode) ) : SailM Bool )
  if (branch_cond : Bool)
  then
    (do
      let rel8 ← (( do
        (rime_size proc_mode 1 (Sail.BitVec.signExtend temp_rip 64) 1 ":X" false
          { mem_ptr? := false }) ) : SailM (sbits 64) )
      let next_rip ← (( do
        (add_to_iptr proc_mode temp_rip (bits_of_int (1 +i (BitVec.toInt rel8)) 48)) ) : SailM
        (sbits 48) )
      (write_iptr proc_mode next_rip))
  else
    (do
      let next_rip ← (( do (add_to_iptr proc_mode temp_rip 0x000000000001#48) ) : SailM (sbits 48)
        )
      (write_iptr proc_mode next_rip))

def x86_two_byte_jcc (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-TWO-BYTE-JCC"
  let offset_size ← (( do
    (check_range 0 4
      (← (select_operand_size proc_mode false rex_byte false prefixes false true true))) ) : SailM
    Int )
  let badlength? : (Option Int) :=
    (check_instruction_length start_rip temp_rip (bits_of_int offset_size 3))
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let branch_cond ← (( do (jcc_cmovcc_setcc_spec opcode) ) : SailM Bool )
  if (branch_cond : Bool)
  then
    (do
      let offset ← (( do
        (rime_size proc_mode offset_size (Sail.BitVec.signExtend temp_rip 64) 1 ":X" false
          { mem_ptr? := false }) ) : SailM (sbits 64) )
      let next_rip ← (( do
        (add_to_iptr proc_mode temp_rip (bits_of_int (offset_size +i (BitVec.toInt offset)) 48)) ) :
        SailM (sbits 48) )
      (write_iptr proc_mode next_rip))
  else
    (do
      let next_rip ← (( do (add_to_iptr proc_mode temp_rip (bits_of_int offset_size 48)) ) : SailM
        (sbits 48) )
      (write_iptr proc_mode next_rip))

def x86_jrcxz (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-JRCXZ"
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b001#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let register_size ← (( do (select_address_size proc_mode (some prefixes)) ) : SailM address_size
    )
  let branch_cond ← (( do
    (pure ((← (rgfi_size (bits_of_int register_size 4) 0x1#4 rex_byte)) == 0x0000000000000000#64))
    ) : SailM Bool )
  if (branch_cond : Bool)
  then
    (do
      let rel8 ← (( do
        (rime_size proc_mode 1 (Sail.BitVec.signExtend temp_rip 64) 1 ":X" false
          { mem_ptr? := false }) ) : SailM (sbits 64) )
      let next_rip ← (( do
        (add_to_iptr proc_mode temp_rip (bits_of_int (1 +i (BitVec.toInt rel8)) 48)) ) : SailM
        (sbits 48) )
      (write_iptr proc_mode next_rip))
  else
    (do
      let next_rip ← (( do (add_to_iptr proc_mode temp_rip 0x000000000001#48) ) : SailM (sbits 48)
        )
      (write_iptr proc_mode next_rip))

def x86_cmovcc (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-CMOVCC"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let operand_size ← (( do
    (select_operand_size proc_mode false rex_byte false prefixes false false false) ) : SailM Int )
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
  let (reg_mem, increment_rip_by, addr) ← (( do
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
  let branch_cond ← (( do (jcc_cmovcc_setcc_spec opcode) ) : SailM Bool )
  if (branch_cond : Bool)
  then
    (write_rgfi_size (bits_of_int operand_size 4) (reg_index reg rex_byte 0b10#2)
      (Sail.BitVec.truncate reg_mem 64) rex_byte)
  else
    (do
      if (((operand_size == 4) && (in_64bit_mode proc_mode)) : Bool)
      then
        (write_rgfi_size (bits_of_int operand_size 4) (reg_index reg rex_byte 0b10#2)
          (Sail.BitVec.zeroExtend
            (loghead_bits 32
              (← (rgfi_size (bits_of_int operand_size 4) (reg_index reg rex_byte 0b10#2) rex_byte)))
            64) rex_byte)
      else (pure ()))
  (write_iptr proc_mode temp_rip)

def x86_setcc (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-SETCC"
  let r_m : (BitVec 3) := (_get_modr_m_r_m modr_m)
  let mod_var : (BitVec 2) := (_get_modr_m_mod modr_m)
  let reg : (BitVec 3) := (_get_modr_m_reg modr_m)
  let p2 : (BitVec 8) := (_get_prefixes_seg prefixes)
  let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
  let (addr, increment_rip_by) ← (( do
    if ((mod_var == 0b11#2) : Bool)
    then (pure (0x0000000000000000#64, 0))
    else (x86_effective_addr proc_mode p4? temp_rip rex_byte r_m mod_var sib 0b000#3) ) : SailM
    ((sbits 64) × Int) )
  let increment_rip_by : (BitVec 3) := (bits_of_int increment_rip_by 3)
  let temp_rip ← (( do
    (add_to_iptr proc_mode temp_rip (Sail.BitVec.zeroExtend increment_rip_by 48)) ) : SailM
    (sbits 48) )
  let badlength? : (Option Int) := (check_instruction_length start_rip temp_rip 0b000#3)
  if ((is_some badlength?) : Bool)
  then (x86_fault "(!!FAULT-FRESH :GP 0 :INSTRUCTION-LENGTH BADLENGTH?)")
  else (pure ())
  let branch_cond ← (( do (jcc_cmovcc_setcc_spec opcode) ) : SailM Bool )
  let seg_reg ← (( do (select_segment_register proc_mode prefixes mod_var r_m sib) ) : SailM
    seg_reg_idx )
  let inst_ac? : Bool := true
  let sailval : Int :=
    if (branch_cond : Bool)
    then 1
    else 0
  (x86_operand_to_reg_mem proc_mode 1 inst_ac? false (bits_of_int sailval 128) seg_reg addr rex_byte
    r_m mod_var)
  (write_iptr proc_mode temp_rip)

