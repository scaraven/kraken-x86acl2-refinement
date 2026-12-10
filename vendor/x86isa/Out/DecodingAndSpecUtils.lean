import Out.Flow
import Out.Prelude
import Out.Structures
import Out.Registers
import Out.RegisterAccessors
import Out.OpcodeExt
import Out.SegmentationStructures
import Out.RegisterReadersAndWriters
import Out.MemoryAccessors
import Out.TopLevelMemory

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

def read_iptr (proc_mode : proc_mode) : SailM (BitVec 48) := do
  let iptr ← (( do (read_rip ()) ) : SailM (sbits 48) )
  if ((in_64bit_mode proc_mode) : Bool)
  then (pure iptr)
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
          then (pure (Sail.BitVec.zeroExtend (Sail.BitVec.truncate iptr 32) 48))
          else
            (pure (Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend (Sail.BitVec.truncate iptr 16) 32)
                48)))
      else (pure 0x000000000000#48))

def add_to_iptr (proc_mode : proc_mode) (iptr : (BitVec 48)) (delta : (BitVec 48)) : SailM (BitVec 48) := do
  let iptr_plus_delta : (sbits 49) := (bits_of_int ((BitVec.toInt iptr) +i (BitVec.toInt delta)) 49)
  if ((in_64bit_mode proc_mode) : Bool)
  then
    (do
      if ((← (canonical_address_p (BitVec.toInt iptr_plus_delta))) : Bool)
      then (pure (Sail.BitVec.truncate iptr_plus_delta 48))
      else (x86_model_error ":NON-CANONICAL-INSTRUCTION-POINTER"))
  else
    (do
      if ((in_compatibility_mode proc_mode) : Bool)
      then
        (do
          let cs_limit ← (( do
            (pure (loghead_bits 32 (GetElem?.getElem! (← readReg seg_hidden_limits) 1))) ) : SailM
            (BitVec 32) )
          if (((0 ≤b (BitVec.toInt iptr_plus_delta)) && (((BitVec.toInt iptr_plus_delta) ≤b (BitVec.toNatInt
                   cs_limit)) : Bool)) : Bool)
          then
            (pure (Sail.BitVec.truncate
                (Sail.BitVec.zeroExtend (Sail.BitVec.truncate iptr_plus_delta 32) 49) 48))
          else (x86_model_error ":OUT-OF-SEGMENT-INSTRUCTION-POINTER"))
      else (x86_model_error ":UNIMPLEMENTED-PROC-MODE"))

def write_iptr (proc_mode : proc_mode) (iptr : (BitVec 48)) : SailM Unit := do
  if ((in_64bit_mode proc_mode) : Bool)
  then (write_rip iptr)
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
          then (write_rip (Sail.BitVec.zeroExtend (Sail.BitVec.truncate iptr 32) 48))
          else
            (do
              let rip_var ← (( do (read_rip ()) ) : SailM (sbits 48) )
              let rip_new : (sbits 48) :=
                (changeSlice_bits rip_var 0 16 (Sail.BitVec.truncate iptr 16))
              (write_rip rip_new)))
      else (pure ()))

def select_stack_address_size (proc_mode : proc_mode) : SailM Int := do
  if ((in_64bit_mode proc_mode) : Bool)
  then (pure 8)
  else
    (do
      if ((in_compatibility_mode proc_mode) : Bool)
      then
        (do
          let ss_attr ← (( do (pure (GetElem?.getElem! (← readReg seg_hidden_attrs) 2)) ) :
            SailM (BitVec 16) )
          let ss_b : (BitVec 1) :=
            (_get_data_segment_descriptor_attributesbits_d_b
              (Mk_data_segment_descriptor_attributesbits ss_attr))
          if ((ss_b == 1#1) : Bool)
          then (pure 4)
          else (pure 2))
      else (pure 2))

def read_sptr (proc_mode : proc_mode) : SailM (BitVec 64) := do
  let sptr ← (( do (rgfi 4) ) : SailM (sbits 64) )
  if ((in_64bit_mode proc_mode) : Bool)
  then (pure sptr)
  else
    (do
      if ((in_compatibility_mode proc_mode) : Bool)
      then
        (do
          let ss_attr ← (( do (pure (GetElem?.getElem! (← readReg seg_hidden_attrs) 2)) ) :
            SailM (BitVec 16) )
          let ss_b : (BitVec 1) :=
            (_get_data_segment_descriptor_attributesbits_d_b
              (Mk_data_segment_descriptor_attributesbits ss_attr))
          if ((ss_b == 1#1) : Bool)
          then (pure (Sail.BitVec.zeroExtend (Sail.BitVec.truncate sptr 32) 64))
          else
            (pure (Sail.BitVec.zeroExtend (Sail.BitVec.zeroExtend (Sail.BitVec.truncate sptr 16) 32)
                64)))
      else (pure 0x0000000000000000#64))

def add_to_sptr (proc_mode : proc_mode) (sptr : (BitVec 64)) (delta : (BitVec 64)) : SailM (BitVec 64) := do
  let sptr_plus_delta : (sbits 65) := (bits_of_int ((BitVec.toInt sptr) +i (BitVec.toInt delta)) 65)
  if ((in_64bit_mode proc_mode) : Bool)
  then
    (do
      let sptr_plus_delta : (sbits 64) := (Sail.BitVec.truncate sptr_plus_delta 64)
      if ((← (canonical_address_p (BitVec.toInt sptr_plus_delta))) : Bool)
      then (pure sptr_plus_delta)
      else (x86_model_error ":NON-CANONICAL-STACK-ADDRESS"))
  else
    (do
      if ((in_compatibility_mode proc_mode) : Bool)
      then
        (do
          let ss_limit ← (( do (pure (GetElem?.getElem! (← readReg seg_hidden_limits) 2)) ) :
            SailM (BitVec 32) )
          let ss_attr ← (( do (pure (GetElem?.getElem! (← readReg seg_hidden_attrs) 2)) ) :
            SailM (BitVec 16) )
          let ss_b : (BitVec 1) :=
            (_get_data_segment_descriptor_attributesbits_d_b
              (Mk_data_segment_descriptor_attributesbits ss_attr))
          let ss_e : (BitVec 1) :=
            (_get_data_segment_descriptor_attributesbits_e
              (Mk_data_segment_descriptor_attributesbits ss_attr))
          let ss_lower : Int :=
            if ((ss_e == 1#1) : Bool)
            then (1 +i (BitVec.toNatInt ss_limit))
            else 0
          let ss_upper : (BitVec 32) :=
            if ((ss_e == 1#1) : Bool)
            then
              (if ((ss_b == 1#1) : Bool)
              then 0xFFFFFFFF#32
              else 0x0000FFFF#32)
            else ss_limit
          let sptr_plus_delta : (BitVec 32) :=
            if ((ss_b == 1#1) : Bool)
            then (Sail.BitVec.truncate sptr_plus_delta 32)
            else (Sail.BitVec.zeroExtend (Sail.BitVec.truncate sptr_plus_delta 16) 32)
          if ((! ((ss_lower ≤b (BitVec.toNatInt sptr_plus_delta)) && (((BitVec.toNatInt
                     sptr_plus_delta) ≤b (BitVec.toNatInt ss_upper)) : Bool))) : Bool)
          then (x86_model_error ":OUT-OF-SEGMENT-STACK-ADDRESS")
          else (pure ())
          (pure (Sail.BitVec.zeroExtend sptr_plus_delta 64)))
      else (x86_model_error ":UNIMPLEMENTED-PROC-MODE"))

def write_sptr (proc_mode : proc_mode) (sptr : (BitVec 64)) : SailM Unit := do
  if ((in_64bit_mode proc_mode) : Bool)
  then (write_rgfi 4 sptr)
  else
    (do
      if ((in_compatibility_mode proc_mode) : Bool)
      then
        (do
          let ss_attr ← (( do (pure (GetElem?.getElem! (← readReg seg_hidden_attrs) 2)) ) :
            SailM (BitVec 16) )
          let ss_b : (BitVec 1) :=
            (_get_data_segment_descriptor_attributesbits_d_b
              (Mk_data_segment_descriptor_attributesbits ss_attr))
          if ((ss_b == 1#1) : Bool)
          then (write_rgfi 4 (Sail.BitVec.zeroExtend (Sail.BitVec.truncate sptr 32) 64))
          else
            (do
              let rsp_var ← (( do (rgfi 4) ) : SailM (sbits 64) )
              let rsp_new : (sbits 64) :=
                (changeSlice_bits rsp_var 0 16 (Sail.BitVec.truncate sptr 16))
              (write_rgfi 4 rsp_new)))
      else (pure ()))

def x86_effective_addr_from_sib (proc_mode : proc_mode) (temp_rip : (BitVec 48)) (rex_byte : (BitVec 8)) (mod_var : (BitVec 2)) (sib : (BitVec 8)) : SailM (Int × (BitVec 64) × Int) := do
  let b : (BitVec 3) := (_get_sib_base sib)
  let check_alignment? : Bool := false
  let (base, displacement, nrip_bytes) ← (( do
    let v_49 := mod_var
    if ((eq_bits_nat v_49 0) : Bool)
    then
      (do
        if ((b == 0b101#3) : Bool)
        then
          (do
            let dword ← (( do
              (rime_size proc_mode 4 (Sail.BitVec.signExtend temp_rip 64) 1 ":X" check_alignment?
                { mem_ptr? := false }) ) : SailM (sbits 64) )
            (pure (0x0000000000000000#64, dword, 4)))
        else
          (pure ((← do
              if ((in_64bit_mode proc_mode) : Bool)
              then (rgfi (BitVec.toNatInt (reg_index b rex_byte 0b00#2)))
              else (pure (Sail.BitVec.zeroExtend (← (rr32 (Sail.BitVec.zeroExtend b 4))) 64))), 0x0000000000000000#64, 0)))
    else
      (do
        if ((eq_bits_nat v_49 1) : Bool)
        then
          (do
            let byte ← (( do
              (rime_size proc_mode 1 (Sail.BitVec.signExtend temp_rip 64) 1 ":X" check_alignment?
                { mem_ptr? := false }) ) : SailM (sbits 64) )
            (pure ((← do
                if ((in_64bit_mode proc_mode) : Bool)
                then (rgfi (BitVec.toNatInt (reg_index b rex_byte 0b00#2)))
                else (pure (Sail.BitVec.zeroExtend (← (rr32 (Sail.BitVec.zeroExtend b 4))) 64))), byte, 1)))
        else
          (do
            if ((eq_bits_nat v_49 2) : Bool)
            then
              (do
                let dword ← (( do
                  (rime_size proc_mode 4 (Sail.BitVec.signExtend temp_rip 64) 1 ":X"
                    check_alignment? { mem_ptr? := false }) ) : SailM (sbits 64) )
                (pure ((← do
                    if ((in_64bit_mode proc_mode) : Bool)
                    then (rgfi (BitVec.toNatInt (reg_index b rex_byte 0b00#2)))
                    else
                      (pure (Sail.BitVec.zeroExtend (← (rr32 (Sail.BitVec.zeroExtend b 4))) 64))), dword, 4)))
            else (x86_model_error "mod-can-not-be-anything-other-than-0-1-or-2"))) ) : SailM
    ((sbits 64) × (sbits 64) × Int) )
  let ix : (BitVec 4) := (reg_index (_get_sib_index sib) rex_byte 0b01#2)
  let index ← (( do
    let v_52 := ix
    if ((eq_bits_nat v_52 4) : Bool)
    then (pure 0x0000000000000000#64)
    else
      (do
        if ((in_64bit_mode proc_mode) : Bool)
        then (rgfi (BitVec.toNatInt ix))
        else
          (pure (Sail.BitVec.signExtend (Sail.BitVec.truncate (← (rgfi (BitVec.toNatInt ix))) 32)
              64))) ) : SailM (sbits 64) )
  let scale : (BitVec 2) := (_get_sib_scale sib)
  let scaled_index : Int := (ash_left_int (BitVec.toInt index) (BitVec.toNatInt scale))
  let effective_addr : Int := ((BitVec.toInt base) +i scaled_index)
  (pure (effective_addr, displacement, nrip_bytes))

def x86_effective_addr_16_disp (proc_mode : proc_mode) (temp_rip : (BitVec 48)) (mod_var : (BitVec 2)) : SailM ((BitVec 64) × Int) := do
  let v_53 := mod_var
  if ((eq_bits_nat v_53 0) : Bool)
  then (pure (0x0000000000000000#64, 0))
  else
    (do
      if ((eq_bits_nat v_53 1) : Bool)
      then
        (do
          let byte ← (( do
            (rime_size proc_mode 1 (Sail.BitVec.signExtend temp_rip 64) 1 ":X" false
              { mem_ptr? := false }) ) : SailM (sbits 64) )
          (pure (byte, 1)))
      else
        (do
          if ((eq_bits_nat v_53 2) : Bool)
          then
            (do
              let word ← (( do
                (rime_size proc_mode 2 (Sail.BitVec.signExtend temp_rip 64) 1 ":X" false
                  { mem_ptr? := false }) ) : SailM (sbits 64) )
              (pure (word, 2)))
          else (x86_model_error "mod-value-wrong")))

def x86_effective_addr_16 (proc_mode : proc_mode) (temp_rip : (BitVec 48)) (r_m : (BitVec 3)) (mod_var : (BitVec 2)) : SailM ((BitVec 16) × Int) := do
  let v_56 := r_m
  if ((eq_bits_nat v_56 0) : Bool)
  then
    (do
      let bx ← (( do (rr16 0x3#4) ) : SailM (BitVec 16) )
      let si ← (( do (rr16 0x6#4) ) : SailM (BitVec 16) )
      let (disp, increment_rip_by) ← (( do (x86_effective_addr_16_disp proc_mode temp_rip mod_var)
        ) : SailM ((sbits 64) × Int) )
      (pure ((bits_of_int ((BitVec.toNatInt bx) +i ((BitVec.toNatInt si) +i (BitVec.toInt disp))) 16), increment_rip_by)))
  else
    (do
      if ((eq_bits_nat v_56 1) : Bool)
      then
        (do
          let bx ← (( do (rr16 0x3#4) ) : SailM (BitVec 16) )
          let di ← (( do (rr16 0x7#4) ) : SailM (BitVec 16) )
          let (disp, increment_rip_by) ← (( do
            (x86_effective_addr_16_disp proc_mode temp_rip mod_var) ) : SailM ((sbits 64) × Int) )
          (pure ((bits_of_int
              ((BitVec.toNatInt bx) +i ((BitVec.toNatInt di) +i (BitVec.toInt disp))) 16), increment_rip_by)))
      else
        (do
          if ((eq_bits_nat v_56 2) : Bool)
          then
            (do
              let bp ← (( do (rr16 0x5#4) ) : SailM (BitVec 16) )
              let si ← (( do (rr16 0x6#4) ) : SailM (BitVec 16) )
              let (disp, increment_rip_by) ← (( do
                (x86_effective_addr_16_disp proc_mode temp_rip mod_var) ) : SailM
                ((sbits 64) × Int) )
              (pure ((bits_of_int
                  ((BitVec.toNatInt bp) +i ((BitVec.toNatInt si) +i (BitVec.toInt disp))) 16), increment_rip_by)))
          else
            (do
              if ((eq_bits_nat v_56 3) : Bool)
              then
                (do
                  let bp ← (( do (rr16 0x5#4) ) : SailM (BitVec 16) )
                  let di ← (( do (rr16 0x7#4) ) : SailM (BitVec 16) )
                  let (disp, increment_rip_by) ← (( do
                    (x86_effective_addr_16_disp proc_mode temp_rip mod_var) ) : SailM
                    ((sbits 64) × Int) )
                  (pure ((bits_of_int
                      ((BitVec.toNatInt bp) +i ((BitVec.toNatInt di) +i (BitVec.toInt disp))) 16), increment_rip_by)))
              else
                (do
                  if ((eq_bits_nat v_56 4) : Bool)
                  then
                    (do
                      let si ← (( do (rr16 0x6#4) ) : SailM (BitVec 16) )
                      let (disp, increment_rip_by) ← (( do
                        (x86_effective_addr_16_disp proc_mode temp_rip mod_var) ) : SailM
                        ((sbits 64) × Int) )
                      (pure ((bits_of_int ((BitVec.toNatInt si) +i (BitVec.toInt disp)) 16), increment_rip_by)))
                  else
                    (do
                      if ((eq_bits_nat v_56 5) : Bool)
                      then
                        (do
                          let di ← (( do (rr16 0x7#4) ) : SailM (BitVec 16) )
                          let (disp, increment_rip_by) ← (( do
                            (x86_effective_addr_16_disp proc_mode temp_rip mod_var) ) : SailM
                            ((sbits 64) × Int) )
                          (pure ((bits_of_int ((BitVec.toNatInt di) +i (BitVec.toInt disp)) 16), increment_rip_by)))
                      else
                        (do
                          if ((eq_bits_nat v_56 6) : Bool)
                          then
                            (do
                              let v_63 := mod_var
                              if ((eq_bits_nat v_63 0) : Bool)
                              then
                                (do
                                  let disp ← (( do
                                    (rime_size proc_mode 2 (Sail.BitVec.signExtend temp_rip 64) 1
                                      ":X" false { mem_ptr? := false }) ) : SailM (sbits 64) )
                                  (pure ((Sail.BitVec.truncate disp 16), 2)))
                              else
                                (do
                                  let bp ← (( do (rr16 0x5#4) ) : SailM (BitVec 16) )
                                  let (disp, increment_rip_by) ← (( do
                                    (x86_effective_addr_16_disp proc_mode temp_rip mod_var) ) :
                                    SailM ((sbits 64) × Int) )
                                  (pure ((bits_of_int ((BitVec.toNatInt bp) +i (BitVec.toInt disp))
                                      16), increment_rip_by))))
                          else
                            (do
                              if ((eq_bits_nat v_56 7) : Bool)
                              then
                                (do
                                  let bx ← (( do (rr16 0x3#4) ) : SailM (BitVec 16) )
                                  let (disp, increment_rip_by) ← (( do
                                    (x86_effective_addr_16_disp proc_mode temp_rip mod_var) ) :
                                    SailM ((sbits 64) × Int) )
                                  (pure ((bits_of_int ((BitVec.toNatInt bx) +i (BitVec.toInt disp))
                                      16), increment_rip_by)))
                              else (x86_model_error ":R/M-OUT-OF-RANGE"))))))))

/-- Type quantifiers: k_ex1110498_ : Bool -/
def x86_effective_addr_32_64 (proc_mode : proc_mode) (p4 : Bool) (temp_rip : (BitVec 48)) (rex_byte : (BitVec 8)) (r_m : (BitVec 3)) (mod_var : (BitVec 2)) (sib : (BitVec 8)) (num_imm_bytes : (BitVec 3)) : SailM ((BitVec 64) × Int) := do
  let (addr, displacement, increment_rip_by) ← (( do
    let v_65 := mod_var
    if ((eq_bits_nat v_65 0) : Bool)
    then
      (do
        let v_66 := r_m
        if ((eq_bits_nat v_66 4) : Bool)
        then (x86_effective_addr_from_sib proc_mode temp_rip rex_byte mod_var sib)
        else
          (do
            if ((eq_bits_nat v_66 5) : Bool)
            then
              (do
                if ((in_64bit_mode proc_mode) : Bool)
                then
                  (do
                    let dword ← (( do
                      (rime_size Mode_64bit 4 (Sail.BitVec.signExtend temp_rip 64) 1 ":X" false
                        { mem_ptr? := false }) ) : SailM (sbits 64) )
                    let next_rip ← (( do
                      (add_to_iptr Mode_64bit temp_rip
                        (bits_of_int (4 +i (BitVec.toNatInt num_imm_bytes)) 48)) ) : SailM
                      (sbits 48) )
                    (pure ((BitVec.toInt next_rip), dword, 4)))
                else
                  (do
                    let dword ← (( do
                      (rime_size proc_mode 4 (Sail.BitVec.signExtend temp_rip 64) 1 ":X" false
                        { mem_ptr? := false }) ) : SailM (sbits 64) )
                    (pure ((BitVec.toInt 0x000000000000#48), dword, 4))))
            else
              (pure ((← do
                  if ((in_64bit_mode proc_mode) : Bool)
                  then
                    (pure (BitVec.toInt
                        (← (rgfi (BitVec.toNatInt (reg_index r_m rex_byte 0b00#2))))))
                  else
                    (pure (BitVec.toInt
                        (Sail.BitVec.zeroExtend (← (rr32 (Sail.BitVec.zeroExtend r_m 4))) 64)))), 0x0000000000000000#64, 0))))
    else
      (do
        if ((eq_bits_nat v_65 1) : Bool)
        then
          (do
            let v_69 := r_m
            if ((eq_bits_nat v_69 4) : Bool)
            then (x86_effective_addr_from_sib proc_mode temp_rip rex_byte mod_var sib)
            else
              (do
                let byte2 ← (( do
                  (rime_size proc_mode 1 (Sail.BitVec.signExtend temp_rip 64) 1 ":X" false
                    { mem_ptr? := false }) ) : SailM (sbits 64) )
                let reg ← (( do
                  if ((in_64bit_mode proc_mode) : Bool)
                  then (rgfi (BitVec.toNatInt (reg_index r_m rex_byte 0b00#2)))
                  else
                    (pure (Sail.BitVec.zeroExtend (← (rr32 (Sail.BitVec.zeroExtend r_m 4))) 64)) )
                  : SailM (sbits 64) )
                (pure ((BitVec.toInt reg), byte2, 1))))
        else
          (do
            if ((eq_bits_nat v_65 2) : Bool)
            then
              (do
                let v_71 := r_m
                if ((eq_bits_nat v_71 4) : Bool)
                then (x86_effective_addr_from_sib proc_mode temp_rip rex_byte mod_var sib)
                else
                  (do
                    let dword ← (( do
                      (rime_size proc_mode 4 (Sail.BitVec.signExtend temp_rip 64) 1 ":X" false
                        { mem_ptr? := false }) ) : SailM (sbits 64) )
                    let reg ← (( do
                      if ((in_64bit_mode proc_mode) : Bool)
                      then (rgfi (BitVec.toNatInt (reg_index r_m rex_byte 0b00#2)))
                      else
                        (pure (Sail.BitVec.zeroExtend (← (rr32 (Sail.BitVec.zeroExtend r_m 4))) 64))
                      ) : SailM (sbits 64) )
                    (pure ((BitVec.toInt reg), dword, 4))))
            else (x86_model_error "mod-value-wrong"))) ) : SailM (Int × (sbits 64) × Int) )
  let dst_base : Int := (addr +i (BitVec.toInt displacement))
  let dst_base : (sbits 64) :=
    if ((in_64bit_mode proc_mode) : Bool)
    then
      (if (p4 : Bool)
      then (Sail.BitVec.zeroExtend (bits_of_int dst_base 32) 64)
      else (bits_of_int dst_base 64))
    else (Sail.BitVec.zeroExtend (bits_of_int dst_base 32) 64)
  (pure (dst_base, increment_rip_by))

/-- Type quantifiers: k_ex1110499_ : Bool -/
def x86_effective_addr (proc_mode : proc_mode) (p4 : Bool) (temp_rip : (BitVec 48)) (rex_byte : (BitVec 8)) (r_m : (BitVec 3)) (mod_var : (BitVec 2)) (sib : (BitVec 8)) (num_imm_bytes : (BitVec 3)) : SailM ((BitVec 64) × Int) := do
  if ((2 == (← (select_address_size proc_mode none))) : Bool)
  then
    (do
      let (elem0, elem1) ← (( do (x86_effective_addr_16 proc_mode temp_rip r_m mod_var) ) : SailM
        ((BitVec 16) × Int) )
      (pure ((Sail.BitVec.zeroExtend elem0 64), elem1)))
  else (x86_effective_addr_32_64 proc_mode p4 temp_rip rex_byte r_m mod_var sib num_imm_bytes)

def alignment_checking_enabled_p (_ : Unit) : SailM Bool := do
  let cr0 ← (( do (pure (Sail.BitVec.truncate (GetElem?.getElem! (← readReg ctrs) 0) 32)) ) :
    SailM (BitVec 32) )
  let am : (BitVec 1) := (_get_cr0bits_am (Mk_cr0bits cr0))
  let ac ← (( do
    let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
    (pure (_get_rflagsbits_ac rflags_var)) ) : SailM (BitVec 1) )
  let cpl ← (( do
    (pure (_get_segment_selectorbits_rpl
        (Mk_segment_selectorbits (GetElem?.getElem! (← readReg seg_visibles) 1)))) ) : SailM
    (BitVec 2) )
  (pure ((am == 1#1) && ((ac == 1#1) && (cpl == 0b11#2))))

/-- Type quantifiers: k_ex1110505_ : Bool, seg_reg : Nat, k_ex1110503_ : Bool, k_ex1110502_ : Bool, operand_size
  : Nat, reg_type : Nat, List.elem reg_type [0, 1, 2, 3, 5], List.elem operand_size
  [1, 2, 4, 6, 8, 10, 16, 32], 0 ≤ seg_reg ∧ seg_reg ≤ 5 -/
def x86_operand_from_modr_m_and_sib_bytes (proc_mode : proc_mode) (reg_type : Nat) (operand_size : Nat) (inst_ac? : Bool) (memory_ptr? : Bool) (seg_reg : Nat) (p4? : Bool) (temp_rip : (BitVec 48)) (rex_byte : (BitVec 8)) (r_m : (BitVec 3)) (mod_var : (BitVec 2)) (sib : (BitVec 8)) (num_imm_bytes : (BitVec 3)) : SailM ((BitVec 512) × Int × (BitVec 64)) := do
  let (addr, increment_rip_by) ← (( do
    if ((mod_var == 0b11#2) : Bool)
    then (pure (0x0000000000000000#64, 0))
    else (x86_effective_addr proc_mode p4? temp_rip rex_byte r_m mod_var sib num_imm_bytes) ) :
    SailM ((sbits 64) × Int) )
  let operand ← (( do
    if ((mod_var == 0b11#2) : Bool)
    then
      (do
        match reg_type with
        | 0 =>
          (pure (Sail.BitVec.zeroExtend
              (← (rgfi_size (bits_of_int operand_size 4) (reg_index r_m rex_byte 0b00#2) rex_byte))
              512))
        | 5 => (pure (Sail.BitVec.zeroExtend (← (unimplemented_mmx (BitVec.toNatInt r_m))) 512))
        | 1 =>
          (pure (Sail.BitVec.zeroExtend
              (← (xmmi_size (bits_of_int operand_size 5) (reg_index r_m rex_byte 0b00#2))) 512))
        | _ =>
          (zmmi_size (bits_of_int operand_size 7)
            (Sail.BitVec.zeroExtend (reg_index r_m rex_byte 0b00#2) 5)))
    else
      (do
        let check_alignment? ← (( do (pure (inst_ac? && (← (alignment_checking_enabled_p ()))))
          ) : SailM Bool )
        (pure (Sail.BitVec.zeroExtend
            (← (rme_size proc_mode operand_size addr seg_reg ":R" check_alignment?
                { mem_ptr? := memory_ptr? })) 512))) ) : SailM (BitVec 512) )
  (pure (operand, increment_rip_by, addr))

/-- Type quantifiers: seg_reg : Nat, k_ex1110508_ : Bool, k_ex1110507_ : Bool, operand_size : Nat, List.elem
  operand_size [1, 2, 4, 6, 8, 10, 16], 0 ≤ seg_reg ∧ seg_reg ≤ 5 -/
def x86_operand_to_reg_mem (proc_mode : proc_mode) (operand_size : Nat) (inst_ac? : Bool) (memory_ptr? : Bool) (operand : (BitVec 128)) (seg_reg : Nat) (addr : (BitVec 64)) (rex_byte : (BitVec 8)) (r_m : (BitVec 3)) (mod_var : (BitVec 2)) : SailM Unit := do
  if ((mod_var == 0b11#2) : Bool)
  then
    (write_rgfi_size (bits_of_int operand_size 4) (reg_index r_m rex_byte 0b00#2)
      (Sail.BitVec.truncate operand 64) rex_byte)
  else
    (do
      let check_alignment? ← (( do (pure (inst_ac? && (← (alignment_checking_enabled_p ())))) )
        : SailM Bool )
      (wme_size proc_mode operand_size addr seg_reg (Sail.BitVec.zeroExtend operand 256)
        check_alignment? { mem_ptr? := memory_ptr? }))

/-- Type quantifiers: seg_reg : Nat, k_ex1110510_ : Bool, 0 ≤ seg_reg ∧ seg_reg ≤ 5 -/
def x86_operand_to_mmx_mem (proc_mode : proc_mode) (inst_ac? : Bool) (operand : (BitVec 64)) (seg_reg : Nat) (addr : (BitVec 64)) (r_m : (BitVec 3)) (mod_var : (BitVec 2)) : SailM Unit := do
  if ((mod_var == 0b11#2) : Bool)
  then
    (do
      (unimplemented_bang_mmx (BitVec.toNatInt r_m) operand)
      (unimplemented_mmx_instruction_updates ()))
  else
    (do
      let check_alignment? ← (( do (pure (inst_ac? && (← (alignment_checking_enabled_p ())))) )
        : SailM Bool )
      (wme_size proc_mode 8 addr seg_reg (Sail.BitVec.zeroExtend operand 256) check_alignment?
        { mem_ptr? := false }))

/-- Type quantifiers: seg_reg : Nat, k_ex1110513_ : Bool, operand_size : Nat, List.elem operand_size
  [4, 8, 16], 0 ≤ seg_reg ∧ seg_reg ≤ 5 -/
def x86_operand_to_xmm_mem (proc_mode : proc_mode) (operand_size : Nat) (inst_ac? : Bool) (operand : (BitVec 128)) (seg_reg : Nat) (addr : (BitVec 64)) (rex_byte : (BitVec 8)) (r_m : (BitVec 3)) (mod_var : (BitVec 2)) : SailM Unit := do
  if ((mod_var == 0b11#2) : Bool)
  then
    (write_xmmi_size (bits_of_int operand_size 5) (reg_index r_m rex_byte 0b00#2)
      (BitVec.toNatInt operand))
  else
    (do
      let check_alignment? ← (( do (pure (inst_ac? && (← (alignment_checking_enabled_p ())))) )
        : SailM Bool )
      (wme_size proc_mode operand_size addr seg_reg (Sail.BitVec.zeroExtend operand 256)
        check_alignment? { mem_ptr? := false }))

/-- Type quantifiers: seg_reg : Nat, operand : Nat, k_ex1110517_ : Bool, operand_size : Nat, reg_type
  : Nat, List.elem reg_type [2, 3, 4], List.elem operand_size [4, 8, 16, 32], 0 ≤ operand, 0 ≤
  seg_reg ∧ seg_reg ≤ 5 -/
def x86_operand_to_zmm_mem (proc_mode : proc_mode) (reg_type : Nat) (operand_size : Nat) (inst_ac? : Bool) (operand : Nat) (seg_reg : Nat) (addr : (BitVec 64)) (rex_byte : (BitVec 8)) (r_m : (BitVec 3)) (mod_var : (BitVec 2)) : SailM Unit := do
  if ((mod_var == 0b11#2) : Bool)
  then
    (write_zmmi_size (bits_of_int operand_size 7)
      (Sail.BitVec.zeroExtend (reg_index r_m rex_byte 0b00#2) 5) operand { regtype := reg_type })
  else
    (do
      let check_alignment? ← (( do (pure (inst_ac? && (← (alignment_checking_enabled_p ())))) )
        : SailM Bool )
      (wme_size proc_mode operand_size addr seg_reg (bits_of_int operand 256) check_alignment?
        { mem_ptr? := false }))

/-- Type quantifiers: k_ex1110524_ : Bool, k_ex1110523_ : Bool, k_ex1110522_ : Bool, k_ex1110521_ :
  Bool, k_ex1110520_ : Bool -/
def select_operand_size (proc_mode : proc_mode) (byte_operand? : Bool) (rex_byte : (BitVec 8)) (imm? : Bool) (prefixes : (BitVec 52)) (default64? : Bool) (ignore_rex? : Bool) (ignore_p3_64? : Bool) : SailM Int := do
  if (byte_operand? : Bool)
  then (pure 1)
  else
    (do
      if ((in_64bit_mode proc_mode) : Bool)
      then
        (if (((logbitp_bits 3 rex_byte) && (! ignore_rex?)) : Bool)
        then
          (if (imm? : Bool)
          then (pure 4)
          else (pure 8))
        else
          (if (((0x66#8 == (_get_prefixes_opr prefixes)) && (! ignore_p3_64?)) : Bool)
          then (pure 2)
          else
            (if (default64? : Bool)
            then (pure 8)
            else (pure 4))))
      else
        (do
          let cs_attr ← (( do (pure (GetElem?.getElem! (← readReg seg_hidden_attrs) 1)) ) :
            SailM (BitVec 16) )
          let cs_d : (BitVec 1) :=
            (_get_code_segment_descriptor_attributesbits_d
              (Mk_code_segment_descriptor_attributesbits cs_attr))
          let p3? : Bool := (0x66#8 == (_get_prefixes_opr prefixes))
          if ((cs_d == 1#1) : Bool)
          then
            (if (p3? : Bool)
            then (pure 2)
            else (pure 4))
          else
            (if (p3? : Bool)
            then (pure 4)
            else (pure 2))))

def check_instruction_length (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (delta_rip : (BitVec 3)) : (Option Int) :=
  let start_rip : Int := (BitVec.toInt start_rip)
  let temp_rip : Int := (BitVec.toInt temp_rip)
  let delta_rip : Nat := (BitVec.toNatInt delta_rip)
  let end_rip : (sbits 49) :=
    (bits_of_int
      ((BitVec.toInt (bits_of_int temp_rip 48)) +i (BitVec.toNatInt (bits_of_int delta_rip 3))) 49)
  let length : (sbits 50) :=
    (bits_of_int ((BitVec.toInt end_rip) -i (BitVec.toInt (bits_of_int start_rip 48))) 50)
  if ((15 <b (BitVec.toInt length)) : Bool)
  then (some (BitVec.toInt length))
  else none

def rex_byte_from_vex_prefixes (proc_mode : proc_mode) (vex_prefixes : (BitVec 24)) : SailM Int := do
  if ((! (in_64bit_mode proc_mode)) : Bool)
  then (pure 0)
  else
    (do
      let vex_w : (BitVec 1) := (vex_get_w vex_prefixes)
      let vex_r ← (( do (vex_get_r vex_prefixes) ) : SailM (BitVec 1) )
      let vex_x : (BitVec 1) := (vex_get_x vex_prefixes)
      let vex_b : (BitVec 1) := (vex_get_b vex_prefixes)
      (pure (64 +i ((if ((vex_w == 0#1) : Bool)
            then 0
            else 8) +i ((if ((vex_r == 1#1) : Bool)
              then 0
              else 4) +i ((if ((vex_x == 1#1) : Bool)
                then 0
                else 2) +i (if ((vex_b == 1#1) : Bool)
                then 0
                else 1)))))))

