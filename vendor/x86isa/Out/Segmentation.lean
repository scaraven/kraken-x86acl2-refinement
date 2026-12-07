import Out.Prelude
import Out.Structures
import Out.Registers
import Out.OpcodeExt
import Out.SegmentationStructures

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

/-- Type quantifiers: seg_reg : Nat, 0 ≤ seg_reg ∧ seg_reg ≤ 5 -/
def segment_base_and_bounds (proc_mode : proc_mode) (seg_reg : Nat) : SailM ((BitVec 64) × Int × (BitVec 32)) := do
  if ((in_64bit_mode proc_mode) : Bool)
  then
    (do
      if ((seg_reg == 4) : Bool)
      then (pure ((← (read_msr 1)), 0, 0x00000000#32))
      else
        (do
          if ((seg_reg == 5) : Bool)
          then (pure ((← (read_msr 2)), 0, 0x00000000#32))
          else (pure (0x0000000000000000#64, 0, 0x00000000#32))))
  else
    (do
      if ((in_compatibility_mode proc_mode) : Bool)
      then
        (do
          let base ← (( do
            (pure (loghead_bits 64 (GetElem?.getElem! (← readReg seg_hidden_bases) seg_reg))) ) :
            SailM (BitVec 64) )
          let limit ← (( do
            (pure (loghead_bits 32 (GetElem?.getElem! (← readReg seg_hidden_limits) seg_reg))) ) :
            SailM (BitVec 32) )
          let attr ← (( do
            (pure (loghead_bits 16 (GetElem?.getElem! (← readReg seg_hidden_attrs) seg_reg))) ) :
            SailM (BitVec 16) )
          let d_b : (BitVec 1) :=
            if ((seg_reg == 1) : Bool)
            then
              (_get_code_segment_descriptor_attributesbits_d
                (Mk_code_segment_descriptor_attributesbits attr))
            else
              (_get_data_segment_descriptor_attributesbits_d_b
                (Mk_data_segment_descriptor_attributesbits attr))
          let e : (BitVec 1) :=
            if ((seg_reg == 1) : Bool)
            then 0#1
            else
              (_get_data_segment_descriptor_attributesbits_e
                (Mk_data_segment_descriptor_attributesbits attr))
          let lower : Int :=
            if ((e == 1#1) : Bool)
            then (1 +i (BitVec.toNatInt limit))
            else 0
          let upper : (BitVec 32) :=
            if ((e == 1#1) : Bool)
            then
              (if ((d_b == 1#1) : Bool)
              then 0xFFFFFFFF#32
              else 0x0000FFFF#32)
            else limit
          (pure ((Sail.BitVec.zeroExtend (Sail.BitVec.truncate base 32) 64), lower, upper)))
      else (pure (0x0000000000000000#64, 0, 0x00000000#32)))

/-- Type quantifiers: nbytes : Nat, seg_reg : Nat, 0 ≤ seg_reg ∧ seg_reg ≤ 5, List.elem nbytes
  [1, 2, 4, 6, 8, 10, 16, 32, 64] -/
def ea_to_la (proc_mode : proc_mode) (eff_addr : (BitVec 64)) (seg_reg : Nat) (nbytes : Nat) : SailM (BitVec 64) := do
  if ((in_64bit_mode proc_mode) : Bool)
  then
    (do
      let lin_addr ← (( do
        if (((seg_reg == 4) || (seg_reg == 5)) : Bool)
        then
          (do
            let (base, _, _) ← (( do (segment_base_and_bounds Mode_64bit seg_reg) ) : SailM
              ((BitVec 64) × Int × (BitVec 32)) )
            (pure (bits_of_int ((BitVec.toNatInt base) +i (BitVec.toNatInt eff_addr)) 64)))
        else (pure eff_addr) ) : SailM (sbits 64) )
      if ((! (← (canonical_address_p (BitVec.toInt lin_addr)))) : Bool)
      then (x86_model_error ":NON-CANONICAL-ADDRESS")
      else (pure ())
      (pure lin_addr))
  else
    (do
      if (((in_compatibility_mode proc_mode) || (in_protected_mode proc_mode)) : Bool)
      then
        (do
          if (((! (seg_reg == 1)) && ((! (seg_reg == 2)) && (← do
                   (pure ((BitVec.toNatInt (GetElem?.getElem! (← readReg seg_visibles) seg_reg)) <b 4))))) : Bool)
          then (x86_model_error ":NULL-SEGMENT-SELECTOR")
          else (pure ())
          let (base, lower_bound, upper_bound) ← (( do (segment_base_and_bounds proc_mode seg_reg)
            ) : SailM ((BitVec 64) × Int × (BitVec 32)) )
          let base : (BitVec 32) := (Sail.BitVec.truncate base 32)
          let lower_bound : (BitVec 33) := (bits_of_int lower_bound 33)
          let first_addr : (sbits 64) := eff_addr
          let last_addr : Int := ((BitVec.toInt eff_addr) +i (nbytes +i (Neg.neg 1)))
          if ((! (((BitVec.toNatInt lower_bound) ≤b (BitVec.toInt first_addr)) && ((last_addr ≤b (BitVec.toNatInt
                     upper_bound)) : Bool))) : Bool)
          then (x86_model_error ":SEGMENT-LIMIT-FAIL")
          else (pure ())
          let lin_addr : (BitVec 32) :=
            (bits_of_int
              ((BitVec.toNatInt base) +i (BitVec.toNatInt (Sail.BitVec.truncate eff_addr 32))) 32)
          (pure (Sail.BitVec.zeroExtend lin_addr 64)))
      else (x86_model_error ":UNIMPLEMENTED-PROC-MODE"))

def ia32e_valid_code_segment_descriptor_p (descriptor : (BitVec 64)) : (Bool × (String × (BitVec 64))) :=
  if ((! ((_get_code_segment_descriptorbits_msb_of_type (Mk_code_segment_descriptorbits descriptor)) == 1#1)) : Bool)
  then (false, (":INVALID-SEGMENT-TYPE", descriptor))
  else
    (if ((! ((_get_code_segment_descriptorbits_s (Mk_code_segment_descriptorbits descriptor)) == 1#1)) : Bool)
    then (false, (":INVALID-SEGMENT-TYPE", descriptor))
    else
      (if ((! ((_get_code_segment_descriptorbits_p (Mk_code_segment_descriptorbits descriptor)) == 1#1)) : Bool)
      then (false, (":SEGMENT-NOT-PRESENT", descriptor))
      else
        (if ((! ((_get_code_segment_descriptorbits_l (Mk_code_segment_descriptorbits descriptor)) == 1#1)) : Bool)
        then (false, (":IA32E-MODE-OFF", descriptor))
        else
          (if ((! ((_get_code_segment_descriptorbits_d (Mk_code_segment_descriptorbits descriptor)) == 0#1)) : Bool)
          then (false, (":IA32E-DEFAULT-OPERAND-SIZE-INCORRECT", descriptor))
          else (true, ("", 0x0000000000000000#64))))))

def ia32e_valid_ldt_segment_descriptor_p (descriptor : (BitVec 128)) : (Bool × (String × (BitVec 128))) :=
  let sailtype : (BitVec 4) :=
    (_get_system_segment_descriptorbits_sailtype (Mk_system_segment_descriptorbits descriptor))
  if ((! (sailtype == 0x2#4)) : Bool)
  then (false, (":INVALID-TYPE", descriptor))
  else
    (if ((! ((_get_system_segment_descriptorbits_s (Mk_system_segment_descriptorbits descriptor)) == 0#1)) : Bool)
    then (false, (":INVALID-SEGMENT-TYPE", descriptor))
    else
      (if ((! ((_get_system_segment_descriptorbits_p (Mk_system_segment_descriptorbits descriptor)) == 1#1)) : Bool)
      then (false, (":SEGMENT-NOT-PRESENT", descriptor))
      else
        (if ((! ((_get_system_segment_descriptorbits_all_zeroes?
                 (Mk_system_segment_descriptorbits descriptor)) == 0b00000#5)) : Bool)
        then (false, (":ALL-ZEROES-ABSENT", descriptor))
        else (true, ("", 0x00000000000000000000000000000000#128)))))

def ia32e_valid_call_gate_segment_descriptor_p (descriptor : (BitVec 128)) : (Bool × (String × (BitVec 128))) :=
  let sailtype : (BitVec 4) :=
    (_get_call_gate_descriptorbits_sailtype (Mk_call_gate_descriptorbits descriptor))
  if ((! (sailtype == 0xC#4)) : Bool)
  then (false, (":INVALID-TYPE", descriptor))
  else
    (if ((! ((_get_call_gate_descriptorbits_s (Mk_call_gate_descriptorbits descriptor)) == 0#1)) : Bool)
    then (false, (":INVALID-SEGMENT-TYPE", descriptor))
    else
      (if ((! ((_get_call_gate_descriptorbits_p (Mk_call_gate_descriptorbits descriptor)) == 1#1)) : Bool)
      then (false, (":SEGMENT-NOT-PRESENT", descriptor))
      else
        (if ((! ((_get_call_gate_descriptorbits_all_zeroes? (Mk_call_gate_descriptorbits descriptor)) == 0b00000#5)) : Bool)
        then (false, (":ALL-ZEROES-ABSENT", descriptor))
        else (true, ("", 0x00000000000000000000000000000000#128)))))

def make_code_segment_attr_field (descriptor : (BitVec 64)) : (BitVec 16) :=
  let a : (BitVec 1) :=
    (_get_code_segment_descriptorbits_a (Mk_code_segment_descriptorbits descriptor))
  let r : (BitVec 1) :=
    (_get_code_segment_descriptorbits_r (Mk_code_segment_descriptorbits descriptor))
  let c : (BitVec 1) :=
    (_get_code_segment_descriptorbits_c (Mk_code_segment_descriptorbits descriptor))
  let msb_of_type : (BitVec 1) :=
    (_get_code_segment_descriptorbits_msb_of_type (Mk_code_segment_descriptorbits descriptor))
  let s : (BitVec 1) :=
    (_get_code_segment_descriptorbits_s (Mk_code_segment_descriptorbits descriptor))
  let dpl : (BitVec 2) :=
    (_get_code_segment_descriptorbits_dpl (Mk_code_segment_descriptorbits descriptor))
  let p : (BitVec 1) :=
    (_get_code_segment_descriptorbits_p (Mk_code_segment_descriptorbits descriptor))
  let avl : (BitVec 1) :=
    (_get_code_segment_descriptorbits_avl (Mk_code_segment_descriptorbits descriptor))
  let l : (BitVec 1) :=
    (_get_code_segment_descriptorbits_l (Mk_code_segment_descriptorbits descriptor))
  let d : (BitVec 1) :=
    (_get_code_segment_descriptorbits_d (Mk_code_segment_descriptorbits descriptor))
  let g : (BitVec 1) :=
    (_get_code_segment_descriptorbits_g (Mk_code_segment_descriptorbits descriptor))
  (_update_code_segment_descriptor_attributesbits_g
    (_update_code_segment_descriptor_attributesbits_d
      (_update_code_segment_descriptor_attributesbits_l
        (_update_code_segment_descriptor_attributesbits_avl
          (_update_code_segment_descriptor_attributesbits_p
            (_update_code_segment_descriptor_attributesbits_dpl
              (_update_code_segment_descriptor_attributesbits_s
                (_update_code_segment_descriptor_attributesbits_msb_of_type
                  (_update_code_segment_descriptor_attributesbits_c
                    (_update_code_segment_descriptor_attributesbits_r
                      (_update_code_segment_descriptor_attributesbits_a
                        (Mk_code_segment_descriptor_attributesbits 0x0000#16) a) r) c) msb_of_type)
                s) dpl) p) avl) l) d) g)

def make_system_segment_attr_field (descriptor : (BitVec 128)) : (BitVec 16) :=
  let sailtype : (BitVec 4) :=
    (_get_system_segment_descriptorbits_sailtype (Mk_system_segment_descriptorbits descriptor))
  let s : (BitVec 1) :=
    (_get_system_segment_descriptorbits_s (Mk_system_segment_descriptorbits descriptor))
  let dpl : (BitVec 2) :=
    (_get_system_segment_descriptorbits_dpl (Mk_system_segment_descriptorbits descriptor))
  let p : (BitVec 1) :=
    (_get_system_segment_descriptorbits_p (Mk_system_segment_descriptorbits descriptor))
  let avl : (BitVec 1) :=
    (_get_system_segment_descriptorbits_avl (Mk_system_segment_descriptorbits descriptor))
  let g : (BitVec 1) :=
    (_get_system_segment_descriptorbits_g (Mk_system_segment_descriptorbits descriptor))
  (_update_system_segment_descriptor_attributesbits_g
    (_update_system_segment_descriptor_attributesbits_avl
      (_update_system_segment_descriptor_attributesbits_p
        (_update_system_segment_descriptor_attributesbits_dpl
          (_update_system_segment_descriptor_attributesbits_s
            (_update_system_segment_descriptor_attributesbits_sailtype
              (Mk_system_segment_descriptor_attributesbits 0x0000#16) sailtype) s) dpl) p) avl) g)

