import Out.Flow
import Out.Prelude
import Out.Structures
import Out.Registers
import Out.OpcodeExt
import Out.SegmentationStructures
import Out.Segmentation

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

/-- Type quantifiers: k_ex1110409_ : Bool, operand_size : Nat, List.elem operand_size
  [1, 2, 4, 6, 8, 10, 16, 32, 64] -/
def address_aligned_p (addr : (BitVec 48)) (operand_size : Nat) (memory_ptr? : Bool) : SailM Bool := do
  match operand_size with
  | 1 => (pure true)
  | 6 => (pure ((addr &&& 0x000000000003#48) == 0x000000000000#48))
  | 10 => (pure ((addr &&& 0x000000000007#48) == 0x000000000000#48))
  | _ =>
    (do
      if ((memory_ptr? && (operand_size == 4)) : Bool)
      then (pure ((addr &&& 0x000000000001#48) == 0x000000000000#48))
      else
        (pure ((addr &&& (bits_of_int (← (check_range 0 65 (operand_size -i 1))) 48)) == 0x000000000000#48)))

/-- Type quantifiers: k_ex1110414_ : Bool, k_ex1110413_ : Bool, seg_reg : Nat, nbytes : Nat, addr_size
  : Nat, List.elem addr_size [2, 4, 8], List.elem nbytes [1, 2, 4, 6, 8, 10, 16], 0 ≤ seg_reg ∧
  seg_reg ≤ 5 -/
def check_linear_memory_access (proc_mode : proc_mode) (addr_size : Nat) (nbytes : Nat) (lin_addr : (BitVec 64)) (base_reg : (Option Nat)) (seg_reg : Nat) (access_kind : String) (check_alignment? : Bool) (mem_ptr? : Bool) : SailM Unit := do
  if ((! ((! check_alignment?) || (← (address_aligned_p (Sail.BitVec.truncate lin_addr 48) nbytes
             mem_ptr?)))) : Bool)
  then (x86_fault ":UNALIGNED-LINEAR-ADDRESS")
  else (pure ())

def select_base_register (proc_mode : proc_mode) (rex_byte : (BitVec 8)) (r_m : (BitVec 3)) (mod_var : (BitVec 2)) (sib : (BitVec 8)) : (Option Nat) :=
  none

def select_address_size (proc_mode : proc_mode) (prefixes : (Option (BitVec 52))) : SailM Int := do
  let p4? : Bool :=
    match prefixes with
    | .some prefixes => (0x67#8 == (_get_prefixes_adr prefixes))
    | none => false
  if ((in_64bit_mode proc_mode) : Bool)
  then
    (if (p4? : Bool)
    then (pure 4)
    else (pure 8))
  else
    (do
      let cs_attr ← (( do (pure (GetElem?.getElem! (← readReg seg_hidden_attrs) 1)) ) : SailM
        (BitVec 16) )
      let cs_d : (BitVec 1) :=
        (_get_code_segment_descriptor_attributesbits_d
          (Mk_code_segment_descriptor_attributesbits cs_attr))
      if ((cs_d == 1#1) : Bool)
      then
        (if (p4? : Bool)
        then (pure 2)
        else (pure 4))
      else
        (if (p4? : Bool)
        then (pure 4)
        else (pure 2)))

def select_moffset_size (proc_mode : proc_mode) (prefixes : (Option (BitVec 52))) : SailM Int := do
  (select_address_size proc_mode prefixes)

def select_segment_register (proc_mode : proc_mode) (prefixes : (BitVec 52)) (mod_var : (BitVec 2)) (r_m : (BitVec 3)) (sib : (BitVec 8)) : SailM Nat := do
  let v_43 := (_get_prefixes_seg prefixes)
  if ((eq_bits_nat v_43 46) : Bool)
  then (pure 1)
  else
    (do
      if ((eq_bits_nat v_43 54) : Bool)
      then (pure 2)
      else
        (do
          if ((eq_bits_nat v_43 62) : Bool)
          then (pure 3)
          else
            (do
              if ((eq_bits_nat v_43 38) : Bool)
              then (pure 0)
              else
                (do
                  if ((eq_bits_nat v_43 100) : Bool)
                  then (pure 4)
                  else
                    (do
                      if ((eq_bits_nat v_43 101) : Bool)
                      then (pure 5)
                      else
                        (do
                          let addr_size ← (( do (select_address_size proc_mode (some prefixes)) )
                            : SailM Int )
                          if ((addr_size == 2) : Bool)
                          then
                            (if ((((! (mod_var == 0b11#2)) && ((r_m == 0b010#3) || (r_m == 0b011#3))) || (((mod_var == 0b01#2) || (mod_var == 0b10#2)) && (r_m == 0b110#3))) : Bool)
                            then (pure 2)
                            else (pure 3))
                          else
                            (if (((((mod_var == 0b01#2) || (mod_var == 0b10#2)) && (r_m == 0b101#3)) || (((! (mod_var == 0b11#2)) && ((r_m == 0b100#3) && ((_get_sib_base
                                           sib) == 0b100#3))) || (((mod_var == 0b01#2) || (mod_var == 0b10#2)) && ((r_m == 0b100#3) && ((_get_sib_base
                                           sib) == 0b101#3))))) : Bool)
                            then (pure 2)
                            else (pure 3))))))))

/-- Type quantifiers: k_ex1110418_ : Bool, k_ex1110417_ : Bool, seg_reg : Nat, addr_size : Nat, nbytes
  : Nat, List.elem nbytes [1, 2, 4, 6, 8, 10, 16], List.elem addr_size [2, 4, 8], 0 ≤ seg_reg ∧
  seg_reg ≤ 5 -/
def load_bytes_from_ea (proc_mode : proc_mode) (addr_size : Nat) (nbytes : Nat) (eff_addr : (BitVec 64)) (base_reg : (Option Nat)) (seg_reg : Nat) (r_x : String) (check_alignment? : Bool) (mem_ptr? : Bool) : SailM (BitVec (8 * nbytes)) := do
  let cs_attrs ← do
    (pure (Mk_code_segment_descriptor_attributesbits
        (GetElem?.getElem! (← readReg seg_hidden_attrs) 1)))
  if (((! (in_64bit_mode proc_mode)) && ((seg_reg == 1) && ((r_x == ":R") && ((_get_code_segment_descriptor_attributesbits_r
               cs_attrs) == 0#1)))) : Bool)
  then (x86_fault ":EXECUTE-ONLY-CODE-SEGMENT")
  else
    (do
      let lin_addr ← (( do (ea_to_la proc_mode eff_addr seg_reg nbytes) ) : SailM (sbits 64) )
      (check_linear_memory_access proc_mode addr_size nbytes lin_addr base_reg seg_reg r_x
        check_alignment? mem_ptr?)
      (rb nbytes lin_addr r_x))

/-- Type quantifiers: k_ex1110422_ : Bool, k_ex1110421_ : Bool, seg_reg : Nat, addr_size : Nat, nbytes
  : Nat, List.elem nbytes [1, 2, 4, 6, 8, 10, 16], List.elem addr_size [2, 4, 8], 0 ≤ seg_reg ∧
  seg_reg ≤ 5 -/
def store_bytes_to_ea (proc_mode : proc_mode) (addr_size : Nat) (nbytes : Nat) (eff_addr : (BitVec 64)) (base_reg : (Option Nat)) (seg_reg : Nat) (data : (BitVec (8 * nbytes))) (check_alignment? : Bool) (mem_ptr? : Bool) : SailM Unit := do
  let seg_attrs ← do
    (pure (Mk_data_segment_descriptor_attributesbits
        (GetElem?.getElem! (← readReg seg_hidden_attrs) seg_reg)))
  if (((! (in_64bit_mode proc_mode)) && ((seg_reg == 1) || ((_get_data_segment_descriptor_attributesbits_w
             seg_attrs) == 0#1))) : Bool)
  then (x86_fault ":NON-WRITABLE-SEGMENT")
  else
    (do
      let lin_addr ← (( do (ea_to_la proc_mode eff_addr seg_reg nbytes) ) : SailM (sbits 64) )
      (check_linear_memory_access proc_mode addr_size nbytes lin_addr base_reg seg_reg ":W"
        check_alignment? mem_ptr?)
      (wb nbytes lin_addr ":W" data))

