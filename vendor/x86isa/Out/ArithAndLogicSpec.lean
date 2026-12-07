import Out.Structures
import Out.AddSpec
import Out.SubSpec
import Out.OrSpec
import Out.AndSpec
import Out.XorSpec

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

/-- Type quantifiers: operation : Nat, 0 ≤ operation ∧ operation ≤ 38 -/
def gpr_arith_logic_spec_1 (operation : Nat) (dst : (BitVec 8)) (src : (BitVec 8)) (input_rflags : (BitVec 32)) : SailM ((BitVec 8) × (BitVec 32) × (BitVec 32)) := do
  match operation with
  | 0 => (gpr_add_spec_1 dst src input_rflags)
  | 1 => (gpr_or_spec_1 dst src input_rflags)
  | 2 => (gpr_adc_spec_1 dst src input_rflags)
  | 3 => (gpr_and_spec_1 dst src input_rflags)
  | 4 => (gpr_sub_spec_1 dst src input_rflags)
  | 5 => (gpr_xor_spec_1 dst src input_rflags)
  | 6 => (gpr_sbb_spec_1 dst src input_rflags)
  | 7 => (gpr_and_spec_1 dst src input_rflags)
  | 8 => (gpr_sub_spec_1 dst src input_rflags)
  | 38 => (gpr_xadd_spec_1 dst src input_rflags)
  | _ => (pure (0x00#8, (Mk_rflagsbits 0x00000000#32), (Mk_rflagsbits 0x00000000#32)))

/-- Type quantifiers: operation : Nat, 0 ≤ operation ∧ operation ≤ 38 -/
def gpr_arith_logic_spec_2 (operation : Nat) (dst : (BitVec 16)) (src : (BitVec 16)) (input_rflags : (BitVec 32)) : SailM ((BitVec 16) × (BitVec 32) × (BitVec 32)) := do
  match operation with
  | 0 => (gpr_add_spec_2 dst src input_rflags)
  | 1 => (gpr_or_spec_2 dst src input_rflags)
  | 2 => (gpr_adc_spec_2 dst src input_rflags)
  | 3 => (gpr_and_spec_2 dst src input_rflags)
  | 4 => (gpr_sub_spec_2 dst src input_rflags)
  | 5 => (gpr_xor_spec_2 dst src input_rflags)
  | 6 => (gpr_sbb_spec_2 dst src input_rflags)
  | 7 => (gpr_and_spec_2 dst src input_rflags)
  | 8 => (gpr_sub_spec_2 dst src input_rflags)
  | 38 => (gpr_xadd_spec_2 dst src input_rflags)
  | _ => (pure (0x0000#16, (Mk_rflagsbits 0x00000000#32), (Mk_rflagsbits 0x00000000#32)))

/-- Type quantifiers: operation : Nat, 0 ≤ operation ∧ operation ≤ 38 -/
def gpr_arith_logic_spec_4 (operation : Nat) (dst : (BitVec 32)) (src : (BitVec 32)) (input_rflags : (BitVec 32)) : SailM ((BitVec 32) × (BitVec 32) × (BitVec 32)) := do
  match operation with
  | 0 => (gpr_add_spec_4 dst src input_rflags)
  | 1 => (gpr_or_spec_4 dst src input_rflags)
  | 2 => (gpr_adc_spec_4 dst src input_rflags)
  | 3 => (gpr_and_spec_4 dst src input_rflags)
  | 4 => (gpr_sub_spec_4 dst src input_rflags)
  | 5 => (gpr_xor_spec_4 dst src input_rflags)
  | 6 => (gpr_sbb_spec_4 dst src input_rflags)
  | 7 => (gpr_and_spec_4 dst src input_rflags)
  | 8 => (gpr_sub_spec_4 dst src input_rflags)
  | 38 => (gpr_xadd_spec_4 dst src input_rflags)
  | _ => (pure (0x00000000#32, (Mk_rflagsbits 0x00000000#32), (Mk_rflagsbits 0x00000000#32)))

/-- Type quantifiers: operation : Nat, 0 ≤ operation ∧ operation ≤ 38 -/
def gpr_arith_logic_spec_8 (operation : Nat) (dst : (BitVec 64)) (src : (BitVec 64)) (input_rflags : (BitVec 32)) : SailM ((BitVec 64) × (BitVec 32) × (BitVec 32)) := do
  match operation with
  | 0 => (gpr_add_spec_8 dst src input_rflags)
  | 1 => (gpr_or_spec_8 dst src input_rflags)
  | 2 => (gpr_adc_spec_8 dst src input_rflags)
  | 3 => (gpr_and_spec_8 dst src input_rflags)
  | 4 => (gpr_sub_spec_8 dst src input_rflags)
  | 5 => (gpr_xor_spec_8 dst src input_rflags)
  | 6 => (gpr_sbb_spec_8 dst src input_rflags)
  | 7 => (gpr_and_spec_8 dst src input_rflags)
  | 8 => (gpr_sub_spec_8 dst src input_rflags)
  | 38 => (gpr_xadd_spec_8 dst src input_rflags)
  | _ =>
    (pure (0x0000000000000000#64, (Mk_rflagsbits 0x00000000#32), (Mk_rflagsbits 0x00000000#32)))

/-- Type quantifiers: operation : Nat, operand_size : Nat, List.elem operand_size [1, 2, 4, 8], 0
  ≤ operation ∧ operation ≤ 38 -/
def gpr_arith_logic_spec (operand_size : Nat) (operation : Nat) (dst : (BitVec 64)) (src : (BitVec 64)) (input_rflags : (BitVec 32)) : SailM ((BitVec 64) × (BitVec 32) × (BitVec 32)) := do
  match operand_size with
  | 1 =>
    (do
      let (elem0, elem1, elem2) ← (( do
        (gpr_arith_logic_spec_1 operation (Sail.BitVec.truncate dst 8) (Sail.BitVec.truncate src 8)
          input_rflags) ) : SailM ((BitVec 8) × rflagsbits × rflagsbits) )
      (pure ((Sail.BitVec.zeroExtend elem0 64), elem1, elem2)))
  | 2 =>
    (do
      let (elem0, elem1, elem2) ← (( do
        (gpr_arith_logic_spec_2 operation (Sail.BitVec.truncate dst 16)
          (Sail.BitVec.truncate src 16) input_rflags) ) : SailM
        ((BitVec 16) × rflagsbits × rflagsbits) )
      (pure ((Sail.BitVec.zeroExtend elem0 64), elem1, elem2)))
  | 4 =>
    (do
      let (elem0, elem1, elem2) ← (( do
        (gpr_arith_logic_spec_4 operation (Sail.BitVec.truncate dst 32)
          (Sail.BitVec.truncate src 32) input_rflags) ) : SailM
        ((BitVec 32) × rflagsbits × rflagsbits) )
      (pure ((Sail.BitVec.zeroExtend elem0 64), elem1, elem2)))
  | _ => (gpr_arith_logic_spec_8 operation dst src input_rflags)

