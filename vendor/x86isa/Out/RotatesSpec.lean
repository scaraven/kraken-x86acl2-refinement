import Out.Flow
import Out.Prelude
import Out.Structures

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

def rcl_spec_8 (dst : (BitVec 8)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 8) × (BitVec 32) × (BitVec 32)) := do
  let old_cf : (BitVec 1) := (_get_rflagsbits_cf input_rflags)
  let new_dst : (BitVec 9) := (changeSlice_bits (Sail.BitVec.zeroExtend dst 9) 8 1 old_cf)
  let raw_result : (BitVec 9) := (rotate_left_bits new_dst 9 (BitVec.toNatInt src))
  let result : (BitVec 8) := (Sail.BitVec.truncate raw_result 8)
  let (output_rflags, undefined_flags) ← (( do
    let v_180 := src
    if ((eq_bits_nat v_180 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_180 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (logbit_bits 8 raw_result)
            let of ← (( do (b_xor (BitVec.toNatInt cf) (BitVec.toNatInt (logbit_bits 7 result))) )
              : SailM Int )
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_of (_update_rflagsbits_cf input_rflags cf) (bits_of_int of 1))
            (pure (output_rflags, (Mk_rflagsbits 0x00000000#32))))
        else
          (let cf : (BitVec 1) := (logbit_bits 8 raw_result)
          let output_rflags : rflagsbits := (_update_rflagsbits_cf input_rflags cf)
          let undefined_flags : rflagsbits :=
            (_update_rflagsbits_of (Mk_rflagsbits 0x00000000#32) 1#1)
          (pure (output_rflags, undefined_flags)))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (result, output_rflags, undefined_flags))

def rcl_spec_16 (dst : (BitVec 16)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 16) × (BitVec 32) × (BitVec 32)) := do
  let old_cf : (BitVec 1) := (_get_rflagsbits_cf input_rflags)
  let new_dst : (BitVec 17) := (changeSlice_bits (Sail.BitVec.zeroExtend dst 17) 16 1 old_cf)
  let raw_result : (BitVec 17) := (rotate_left_bits new_dst 17 (BitVec.toNatInt src))
  let result : (BitVec 16) := (Sail.BitVec.truncate raw_result 16)
  let (output_rflags, undefined_flags) ← (( do
    let v_182 := src
    if ((eq_bits_nat v_182 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_182 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (logbit_bits 16 raw_result)
            let of ← (( do (b_xor (BitVec.toNatInt cf) (BitVec.toNatInt (logbit_bits 15 result)))
              ) : SailM Int )
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_of (_update_rflagsbits_cf input_rflags cf) (bits_of_int of 1))
            (pure (output_rflags, (Mk_rflagsbits 0x00000000#32))))
        else
          (let cf : (BitVec 1) := (logbit_bits 16 raw_result)
          let output_rflags : rflagsbits := (_update_rflagsbits_cf input_rflags cf)
          let undefined_flags : rflagsbits :=
            (_update_rflagsbits_of (Mk_rflagsbits 0x00000000#32) 1#1)
          (pure (output_rflags, undefined_flags)))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (result, output_rflags, undefined_flags))

def rcl_spec_32 (dst : (BitVec 32)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 32) × (BitVec 32) × (BitVec 32)) := do
  let old_cf : (BitVec 1) := (_get_rflagsbits_cf input_rflags)
  let new_dst : (BitVec 33) := (changeSlice_bits (Sail.BitVec.zeroExtend dst 33) 32 1 old_cf)
  let raw_result : (BitVec 33) := (rotate_left_bits new_dst 33 (BitVec.toNatInt src))
  let result : (BitVec 32) := (Sail.BitVec.truncate raw_result 32)
  let (output_rflags, undefined_flags) ← (( do
    let v_184 := src
    if ((eq_bits_nat v_184 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_184 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (logbit_bits 32 raw_result)
            let of ← (( do (b_xor (BitVec.toNatInt cf) (BitVec.toNatInt (logbit_bits 31 result)))
              ) : SailM Int )
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_of (_update_rflagsbits_cf input_rflags cf) (bits_of_int of 1))
            (pure (output_rflags, (Mk_rflagsbits 0x00000000#32))))
        else
          (let cf : (BitVec 1) := (logbit_bits 32 raw_result)
          let output_rflags : rflagsbits := (_update_rflagsbits_cf input_rflags cf)
          let undefined_flags : rflagsbits :=
            (_update_rflagsbits_of (Mk_rflagsbits 0x00000000#32) 1#1)
          (pure (output_rflags, undefined_flags)))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (result, output_rflags, undefined_flags))

def rcl_spec_64 (dst : (BitVec 64)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 64) × (BitVec 32) × (BitVec 32)) := do
  let old_cf : (BitVec 1) := (_get_rflagsbits_cf input_rflags)
  let new_dst : (BitVec 65) := (changeSlice_bits (Sail.BitVec.zeroExtend dst 65) 64 1 old_cf)
  let raw_result : (BitVec 65) := (rotate_left_bits new_dst 65 (BitVec.toNatInt src))
  let result : (BitVec 64) := (Sail.BitVec.truncate raw_result 64)
  let (output_rflags, undefined_flags) ← (( do
    let v_186 := src
    if ((eq_bits_nat v_186 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_186 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (logbit_bits 64 raw_result)
            let of ← (( do (b_xor (BitVec.toNatInt cf) (BitVec.toNatInt (logbit_bits 63 result)))
              ) : SailM Int )
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_of (_update_rflagsbits_cf input_rflags cf) (bits_of_int of 1))
            (pure (output_rflags, (Mk_rflagsbits 0x00000000#32))))
        else
          (let cf : (BitVec 1) := (logbit_bits 64 raw_result)
          let output_rflags : rflagsbits := (_update_rflagsbits_cf input_rflags cf)
          let undefined_flags : rflagsbits :=
            (_update_rflagsbits_of (Mk_rflagsbits 0x00000000#32) 1#1)
          (pure (output_rflags, undefined_flags)))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (result, output_rflags, undefined_flags))

/-- Type quantifiers: size : Nat, List.elem size [1, 2, 4, 8] -/
def rcl_spec (size : Nat) (dst : (BitVec 64)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 64) × (BitVec 32) × (BitVec 32)) := do
  match size with
  | 1 =>
    (do
      let (elem0, elem1, elem2) ← (( do (rcl_spec_8 (Sail.BitVec.truncate dst 8) src input_rflags)
        ) : SailM ((BitVec 8) × rflagsbits × rflagsbits) )
      (pure ((Sail.BitVec.zeroExtend elem0 64), elem1, elem2)))
  | 2 =>
    (do
      let (elem0, elem1, elem2) ← (( do
        (rcl_spec_16 (Sail.BitVec.truncate dst 16) src input_rflags) ) : SailM
        ((BitVec 16) × rflagsbits × rflagsbits) )
      (pure ((Sail.BitVec.zeroExtend elem0 64), elem1, elem2)))
  | 4 =>
    (do
      let (elem0, elem1, elem2) ← (( do
        (rcl_spec_32 (Sail.BitVec.truncate dst 32) src input_rflags) ) : SailM
        ((BitVec 32) × rflagsbits × rflagsbits) )
      (pure ((Sail.BitVec.zeroExtend elem0 64), elem1, elem2)))
  | 8 => (rcl_spec_64 dst src input_rflags)
  | _ =>
    (pure (0x0000000000000000#64, (Mk_rflagsbits 0x00000000#32), (Mk_rflagsbits 0x00000000#32)))

def rol_spec_8 (dst : (BitVec 8)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 8) × (BitVec 32) × (BitVec 32)) := do
  let result : (BitVec 8) := (rotate_left_bits dst 8 (BitVec.toNatInt src))
  let (output_rflags, undefined_flags) ← (( do
    let v_188 := src
    if ((eq_bits_nat v_188 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_188 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (Sail.BitVec.extractLsb result 0 0)
            let of ← (( do (b_xor (BitVec.toNatInt cf) (BitVec.toNatInt (logbit_bits 7 result))) )
              : SailM Int )
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_of (_update_rflagsbits_cf input_rflags cf) (bits_of_int of 1))
            (pure (output_rflags, (Mk_rflagsbits 0x00000000#32))))
        else
          (let cf : (BitVec 1) := (Sail.BitVec.extractLsb result 0 0)
          let output_rflags : rflagsbits := (_update_rflagsbits_cf input_rflags cf)
          let undefined_flags : rflagsbits :=
            (_update_rflagsbits_of (Mk_rflagsbits 0x00000000#32) 1#1)
          (pure (output_rflags, undefined_flags)))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (result, output_rflags, undefined_flags))

def rol_spec_16 (dst : (BitVec 16)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 16) × (BitVec 32) × (BitVec 32)) := do
  let result : (BitVec 16) := (rotate_left_bits dst 16 (BitVec.toNatInt src))
  let (output_rflags, undefined_flags) ← (( do
    let v_190 := src
    if ((eq_bits_nat v_190 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_190 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (Sail.BitVec.extractLsb result 0 0)
            let of ← (( do (b_xor (BitVec.toNatInt cf) (BitVec.toNatInt (logbit_bits 15 result)))
              ) : SailM Int )
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_of (_update_rflagsbits_cf input_rflags cf) (bits_of_int of 1))
            (pure (output_rflags, (Mk_rflagsbits 0x00000000#32))))
        else
          (let cf : (BitVec 1) := (Sail.BitVec.extractLsb result 0 0)
          let output_rflags : rflagsbits := (_update_rflagsbits_cf input_rflags cf)
          let undefined_flags : rflagsbits :=
            (_update_rflagsbits_of (Mk_rflagsbits 0x00000000#32) 1#1)
          (pure (output_rflags, undefined_flags)))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (result, output_rflags, undefined_flags))

def rol_spec_32 (dst : (BitVec 32)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 32) × (BitVec 32) × (BitVec 32)) := do
  let result : (BitVec 32) := (rotate_left_bits dst 32 (BitVec.toNatInt src))
  let (output_rflags, undefined_flags) ← (( do
    let v_192 := src
    if ((eq_bits_nat v_192 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_192 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (Sail.BitVec.extractLsb result 0 0)
            let of ← (( do (b_xor (BitVec.toNatInt cf) (BitVec.toNatInt (logbit_bits 31 result)))
              ) : SailM Int )
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_of (_update_rflagsbits_cf input_rflags cf) (bits_of_int of 1))
            (pure (output_rflags, (Mk_rflagsbits 0x00000000#32))))
        else
          (let cf : (BitVec 1) := (Sail.BitVec.extractLsb result 0 0)
          let output_rflags : rflagsbits := (_update_rflagsbits_cf input_rflags cf)
          let undefined_flags : rflagsbits :=
            (_update_rflagsbits_of (Mk_rflagsbits 0x00000000#32) 1#1)
          (pure (output_rflags, undefined_flags)))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (result, output_rflags, undefined_flags))

def rol_spec_64 (dst : (BitVec 64)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 64) × (BitVec 32) × (BitVec 32)) := do
  let result : (BitVec 64) := (rotate_left_bits dst 64 (BitVec.toNatInt src))
  let (output_rflags, undefined_flags) ← (( do
    let v_194 := src
    if ((eq_bits_nat v_194 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_194 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (Sail.BitVec.extractLsb result 0 0)
            let of ← (( do (b_xor (BitVec.toNatInt cf) (BitVec.toNatInt (logbit_bits 63 result)))
              ) : SailM Int )
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_of (_update_rflagsbits_cf input_rflags cf) (bits_of_int of 1))
            (pure (output_rflags, (Mk_rflagsbits 0x00000000#32))))
        else
          (let cf : (BitVec 1) := (Sail.BitVec.extractLsb result 0 0)
          let output_rflags : rflagsbits := (_update_rflagsbits_cf input_rflags cf)
          let undefined_flags : rflagsbits :=
            (_update_rflagsbits_of (Mk_rflagsbits 0x00000000#32) 1#1)
          (pure (output_rflags, undefined_flags)))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (result, output_rflags, undefined_flags))

/-- Type quantifiers: size : Nat, List.elem size [1, 2, 4, 8] -/
def rol_spec (size : Nat) (dst : (BitVec 64)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 64) × (BitVec 32) × (BitVec 32)) := do
  match size with
  | 1 =>
    (do
      let (elem0, elem1, elem2) ← (( do (rol_spec_8 (Sail.BitVec.truncate dst 8) src input_rflags)
        ) : SailM ((BitVec 8) × rflagsbits × rflagsbits) )
      (pure ((Sail.BitVec.zeroExtend elem0 64), elem1, elem2)))
  | 2 =>
    (do
      let (elem0, elem1, elem2) ← (( do
        (rol_spec_16 (Sail.BitVec.truncate dst 16) src input_rflags) ) : SailM
        ((BitVec 16) × rflagsbits × rflagsbits) )
      (pure ((Sail.BitVec.zeroExtend elem0 64), elem1, elem2)))
  | 4 =>
    (do
      let (elem0, elem1, elem2) ← (( do
        (rol_spec_32 (Sail.BitVec.truncate dst 32) src input_rflags) ) : SailM
        ((BitVec 32) × rflagsbits × rflagsbits) )
      (pure ((Sail.BitVec.zeroExtend elem0 64), elem1, elem2)))
  | 8 => (rol_spec_64 dst src input_rflags)
  | _ =>
    (pure (0x0000000000000000#64, (Mk_rflagsbits 0x00000000#32), (Mk_rflagsbits 0x00000000#32)))

def rcr_spec_8 (dst : (BitVec 8)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 8) × (BitVec 32) × (BitVec 32)) := do
  let input_cf : (BitVec 1) := (_get_rflagsbits_cf input_rflags)
  let new_dst : (BitVec 9) := (changeSlice_bits (Sail.BitVec.zeroExtend dst 9) 8 1 input_cf)
  let raw_result : (BitVec 9) := (rotate_right_bits new_dst 9 (BitVec.toNatInt src))
  let result : (BitVec 8) := (Sail.BitVec.truncate raw_result 8)
  let (output_rflags, undefined_flags) ← (( do
    let v_196 := src
    if ((eq_bits_nat v_196 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_196 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (logbit_bits 8 raw_result)
            let of ← (( do
              (b_xor (BitVec.toNatInt (logbit_bits 7 result))
                (BitVec.toNatInt (Sail.BitVec.extractLsb result 6 6))) ) : SailM Int )
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_of (_update_rflagsbits_cf input_rflags cf) (bits_of_int of 1))
            (pure (output_rflags, (Mk_rflagsbits 0x00000000#32))))
        else
          (let cf : (BitVec 1) := (logbit_bits 8 raw_result)
          let output_rflags : rflagsbits := (_update_rflagsbits_cf input_rflags cf)
          let undefined_flags : rflagsbits :=
            (_update_rflagsbits_of (Mk_rflagsbits 0x00000000#32) 1#1)
          (pure (output_rflags, undefined_flags)))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (result, output_rflags, undefined_flags))

def rcr_spec_16 (dst : (BitVec 16)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 16) × (BitVec 32) × (BitVec 32)) := do
  let input_cf : (BitVec 1) := (_get_rflagsbits_cf input_rflags)
  let new_dst : (BitVec 17) := (changeSlice_bits (Sail.BitVec.zeroExtend dst 17) 16 1 input_cf)
  let raw_result : (BitVec 17) := (rotate_right_bits new_dst 17 (BitVec.toNatInt src))
  let result : (BitVec 16) := (Sail.BitVec.truncate raw_result 16)
  let (output_rflags, undefined_flags) ← (( do
    let v_198 := src
    if ((eq_bits_nat v_198 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_198 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (logbit_bits 16 raw_result)
            let of ← (( do
              (b_xor (BitVec.toNatInt (logbit_bits 15 result))
                (BitVec.toNatInt (Sail.BitVec.extractLsb result 14 14))) ) : SailM Int )
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_of (_update_rflagsbits_cf input_rflags cf) (bits_of_int of 1))
            (pure (output_rflags, (Mk_rflagsbits 0x00000000#32))))
        else
          (let cf : (BitVec 1) := (logbit_bits 16 raw_result)
          let output_rflags : rflagsbits := (_update_rflagsbits_cf input_rflags cf)
          let undefined_flags : rflagsbits :=
            (_update_rflagsbits_of (Mk_rflagsbits 0x00000000#32) 1#1)
          (pure (output_rflags, undefined_flags)))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (result, output_rflags, undefined_flags))

def rcr_spec_32 (dst : (BitVec 32)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 32) × (BitVec 32) × (BitVec 32)) := do
  let input_cf : (BitVec 1) := (_get_rflagsbits_cf input_rflags)
  let new_dst : (BitVec 33) := (changeSlice_bits (Sail.BitVec.zeroExtend dst 33) 32 1 input_cf)
  let raw_result : (BitVec 33) := (rotate_right_bits new_dst 33 (BitVec.toNatInt src))
  let result : (BitVec 32) := (Sail.BitVec.truncate raw_result 32)
  let (output_rflags, undefined_flags) ← (( do
    let v_200 := src
    if ((eq_bits_nat v_200 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_200 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (logbit_bits 32 raw_result)
            let of ← (( do
              (b_xor (BitVec.toNatInt (logbit_bits 31 result))
                (BitVec.toNatInt (Sail.BitVec.extractLsb result 30 30))) ) : SailM Int )
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_of (_update_rflagsbits_cf input_rflags cf) (bits_of_int of 1))
            (pure (output_rflags, (Mk_rflagsbits 0x00000000#32))))
        else
          (let cf : (BitVec 1) := (logbit_bits 32 raw_result)
          let output_rflags : rflagsbits := (_update_rflagsbits_cf input_rflags cf)
          let undefined_flags : rflagsbits :=
            (_update_rflagsbits_of (Mk_rflagsbits 0x00000000#32) 1#1)
          (pure (output_rflags, undefined_flags)))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (result, output_rflags, undefined_flags))

def rcr_spec_64 (dst : (BitVec 64)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 64) × (BitVec 32) × (BitVec 32)) := do
  let input_cf : (BitVec 1) := (_get_rflagsbits_cf input_rflags)
  let new_dst : (BitVec 65) := (changeSlice_bits (Sail.BitVec.zeroExtend dst 65) 64 1 input_cf)
  let raw_result : (BitVec 65) := (rotate_right_bits new_dst 65 (BitVec.toNatInt src))
  let result : (BitVec 64) := (Sail.BitVec.truncate raw_result 64)
  let (output_rflags, undefined_flags) ← (( do
    let v_202 := src
    if ((eq_bits_nat v_202 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_202 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (logbit_bits 64 raw_result)
            let of ← (( do
              (b_xor (BitVec.toNatInt (logbit_bits 63 result))
                (BitVec.toNatInt (Sail.BitVec.extractLsb result 62 62))) ) : SailM Int )
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_of (_update_rflagsbits_cf input_rflags cf) (bits_of_int of 1))
            (pure (output_rflags, (Mk_rflagsbits 0x00000000#32))))
        else
          (let cf : (BitVec 1) := (logbit_bits 64 raw_result)
          let output_rflags : rflagsbits := (_update_rflagsbits_cf input_rflags cf)
          let undefined_flags : rflagsbits :=
            (_update_rflagsbits_of (Mk_rflagsbits 0x00000000#32) 1#1)
          (pure (output_rflags, undefined_flags)))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (result, output_rflags, undefined_flags))

/-- Type quantifiers: size : Nat, List.elem size [1, 2, 4, 8] -/
def rcr_spec (size : Nat) (dst : (BitVec 64)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 64) × (BitVec 32) × (BitVec 32)) := do
  match size with
  | 1 =>
    (do
      let (elem0, elem1, elem2) ← (( do (rcr_spec_8 (Sail.BitVec.truncate dst 8) src input_rflags)
        ) : SailM ((BitVec 8) × rflagsbits × rflagsbits) )
      (pure ((Sail.BitVec.zeroExtend elem0 64), elem1, elem2)))
  | 2 =>
    (do
      let (elem0, elem1, elem2) ← (( do
        (rcr_spec_16 (Sail.BitVec.truncate dst 16) src input_rflags) ) : SailM
        ((BitVec 16) × rflagsbits × rflagsbits) )
      (pure ((Sail.BitVec.zeroExtend elem0 64), elem1, elem2)))
  | 4 =>
    (do
      let (elem0, elem1, elem2) ← (( do
        (rcr_spec_32 (Sail.BitVec.truncate dst 32) src input_rflags) ) : SailM
        ((BitVec 32) × rflagsbits × rflagsbits) )
      (pure ((Sail.BitVec.zeroExtend elem0 64), elem1, elem2)))
  | 8 => (rcr_spec_64 dst src input_rflags)
  | _ =>
    (pure (0x0000000000000000#64, (Mk_rflagsbits 0x00000000#32), (Mk_rflagsbits 0x00000000#32)))

def ror_spec_8 (dst : (BitVec 8)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 8) × (BitVec 32) × (BitVec 32)) := do
  let result : (BitVec 8) := (rotate_right_bits dst 8 (BitVec.toNatInt src))
  let (output_rflags, undefined_flags) ← (( do
    let v_204 := src
    if ((eq_bits_nat v_204 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_204 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (logbit_bits 7 result)
            let of ← (( do
              (b_xor (BitVec.toNatInt (logbit_bits 7 result))
                (BitVec.toNatInt (Sail.BitVec.extractLsb result 6 6))) ) : SailM Int )
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_of (_update_rflagsbits_cf input_rflags cf) (bits_of_int of 1))
            (pure (output_rflags, (Mk_rflagsbits 0x00000000#32))))
        else
          (let cf : (BitVec 1) := (logbit_bits 7 result)
          let output_rflags : rflagsbits := (_update_rflagsbits_cf input_rflags cf)
          let undefined_flags : rflagsbits :=
            (_update_rflagsbits_of (Mk_rflagsbits 0x00000000#32) 1#1)
          (pure (output_rflags, undefined_flags)))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (result, output_rflags, undefined_flags))

def ror_spec_16 (dst : (BitVec 16)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 16) × (BitVec 32) × (BitVec 32)) := do
  let result : (BitVec 16) := (rotate_right_bits dst 16 (BitVec.toNatInt src))
  let (output_rflags, undefined_flags) ← (( do
    let v_206 := src
    if ((eq_bits_nat v_206 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_206 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (logbit_bits 15 result)
            let of ← (( do
              (b_xor (BitVec.toNatInt (logbit_bits 15 result))
                (BitVec.toNatInt (Sail.BitVec.extractLsb result 14 14))) ) : SailM Int )
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_of (_update_rflagsbits_cf input_rflags cf) (bits_of_int of 1))
            (pure (output_rflags, (Mk_rflagsbits 0x00000000#32))))
        else
          (let cf : (BitVec 1) := (logbit_bits 15 result)
          let output_rflags : rflagsbits := (_update_rflagsbits_cf input_rflags cf)
          let undefined_flags : rflagsbits :=
            (_update_rflagsbits_of (Mk_rflagsbits 0x00000000#32) 1#1)
          (pure (output_rflags, undefined_flags)))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (result, output_rflags, undefined_flags))

def ror_spec_32 (dst : (BitVec 32)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 32) × (BitVec 32) × (BitVec 32)) := do
  let result : (BitVec 32) := (rotate_right_bits dst 32 (BitVec.toNatInt src))
  let (output_rflags, undefined_flags) ← (( do
    let v_208 := src
    if ((eq_bits_nat v_208 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_208 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (logbit_bits 31 result)
            let of ← (( do
              (b_xor (BitVec.toNatInt (logbit_bits 31 result))
                (BitVec.toNatInt (Sail.BitVec.extractLsb result 30 30))) ) : SailM Int )
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_of (_update_rflagsbits_cf input_rflags cf) (bits_of_int of 1))
            (pure (output_rflags, (Mk_rflagsbits 0x00000000#32))))
        else
          (let cf : (BitVec 1) := (logbit_bits 31 result)
          let output_rflags : rflagsbits := (_update_rflagsbits_cf input_rflags cf)
          let undefined_flags : rflagsbits :=
            (_update_rflagsbits_of (Mk_rflagsbits 0x00000000#32) 1#1)
          (pure (output_rflags, undefined_flags)))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (result, output_rflags, undefined_flags))

def ror_spec_64 (dst : (BitVec 64)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 64) × (BitVec 32) × (BitVec 32)) := do
  let result : (BitVec 64) := (rotate_right_bits dst 64 (BitVec.toNatInt src))
  let (output_rflags, undefined_flags) ← (( do
    let v_210 := src
    if ((eq_bits_nat v_210 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_210 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (logbit_bits 63 result)
            let of ← (( do
              (b_xor (BitVec.toNatInt (logbit_bits 63 result))
                (BitVec.toNatInt (Sail.BitVec.extractLsb result 62 62))) ) : SailM Int )
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_of (_update_rflagsbits_cf input_rflags cf) (bits_of_int of 1))
            (pure (output_rflags, (Mk_rflagsbits 0x00000000#32))))
        else
          (let cf : (BitVec 1) := (logbit_bits 63 result)
          let output_rflags : rflagsbits := (_update_rflagsbits_cf input_rflags cf)
          let undefined_flags : rflagsbits :=
            (_update_rflagsbits_of (Mk_rflagsbits 0x00000000#32) 1#1)
          (pure (output_rflags, undefined_flags)))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (result, output_rflags, undefined_flags))

/-- Type quantifiers: size : Nat, List.elem size [1, 2, 4, 8] -/
def ror_spec (size : Nat) (dst : (BitVec 64)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 64) × (BitVec 32) × (BitVec 32)) := do
  match size with
  | 1 =>
    (do
      let (elem0, elem1, elem2) ← (( do (ror_spec_8 (Sail.BitVec.truncate dst 8) src input_rflags)
        ) : SailM ((BitVec 8) × rflagsbits × rflagsbits) )
      (pure ((Sail.BitVec.zeroExtend elem0 64), elem1, elem2)))
  | 2 =>
    (do
      let (elem0, elem1, elem2) ← (( do
        (ror_spec_16 (Sail.BitVec.truncate dst 16) src input_rflags) ) : SailM
        ((BitVec 16) × rflagsbits × rflagsbits) )
      (pure ((Sail.BitVec.zeroExtend elem0 64), elem1, elem2)))
  | 4 =>
    (do
      let (elem0, elem1, elem2) ← (( do
        (ror_spec_32 (Sail.BitVec.truncate dst 32) src input_rflags) ) : SailM
        ((BitVec 32) × rflagsbits × rflagsbits) )
      (pure ((Sail.BitVec.zeroExtend elem0 64), elem1, elem2)))
  | 8 => (ror_spec_64 dst src input_rflags)
  | _ =>
    (pure (0x0000000000000000#64, (Mk_rflagsbits 0x00000000#32), (Mk_rflagsbits 0x00000000#32)))

/-- Type quantifiers: size : Nat, List.elem size [4, 8] -/
def rorx_spec (size : Nat) (src : (BitVec 64)) (cnt : (BitVec 8)) : (BitVec 64) :=
  (match size with
  | 4 => (rotate_right_bits src 32 (BitVec.toNatInt (cnt &&& 0x1F#8)))
  | 8 => (rotate_right_bits src 64 (BitVec.toNatInt (cnt &&& 0x3F#8)))
  | _ => 0x0000000000000000#64 : (BitVec 64))

