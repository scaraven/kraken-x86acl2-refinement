import Out.Flow
import Out.Prelude
import Out.Structures
import Out.RflagsSpec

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

def sal_shl_spec_8 (dst : (BitVec 8)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 8) × (BitVec 32) × (BitVec 32)) := do
  let raw_result : Int := (ash_left_int (BitVec.toNatInt dst) (BitVec.toNatInt src))
  let result : (BitVec 8) := (bits_of_int raw_result 8)
  let (output_rflags, undefined_flags) ← (( do
    let v_144 := src
    if ((eq_bits_nat v_144 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_144 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (Sail.BitVec.extractLsb dst 7 7)
            let pf ← (( do (pf_spec8 result) ) : SailM (BitVec 1) )
            let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
            let sf : (BitVec 1) := (sf_spec8 result)
            let of ← (( do (b_xor (BitVec.toNatInt cf) (BitVec.toNatInt (logbit_bits 7 result))) )
              : SailM Int )
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_of
                (_update_rflagsbits_sf
                  (_update_rflagsbits_zf
                    (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf) zf) sf)
                (bits_of_int of 1))
            let undefined_flags : rflagsbits :=
              (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
            (pure (output_rflags, undefined_flags)))
        else
          (do
            if ((8 ≤b (BitVec.toNatInt src)) : Bool)
            then
              (do
                let pf ← (( do (pf_spec8 result) ) : SailM (BitVec 1) )
                let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
                let sf : (BitVec 1) := (sf_spec8 result)
                let output_rflags : rflagsbits :=
                  (_update_rflagsbits_sf
                    (_update_rflagsbits_zf (_update_rflagsbits_pf input_rflags pf) zf) sf)
                let undefined_flags : rflagsbits :=
                  (_update_rflagsbits_of
                    (_update_rflagsbits_af (_update_rflagsbits_cf (Mk_rflagsbits 0x00000000#32) 1#1)
                      1#1) 1#1)
                (pure (output_rflags, undefined_flags)))
            else
              (do
                let cf ← (( do (bitslice dst (8 -i (BitVec.toNatInt src)) 1) ) : SailM (BitVec 1)
                  )
                let pf ← (( do (pf_spec8 result) ) : SailM (BitVec 1) )
                let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
                let sf : (BitVec 1) := (sf_spec8 result)
                let output_rflags : rflagsbits :=
                  (_update_rflagsbits_sf
                    (_update_rflagsbits_zf
                      (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf) zf) sf)
                let undefined_flags : rflagsbits :=
                  (_update_rflagsbits_of (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
                    1#1)
                (pure (output_rflags, undefined_flags))))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (result, output_rflags, undefined_flags))

def sal_shl_spec_16 (dst : (BitVec 16)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 16) × (BitVec 32) × (BitVec 32)) := do
  let raw_result : Int := (ash_left_int (BitVec.toNatInt dst) (BitVec.toNatInt src))
  let result : (BitVec 16) := (bits_of_int raw_result 16)
  let (output_rflags, undefined_flags) ← (( do
    let v_146 := src
    if ((eq_bits_nat v_146 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_146 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (Sail.BitVec.extractLsb dst 15 15)
            let pf ← (( do (pf_spec16 result) ) : SailM (BitVec 1) )
            let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
            let sf : (BitVec 1) := (sf_spec16 result)
            let of ← (( do (b_xor (BitVec.toNatInt cf) (BitVec.toNatInt (logbit_bits 15 result)))
              ) : SailM Int )
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_of
                (_update_rflagsbits_sf
                  (_update_rflagsbits_zf
                    (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf) zf) sf)
                (bits_of_int of 1))
            let undefined_flags : rflagsbits :=
              (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
            (pure (output_rflags, undefined_flags)))
        else
          (do
            if ((16 ≤b (BitVec.toNatInt src)) : Bool)
            then
              (do
                let pf ← (( do (pf_spec16 result) ) : SailM (BitVec 1) )
                let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
                let sf : (BitVec 1) := (sf_spec16 result)
                let output_rflags : rflagsbits :=
                  (_update_rflagsbits_sf
                    (_update_rflagsbits_zf (_update_rflagsbits_pf input_rflags pf) zf) sf)
                let undefined_flags : rflagsbits :=
                  (_update_rflagsbits_of
                    (_update_rflagsbits_af (_update_rflagsbits_cf (Mk_rflagsbits 0x00000000#32) 1#1)
                      1#1) 1#1)
                (pure (output_rflags, undefined_flags)))
            else
              (do
                let cf ← (( do (bitslice dst (16 -i (BitVec.toNatInt src)) 1) ) : SailM (BitVec 1)
                  )
                let pf ← (( do (pf_spec16 result) ) : SailM (BitVec 1) )
                let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
                let sf : (BitVec 1) := (sf_spec16 result)
                let output_rflags : rflagsbits :=
                  (_update_rflagsbits_sf
                    (_update_rflagsbits_zf
                      (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf) zf) sf)
                let undefined_flags : rflagsbits :=
                  (_update_rflagsbits_of (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
                    1#1)
                (pure (output_rflags, undefined_flags))))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (result, output_rflags, undefined_flags))

def sal_shl_spec_32 (dst : (BitVec 32)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 32) × (BitVec 32) × (BitVec 32)) := do
  let raw_result : Int := (ash_left_int (BitVec.toNatInt dst) (BitVec.toNatInt src))
  let result : (BitVec 32) := (bits_of_int raw_result 32)
  let (output_rflags, undefined_flags) ← (( do
    let v_148 := src
    if ((eq_bits_nat v_148 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_148 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (Sail.BitVec.extractLsb dst 31 31)
            let pf ← (( do (pf_spec32 result) ) : SailM (BitVec 1) )
            let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
            let sf : (BitVec 1) := (sf_spec32 result)
            let of ← (( do (b_xor (BitVec.toNatInt cf) (BitVec.toNatInt (logbit_bits 31 result)))
              ) : SailM Int )
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_of
                (_update_rflagsbits_sf
                  (_update_rflagsbits_zf
                    (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf) zf) sf)
                (bits_of_int of 1))
            let undefined_flags : rflagsbits :=
              (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
            (pure (output_rflags, undefined_flags)))
        else
          (do
            if ((32 ≤b (BitVec.toNatInt src)) : Bool)
            then
              (do
                let pf ← (( do (pf_spec32 result) ) : SailM (BitVec 1) )
                let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
                let sf : (BitVec 1) := (sf_spec32 result)
                let output_rflags : rflagsbits :=
                  (_update_rflagsbits_sf
                    (_update_rflagsbits_zf (_update_rflagsbits_pf input_rflags pf) zf) sf)
                let undefined_flags : rflagsbits :=
                  (_update_rflagsbits_of
                    (_update_rflagsbits_af (_update_rflagsbits_cf (Mk_rflagsbits 0x00000000#32) 1#1)
                      1#1) 1#1)
                (pure (output_rflags, undefined_flags)))
            else
              (do
                let cf ← (( do (bitslice dst (32 -i (BitVec.toNatInt src)) 1) ) : SailM (BitVec 1)
                  )
                let pf ← (( do (pf_spec32 result) ) : SailM (BitVec 1) )
                let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
                let sf : (BitVec 1) := (sf_spec32 result)
                let output_rflags : rflagsbits :=
                  (_update_rflagsbits_sf
                    (_update_rflagsbits_zf
                      (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf) zf) sf)
                let undefined_flags : rflagsbits :=
                  (_update_rflagsbits_of (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
                    1#1)
                (pure (output_rflags, undefined_flags))))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (result, output_rflags, undefined_flags))

def sal_shl_spec_64 (dst : (BitVec 64)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 64) × (BitVec 32) × (BitVec 32)) := do
  let raw_result : Int := (ash_left_int (BitVec.toNatInt dst) (BitVec.toNatInt src))
  let result : (BitVec 64) := (bits_of_int raw_result 64)
  let (output_rflags, undefined_flags) ← (( do
    let v_150 := src
    if ((eq_bits_nat v_150 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_150 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (Sail.BitVec.extractLsb dst 63 63)
            let pf ← (( do (pf_spec64 result) ) : SailM (BitVec 1) )
            let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
            let sf : (BitVec 1) := (sf_spec64 result)
            let of ← (( do (b_xor (BitVec.toNatInt cf) (BitVec.toNatInt (logbit_bits 63 result)))
              ) : SailM Int )
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_of
                (_update_rflagsbits_sf
                  (_update_rflagsbits_zf
                    (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf) zf) sf)
                (bits_of_int of 1))
            let undefined_flags : rflagsbits :=
              (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
            (pure (output_rflags, undefined_flags)))
        else
          (do
            if ((64 ≤b (BitVec.toNatInt src)) : Bool)
            then
              (do
                let pf ← (( do (pf_spec64 result) ) : SailM (BitVec 1) )
                let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
                let sf : (BitVec 1) := (sf_spec64 result)
                let output_rflags : rflagsbits :=
                  (_update_rflagsbits_sf
                    (_update_rflagsbits_zf (_update_rflagsbits_pf input_rflags pf) zf) sf)
                let undefined_flags : rflagsbits :=
                  (_update_rflagsbits_of
                    (_update_rflagsbits_af (_update_rflagsbits_cf (Mk_rflagsbits 0x00000000#32) 1#1)
                      1#1) 1#1)
                (pure (output_rflags, undefined_flags)))
            else
              (do
                let cf ← (( do (bitslice dst (64 -i (BitVec.toNatInt src)) 1) ) : SailM (BitVec 1)
                  )
                let pf ← (( do (pf_spec64 result) ) : SailM (BitVec 1) )
                let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
                let sf : (BitVec 1) := (sf_spec64 result)
                let output_rflags : rflagsbits :=
                  (_update_rflagsbits_sf
                    (_update_rflagsbits_zf
                      (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf) zf) sf)
                let undefined_flags : rflagsbits :=
                  (_update_rflagsbits_of (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
                    1#1)
                (pure (output_rflags, undefined_flags))))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (result, output_rflags, undefined_flags))

/-- Type quantifiers: size : Nat, List.elem size [1, 2, 4, 8] -/
def sal_shl_spec (size : Nat) (dst : (BitVec 64)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 64) × (BitVec 32) × (BitVec 32)) := do
  match size with
  | 1 =>
    (do
      let (elem0, elem1, elem2) ← (( do
        (sal_shl_spec_8 (Sail.BitVec.truncate dst 8) src input_rflags) ) : SailM
        ((BitVec 8) × rflagsbits × rflagsbits) )
      (pure ((Sail.BitVec.zeroExtend elem0 64), elem1, elem2)))
  | 2 =>
    (do
      let (elem0, elem1, elem2) ← (( do
        (sal_shl_spec_16 (Sail.BitVec.truncate dst 16) src input_rflags) ) : SailM
        ((BitVec 16) × rflagsbits × rflagsbits) )
      (pure ((Sail.BitVec.zeroExtend elem0 64), elem1, elem2)))
  | 4 =>
    (do
      let (elem0, elem1, elem2) ← (( do
        (sal_shl_spec_32 (Sail.BitVec.truncate dst 32) src input_rflags) ) : SailM
        ((BitVec 32) × rflagsbits × rflagsbits) )
      (pure ((Sail.BitVec.zeroExtend elem0 64), elem1, elem2)))
  | 8 => (sal_shl_spec_64 dst src input_rflags)
  | _ =>
    (pure (0x0000000000000000#64, (Mk_rflagsbits 0x00000000#32), (Mk_rflagsbits 0x00000000#32)))

def shr_spec_8 (dst : (BitVec 8)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 8) × (BitVec 32) × (BitVec 32)) := do
  let neg_src : (sbits 9) := (bits_of_int (Neg.neg (BitVec.toNatInt src)) 9)
  let raw_result : (BitVec 8) :=
    (bits_of_int (ash_int (BitVec.toNatInt dst) (BitVec.toInt neg_src)) 8)
  let result : (BitVec 8) := raw_result
  let (output_rflags, undefined_flags) ← (( do
    let v_152 := src
    if ((eq_bits_nat v_152 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_152 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (Sail.BitVec.extractLsb dst 0 0)
            let pf ← (( do (pf_spec8 result) ) : SailM (BitVec 1) )
            let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
            let sf : (BitVec 1) := (sf_spec8 result)
            let of : (BitVec 1) := (Sail.BitVec.extractLsb dst 7 7)
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_of
                (_update_rflagsbits_sf
                  (_update_rflagsbits_zf
                    (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf) zf) sf) of)
            let undefined_flags : rflagsbits :=
              (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
            (pure (output_rflags, undefined_flags)))
        else
          (do
            if ((8 ≤b (BitVec.toNatInt src)) : Bool)
            then
              (do
                let pf ← (( do (pf_spec8 result) ) : SailM (BitVec 1) )
                let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
                let sf : (BitVec 1) := (sf_spec8 result)
                let output_rflags : rflagsbits :=
                  (_update_rflagsbits_sf
                    (_update_rflagsbits_zf (_update_rflagsbits_pf input_rflags pf) zf) sf)
                let undefined_flags : rflagsbits :=
                  (_update_rflagsbits_of
                    (_update_rflagsbits_af (_update_rflagsbits_cf (Mk_rflagsbits 0x00000000#32) 1#1)
                      1#1) 1#1)
                (pure (output_rflags, undefined_flags)))
            else
              (do
                let cf ← (( do (bitslice dst ((BitVec.toNatInt src) -i 1) 1) ) : SailM (BitVec 1)
                  )
                let pf ← (( do (pf_spec8 result) ) : SailM (BitVec 1) )
                let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
                let sf : (BitVec 1) := (sf_spec8 result)
                let output_rflags : rflagsbits :=
                  (_update_rflagsbits_sf
                    (_update_rflagsbits_zf
                      (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf) zf) sf)
                let undefined_flags : rflagsbits :=
                  (_update_rflagsbits_of (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
                    1#1)
                (pure (output_rflags, undefined_flags))))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (result, output_rflags, undefined_flags))

def shr_spec_16 (dst : (BitVec 16)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 16) × (BitVec 32) × (BitVec 32)) := do
  let neg_src : (sbits 17) := (bits_of_int (Neg.neg (BitVec.toNatInt src)) 17)
  let raw_result : (BitVec 16) :=
    (bits_of_int (ash_int (BitVec.toNatInt dst) (BitVec.toInt neg_src)) 16)
  let result : (BitVec 16) := raw_result
  let (output_rflags, undefined_flags) ← (( do
    let v_154 := src
    if ((eq_bits_nat v_154 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_154 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (Sail.BitVec.extractLsb dst 0 0)
            let pf ← (( do (pf_spec16 result) ) : SailM (BitVec 1) )
            let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
            let sf : (BitVec 1) := (sf_spec16 result)
            let of : (BitVec 1) := (Sail.BitVec.extractLsb dst 15 15)
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_of
                (_update_rflagsbits_sf
                  (_update_rflagsbits_zf
                    (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf) zf) sf) of)
            let undefined_flags : rflagsbits :=
              (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
            (pure (output_rflags, undefined_flags)))
        else
          (do
            if ((16 ≤b (BitVec.toNatInt src)) : Bool)
            then
              (do
                let pf ← (( do (pf_spec16 result) ) : SailM (BitVec 1) )
                let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
                let sf : (BitVec 1) := (sf_spec16 result)
                let output_rflags : rflagsbits :=
                  (_update_rflagsbits_sf
                    (_update_rflagsbits_zf (_update_rflagsbits_pf input_rflags pf) zf) sf)
                let undefined_flags : rflagsbits :=
                  (_update_rflagsbits_of
                    (_update_rflagsbits_af (_update_rflagsbits_cf (Mk_rflagsbits 0x00000000#32) 1#1)
                      1#1) 1#1)
                (pure (output_rflags, undefined_flags)))
            else
              (do
                let cf ← (( do (bitslice dst ((BitVec.toNatInt src) -i 1) 1) ) : SailM (BitVec 1)
                  )
                let pf ← (( do (pf_spec16 result) ) : SailM (BitVec 1) )
                let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
                let sf : (BitVec 1) := (sf_spec16 result)
                let output_rflags : rflagsbits :=
                  (_update_rflagsbits_sf
                    (_update_rflagsbits_zf
                      (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf) zf) sf)
                let undefined_flags : rflagsbits :=
                  (_update_rflagsbits_of (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
                    1#1)
                (pure (output_rflags, undefined_flags))))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (result, output_rflags, undefined_flags))

def shr_spec_32 (dst : (BitVec 32)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 32) × (BitVec 32) × (BitVec 32)) := do
  let neg_src : (sbits 33) := (bits_of_int (Neg.neg (BitVec.toNatInt src)) 33)
  let raw_result : (BitVec 32) :=
    (bits_of_int (ash_int (BitVec.toNatInt dst) (BitVec.toInt neg_src)) 32)
  let result : (BitVec 32) := raw_result
  let (output_rflags, undefined_flags) ← (( do
    let v_156 := src
    if ((eq_bits_nat v_156 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_156 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (Sail.BitVec.extractLsb dst 0 0)
            let pf ← (( do (pf_spec32 result) ) : SailM (BitVec 1) )
            let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
            let sf : (BitVec 1) := (sf_spec32 result)
            let of : (BitVec 1) := (Sail.BitVec.extractLsb dst 31 31)
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_of
                (_update_rflagsbits_sf
                  (_update_rflagsbits_zf
                    (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf) zf) sf) of)
            let undefined_flags : rflagsbits :=
              (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
            (pure (output_rflags, undefined_flags)))
        else
          (do
            if ((32 ≤b (BitVec.toNatInt src)) : Bool)
            then
              (do
                let pf ← (( do (pf_spec32 result) ) : SailM (BitVec 1) )
                let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
                let sf : (BitVec 1) := (sf_spec32 result)
                let output_rflags : rflagsbits :=
                  (_update_rflagsbits_sf
                    (_update_rflagsbits_zf (_update_rflagsbits_pf input_rflags pf) zf) sf)
                let undefined_flags : rflagsbits :=
                  (_update_rflagsbits_of
                    (_update_rflagsbits_af (_update_rflagsbits_cf (Mk_rflagsbits 0x00000000#32) 1#1)
                      1#1) 1#1)
                (pure (output_rflags, undefined_flags)))
            else
              (do
                let cf ← (( do (bitslice dst ((BitVec.toNatInt src) -i 1) 1) ) : SailM (BitVec 1)
                  )
                let pf ← (( do (pf_spec32 result) ) : SailM (BitVec 1) )
                let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
                let sf : (BitVec 1) := (sf_spec32 result)
                let output_rflags : rflagsbits :=
                  (_update_rflagsbits_sf
                    (_update_rflagsbits_zf
                      (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf) zf) sf)
                let undefined_flags : rflagsbits :=
                  (_update_rflagsbits_of (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
                    1#1)
                (pure (output_rflags, undefined_flags))))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (result, output_rflags, undefined_flags))

def shr_spec_64 (dst : (BitVec 64)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 64) × (BitVec 32) × (BitVec 32)) := do
  let neg_src : (sbits 65) := (bits_of_int (Neg.neg (BitVec.toNatInt src)) 65)
  let raw_result : (BitVec 64) :=
    (bits_of_int (ash_int (BitVec.toNatInt dst) (BitVec.toInt neg_src)) 64)
  let result : (BitVec 64) := raw_result
  let (output_rflags, undefined_flags) ← (( do
    let v_158 := src
    if ((eq_bits_nat v_158 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_158 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (Sail.BitVec.extractLsb dst 0 0)
            let pf ← (( do (pf_spec64 result) ) : SailM (BitVec 1) )
            let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
            let sf : (BitVec 1) := (sf_spec64 result)
            let of : (BitVec 1) := (Sail.BitVec.extractLsb dst 63 63)
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_of
                (_update_rflagsbits_sf
                  (_update_rflagsbits_zf
                    (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf) zf) sf) of)
            let undefined_flags : rflagsbits :=
              (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
            (pure (output_rflags, undefined_flags)))
        else
          (do
            if ((64 ≤b (BitVec.toNatInt src)) : Bool)
            then
              (do
                let pf ← (( do (pf_spec64 result) ) : SailM (BitVec 1) )
                let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
                let sf : (BitVec 1) := (sf_spec64 result)
                let output_rflags : rflagsbits :=
                  (_update_rflagsbits_sf
                    (_update_rflagsbits_zf (_update_rflagsbits_pf input_rflags pf) zf) sf)
                let undefined_flags : rflagsbits :=
                  (_update_rflagsbits_of
                    (_update_rflagsbits_af (_update_rflagsbits_cf (Mk_rflagsbits 0x00000000#32) 1#1)
                      1#1) 1#1)
                (pure (output_rflags, undefined_flags)))
            else
              (do
                let cf ← (( do (bitslice dst ((BitVec.toNatInt src) -i 1) 1) ) : SailM (BitVec 1)
                  )
                let pf ← (( do (pf_spec64 result) ) : SailM (BitVec 1) )
                let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
                let sf : (BitVec 1) := (sf_spec64 result)
                let output_rflags : rflagsbits :=
                  (_update_rflagsbits_sf
                    (_update_rflagsbits_zf
                      (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf) zf) sf)
                let undefined_flags : rflagsbits :=
                  (_update_rflagsbits_of (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
                    1#1)
                (pure (output_rflags, undefined_flags))))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (result, output_rflags, undefined_flags))

/-- Type quantifiers: size : Nat, List.elem size [1, 2, 4, 8] -/
def shr_spec (size : Nat) (dst : (BitVec 64)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 64) × (BitVec 32) × (BitVec 32)) := do
  match size with
  | 1 =>
    (do
      let (elem0, elem1, elem2) ← (( do (shr_spec_8 (Sail.BitVec.truncate dst 8) src input_rflags)
        ) : SailM ((BitVec 8) × rflagsbits × rflagsbits) )
      (pure ((Sail.BitVec.zeroExtend elem0 64), elem1, elem2)))
  | 2 =>
    (do
      let (elem0, elem1, elem2) ← (( do
        (shr_spec_16 (Sail.BitVec.truncate dst 16) src input_rflags) ) : SailM
        ((BitVec 16) × rflagsbits × rflagsbits) )
      (pure ((Sail.BitVec.zeroExtend elem0 64), elem1, elem2)))
  | 4 =>
    (do
      let (elem0, elem1, elem2) ← (( do
        (shr_spec_32 (Sail.BitVec.truncate dst 32) src input_rflags) ) : SailM
        ((BitVec 32) × rflagsbits × rflagsbits) )
      (pure ((Sail.BitVec.zeroExtend elem0 64), elem1, elem2)))
  | 8 => (shr_spec_64 dst src input_rflags)
  | _ =>
    (pure (0x0000000000000000#64, (Mk_rflagsbits 0x00000000#32), (Mk_rflagsbits 0x00000000#32)))

def sar_spec_8 (dst : (BitVec 8)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 8) × (BitVec 32) × (BitVec 32)) := do
  let neg_src : (sbits 9) := (bits_of_int (Neg.neg (BitVec.toNatInt src)) 9)
  let raw_result_not_sign_extended : (BitVec 8) :=
    (bits_of_int (ash_int (BitVec.toNatInt dst) (BitVec.toInt neg_src)) 8)
  let raw_result ← (( do
    if (((logbit_bits 7 dst) == 1#1) : Bool)
    then
      (pure (loghead_int 8
          (ash_int (← (binary_logext 8 (BitVec.toNatInt dst))) (BitVec.toInt neg_src))))
    else (pure (BitVec.toNatInt raw_result_not_sign_extended)) ) : SailM Int )
  let result : (BitVec 8) := (bits_of_int raw_result 8)
  let (output_rflags, undefined_flags) ← (( do
    let v_160 := src
    if ((eq_bits_nat v_160 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_160 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (Sail.BitVec.extractLsb dst 0 0)
            let pf ← (( do (pf_spec8 result) ) : SailM (BitVec 1) )
            let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
            let sf : (BitVec 1) := (sf_spec8 result)
            let of : Int := 0
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_of
                (_update_rflagsbits_sf
                  (_update_rflagsbits_zf
                    (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf) zf) sf)
                (bits_of_int of 1))
            let undefined_flags : rflagsbits :=
              (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
            (pure (output_rflags, undefined_flags)))
        else
          (do
            let cf ← (( do
              if ((8 ≤b (BitVec.toNatInt src)) : Bool)
              then (pure (Sail.BitVec.extractLsb dst 7 7))
              else (bitslice dst ((BitVec.toNatInt src) -i 1) 1) ) : SailM (BitVec 1) )
            let pf ← (( do (pf_spec8 result) ) : SailM (BitVec 1) )
            let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
            let sf : (BitVec 1) := (sf_spec8 result)
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_sf
                (_update_rflagsbits_zf
                  (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf) zf) sf)
            let undefined_flags : rflagsbits :=
              (_update_rflagsbits_of (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1) 1#1)
            (pure (output_rflags, undefined_flags)))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (result, output_rflags, undefined_flags))

def sar_spec_16 (dst : (BitVec 16)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 16) × (BitVec 32) × (BitVec 32)) := do
  let neg_src : (sbits 17) := (bits_of_int (Neg.neg (BitVec.toNatInt src)) 17)
  let raw_result_not_sign_extended : (BitVec 16) :=
    (bits_of_int (ash_int (BitVec.toNatInt dst) (BitVec.toInt neg_src)) 16)
  let raw_result ← (( do
    if (((logbit_bits 15 dst) == 1#1) : Bool)
    then
      (pure (loghead_int 16
          (ash_int (← (binary_logext 16 (BitVec.toNatInt dst))) (BitVec.toInt neg_src))))
    else (pure (BitVec.toNatInt raw_result_not_sign_extended)) ) : SailM Int )
  let result : (BitVec 16) := (bits_of_int raw_result 16)
  let (output_rflags, undefined_flags) ← (( do
    let v_162 := src
    if ((eq_bits_nat v_162 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_162 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (Sail.BitVec.extractLsb dst 0 0)
            let pf ← (( do (pf_spec16 result) ) : SailM (BitVec 1) )
            let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
            let sf : (BitVec 1) := (sf_spec16 result)
            let of : Int := 0
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_of
                (_update_rflagsbits_sf
                  (_update_rflagsbits_zf
                    (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf) zf) sf)
                (bits_of_int of 1))
            let undefined_flags : rflagsbits :=
              (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
            (pure (output_rflags, undefined_flags)))
        else
          (do
            let cf ← (( do
              if ((16 ≤b (BitVec.toNatInt src)) : Bool)
              then (pure (Sail.BitVec.extractLsb dst 15 15))
              else (bitslice dst ((BitVec.toNatInt src) -i 1) 1) ) : SailM (BitVec 1) )
            let pf ← (( do (pf_spec16 result) ) : SailM (BitVec 1) )
            let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
            let sf : (BitVec 1) := (sf_spec16 result)
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_sf
                (_update_rflagsbits_zf
                  (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf) zf) sf)
            let undefined_flags : rflagsbits :=
              (_update_rflagsbits_of (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1) 1#1)
            (pure (output_rflags, undefined_flags)))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (result, output_rflags, undefined_flags))

def sar_spec_32 (dst : (BitVec 32)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 32) × (BitVec 32) × (BitVec 32)) := do
  let neg_src : (sbits 33) := (bits_of_int (Neg.neg (BitVec.toNatInt src)) 33)
  let raw_result_not_sign_extended : (BitVec 32) :=
    (bits_of_int (ash_int (BitVec.toNatInt dst) (BitVec.toInt neg_src)) 32)
  let raw_result ← (( do
    if (((logbit_bits 31 dst) == 1#1) : Bool)
    then
      (pure (loghead_int 32
          (ash_int (← (binary_logext 32 (BitVec.toNatInt dst))) (BitVec.toInt neg_src))))
    else (pure (BitVec.toNatInt raw_result_not_sign_extended)) ) : SailM Int )
  let result : (BitVec 32) := (bits_of_int raw_result 32)
  let (output_rflags, undefined_flags) ← (( do
    let v_164 := src
    if ((eq_bits_nat v_164 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_164 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (Sail.BitVec.extractLsb dst 0 0)
            let pf ← (( do (pf_spec32 result) ) : SailM (BitVec 1) )
            let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
            let sf : (BitVec 1) := (sf_spec32 result)
            let of : Int := 0
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_of
                (_update_rflagsbits_sf
                  (_update_rflagsbits_zf
                    (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf) zf) sf)
                (bits_of_int of 1))
            let undefined_flags : rflagsbits :=
              (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
            (pure (output_rflags, undefined_flags)))
        else
          (do
            let cf ← (( do
              if ((32 ≤b (BitVec.toNatInt src)) : Bool)
              then (pure (Sail.BitVec.extractLsb dst 31 31))
              else (bitslice dst ((BitVec.toNatInt src) -i 1) 1) ) : SailM (BitVec 1) )
            let pf ← (( do (pf_spec32 result) ) : SailM (BitVec 1) )
            let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
            let sf : (BitVec 1) := (sf_spec32 result)
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_sf
                (_update_rflagsbits_zf
                  (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf) zf) sf)
            let undefined_flags : rflagsbits :=
              (_update_rflagsbits_of (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1) 1#1)
            (pure (output_rflags, undefined_flags)))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (result, output_rflags, undefined_flags))

def sar_spec_64 (dst : (BitVec 64)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 64) × (BitVec 32) × (BitVec 32)) := do
  let neg_src : (sbits 65) := (bits_of_int (Neg.neg (BitVec.toNatInt src)) 65)
  let raw_result_not_sign_extended : (BitVec 64) :=
    (bits_of_int (ash_int (BitVec.toNatInt dst) (BitVec.toInt neg_src)) 64)
  let raw_result ← (( do
    if (((logbit_bits 63 dst) == 1#1) : Bool)
    then
      (pure (loghead_int 64
          (ash_int (← (binary_logext 64 (BitVec.toNatInt dst))) (BitVec.toInt neg_src))))
    else (pure (BitVec.toNatInt raw_result_not_sign_extended)) ) : SailM Int )
  let result : (BitVec 64) := (bits_of_int raw_result 64)
  let (output_rflags, undefined_flags) ← (( do
    let v_166 := src
    if ((eq_bits_nat v_166 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_166 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (Sail.BitVec.extractLsb dst 0 0)
            let pf ← (( do (pf_spec64 result) ) : SailM (BitVec 1) )
            let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
            let sf : (BitVec 1) := (sf_spec64 result)
            let of : Int := 0
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_of
                (_update_rflagsbits_sf
                  (_update_rflagsbits_zf
                    (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf) zf) sf)
                (bits_of_int of 1))
            let undefined_flags : rflagsbits :=
              (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
            (pure (output_rflags, undefined_flags)))
        else
          (do
            let cf ← (( do
              if ((64 ≤b (BitVec.toNatInt src)) : Bool)
              then (pure (Sail.BitVec.extractLsb dst 63 63))
              else (bitslice dst ((BitVec.toNatInt src) -i 1) 1) ) : SailM (BitVec 1) )
            let pf ← (( do (pf_spec64 result) ) : SailM (BitVec 1) )
            let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
            let sf : (BitVec 1) := (sf_spec64 result)
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_sf
                (_update_rflagsbits_zf
                  (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf) zf) sf)
            let undefined_flags : rflagsbits :=
              (_update_rflagsbits_of (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1) 1#1)
            (pure (output_rflags, undefined_flags)))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (result, output_rflags, undefined_flags))

/-- Type quantifiers: size : Nat, List.elem size [1, 2, 4, 8] -/
def sar_spec (size : Nat) (dst : (BitVec 64)) (src : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 64) × (BitVec 32) × (BitVec 32)) := do
  match size with
  | 1 =>
    (do
      let (elem0, elem1, elem2) ← (( do (sar_spec_8 (Sail.BitVec.truncate dst 8) src input_rflags)
        ) : SailM ((BitVec 8) × rflagsbits × rflagsbits) )
      (pure ((Sail.BitVec.zeroExtend elem0 64), elem1, elem2)))
  | 2 =>
    (do
      let (elem0, elem1, elem2) ← (( do
        (sar_spec_16 (Sail.BitVec.truncate dst 16) src input_rflags) ) : SailM
        ((BitVec 16) × rflagsbits × rflagsbits) )
      (pure ((Sail.BitVec.zeroExtend elem0 64), elem1, elem2)))
  | 4 =>
    (do
      let (elem0, elem1, elem2) ← (( do
        (sar_spec_32 (Sail.BitVec.truncate dst 32) src input_rflags) ) : SailM
        ((BitVec 32) × rflagsbits × rflagsbits) )
      (pure ((Sail.BitVec.zeroExtend elem0 64), elem1, elem2)))
  | 8 => (sar_spec_64 dst src input_rflags)
  | _ =>
    (pure (0x0000000000000000#64, (Mk_rflagsbits 0x00000000#32), (Mk_rflagsbits 0x00000000#32)))

def shld_spec_16 (dst : (BitVec 16)) (src : (BitVec 16)) (cnt : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 16) × Bool × (BitVec 32) × (BitVec 32)) := do
  let dst_src : (BitVec 32) :=
    ((bits_of_int (ash_left_int (BitVec.toNatInt dst) 16) 32) ||| (Sail.BitVec.zeroExtend src 32))
  let output_dst : (BitVec 16) :=
    (bits_of_int
      (logtail_int 16
        (ash_left_int (BitVec.toNatInt dst_src) (BitVec.toNatInt (Sail.BitVec.zeroExtend cnt 16))))
      16)
  let (output_rflags, undefined_flags) ← (( do
    let v_168 := cnt
    if ((eq_bits_nat v_168 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_168 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (Sail.BitVec.extractLsb dst 15 15)
            let of : Int :=
              if (((logbit_bits 15 dst) == (logbit_bits 15 output_dst)) : Bool)
              then 0
              else 1
            let pf ← (( do (pf_spec16 output_dst) ) : SailM (BitVec 1) )
            let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt output_dst))
            let sf : (BitVec 1) := (sf_spec16 output_dst)
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_sf
                (_update_rflagsbits_zf
                  (_update_rflagsbits_pf
                    (_update_rflagsbits_of (_update_rflagsbits_cf input_rflags cf)
                      (bits_of_int of 1)) pf) zf) sf)
            let undefined_flags : rflagsbits :=
              (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
            (pure (output_rflags, undefined_flags)))
        else
          (do
            if (((BitVec.toNatInt cnt) ≤b 16) : Bool)
            then
              (do
                let cf ← (( do (bitslice dst (16 -i (BitVec.toNatInt cnt)) 1) ) : SailM (BitVec 1)
                  )
                let pf ← (( do (pf_spec16 output_dst) ) : SailM (BitVec 1) )
                let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt output_dst))
                let sf : (BitVec 1) := (sf_spec16 output_dst)
                let output_rflags : rflagsbits :=
                  (_update_rflagsbits_sf
                    (_update_rflagsbits_zf
                      (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf) zf) sf)
                let undefined_flags : rflagsbits :=
                  (_update_rflagsbits_of (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
                    1#1)
                (pure (output_rflags, undefined_flags)))
            else
              (let output_rflags : rflagsbits := input_rflags
              let undefined_flags : rflagsbits :=
                (_update_rflagsbits_cf
                  (_update_rflagsbits_of
                    (_update_rflagsbits_pf
                      (_update_rflagsbits_zf
                        (_update_rflagsbits_sf (_update_rflagsbits_af input_rflags 1#1) 1#1) 1#1)
                      1#1) 1#1) 1#1)
              (pure (output_rflags, undefined_flags))))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (output_dst, ((BitVec.toNatInt cnt) >b 16), output_rflags, undefined_flags))

def shld_spec_32 (dst : (BitVec 32)) (src : (BitVec 32)) (cnt : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 32) × Bool × (BitVec 32) × (BitVec 32)) := do
  let dst_src : (BitVec 64) :=
    ((bits_of_int (ash_left_int (BitVec.toNatInt dst) 32) 64) ||| (Sail.BitVec.zeroExtend src 64))
  let output_dst : (BitVec 32) :=
    (bits_of_int
      (logtail_int 32
        (ash_left_int (BitVec.toNatInt dst_src) (BitVec.toNatInt (Sail.BitVec.zeroExtend cnt 32))))
      32)
  let (output_rflags, undefined_flags) ← (( do
    let v_170 := cnt
    if ((eq_bits_nat v_170 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_170 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (Sail.BitVec.extractLsb dst 31 31)
            let of : Int :=
              if (((logbit_bits 31 dst) == (logbit_bits 31 output_dst)) : Bool)
              then 0
              else 1
            let pf ← (( do (pf_spec32 output_dst) ) : SailM (BitVec 1) )
            let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt output_dst))
            let sf : (BitVec 1) := (sf_spec32 output_dst)
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_sf
                (_update_rflagsbits_zf
                  (_update_rflagsbits_pf
                    (_update_rflagsbits_of (_update_rflagsbits_cf input_rflags cf)
                      (bits_of_int of 1)) pf) zf) sf)
            let undefined_flags : rflagsbits :=
              (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
            (pure (output_rflags, undefined_flags)))
        else
          (do
            if (((BitVec.toNatInt cnt) ≤b 32) : Bool)
            then
              (do
                let cf ← (( do (bitslice dst (32 -i (BitVec.toNatInt cnt)) 1) ) : SailM (BitVec 1)
                  )
                let pf ← (( do (pf_spec32 output_dst) ) : SailM (BitVec 1) )
                let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt output_dst))
                let sf : (BitVec 1) := (sf_spec32 output_dst)
                let output_rflags : rflagsbits :=
                  (_update_rflagsbits_sf
                    (_update_rflagsbits_zf
                      (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf) zf) sf)
                let undefined_flags : rflagsbits :=
                  (_update_rflagsbits_of (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
                    1#1)
                (pure (output_rflags, undefined_flags)))
            else
              (let output_rflags : rflagsbits := input_rflags
              let undefined_flags : rflagsbits :=
                (_update_rflagsbits_cf
                  (_update_rflagsbits_of
                    (_update_rflagsbits_pf
                      (_update_rflagsbits_zf
                        (_update_rflagsbits_sf (_update_rflagsbits_af input_rflags 1#1) 1#1) 1#1)
                      1#1) 1#1) 1#1)
              (pure (output_rflags, undefined_flags))))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (output_dst, ((BitVec.toNatInt cnt) >b 32), output_rflags, undefined_flags))

def shld_spec_64 (dst : (BitVec 64)) (src : (BitVec 64)) (cnt : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 64) × Bool × (BitVec 32) × (BitVec 32)) := do
  let dst_src : (BitVec 128) :=
    ((bits_of_int (ash_left_int (BitVec.toNatInt dst) 64) 128) ||| (Sail.BitVec.zeroExtend src 128))
  let output_dst : (BitVec 64) :=
    (bits_of_int
      (logtail_int 64
        (ash_left_int (BitVec.toNatInt dst_src) (BitVec.toNatInt (Sail.BitVec.zeroExtend cnt 64))))
      64)
  let (output_rflags, undefined_flags) ← (( do
    let v_172 := cnt
    if ((eq_bits_nat v_172 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_172 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (Sail.BitVec.extractLsb dst 63 63)
            let of : Int :=
              if (((logbit_bits 63 dst) == (logbit_bits 63 output_dst)) : Bool)
              then 0
              else 1
            let pf ← (( do (pf_spec64 output_dst) ) : SailM (BitVec 1) )
            let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt output_dst))
            let sf : (BitVec 1) := (sf_spec64 output_dst)
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_sf
                (_update_rflagsbits_zf
                  (_update_rflagsbits_pf
                    (_update_rflagsbits_of (_update_rflagsbits_cf input_rflags cf)
                      (bits_of_int of 1)) pf) zf) sf)
            let undefined_flags : rflagsbits :=
              (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
            (pure (output_rflags, undefined_flags)))
        else
          (do
            if (((BitVec.toNatInt cnt) ≤b 64) : Bool)
            then
              (do
                let cf ← (( do (bitslice dst (64 -i (BitVec.toNatInt cnt)) 1) ) : SailM (BitVec 1)
                  )
                let pf ← (( do (pf_spec64 output_dst) ) : SailM (BitVec 1) )
                let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt output_dst))
                let sf : (BitVec 1) := (sf_spec64 output_dst)
                let output_rflags : rflagsbits :=
                  (_update_rflagsbits_sf
                    (_update_rflagsbits_zf
                      (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf) zf) sf)
                let undefined_flags : rflagsbits :=
                  (_update_rflagsbits_of (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
                    1#1)
                (pure (output_rflags, undefined_flags)))
            else
              (let output_rflags : rflagsbits := input_rflags
              let undefined_flags : rflagsbits :=
                (_update_rflagsbits_cf
                  (_update_rflagsbits_of
                    (_update_rflagsbits_pf
                      (_update_rflagsbits_zf
                        (_update_rflagsbits_sf (_update_rflagsbits_af input_rflags 1#1) 1#1) 1#1)
                      1#1) 1#1) 1#1)
              (pure (output_rflags, undefined_flags))))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (output_dst, ((BitVec.toNatInt cnt) >b 64), output_rflags, undefined_flags))

/-- Type quantifiers: size : Nat, List.elem size [2, 4, 8] -/
def shld_spec (size : Nat) (dst : (BitVec 64)) (src : (BitVec 64)) (cnt : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 64) × Bool × (BitVec 32) × (BitVec 32)) := do
  match size with
  | 2 =>
    (do
      let (elem0, elem1, elem2, elem3) ← (( do
        (shld_spec_16 (Sail.BitVec.truncate dst 16) (Sail.BitVec.truncate src 16) cnt input_rflags)
        ) : SailM ((BitVec 16) × Bool × rflagsbits × rflagsbits) )
      (pure ((Sail.BitVec.zeroExtend elem0 64), elem1, elem2, elem3)))
  | 4 =>
    (do
      let (elem0, elem1, elem2, elem3) ← (( do
        (shld_spec_32 (Sail.BitVec.truncate dst 32) (Sail.BitVec.truncate src 32) cnt input_rflags)
        ) : SailM ((BitVec 32) × Bool × rflagsbits × rflagsbits) )
      (pure ((Sail.BitVec.zeroExtend elem0 64), elem1, elem2, elem3)))
  | 8 => (shld_spec_64 dst src cnt input_rflags)
  | _ =>
    (pure (0x0000000000000000#64, false, (Mk_rflagsbits 0x00000000#32), (Mk_rflagsbits 0x00000000#32)))

def shrd_spec_16 (dst : (BitVec 16)) (src : (BitVec 16)) (cnt : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 16) × Bool × (BitVec 32) × (BitVec 32)) := do
  let src_dst : (BitVec 32) :=
    ((bits_of_int (ash_left_int (BitVec.toNatInt src) 16) 32) ||| (Sail.BitVec.zeroExtend dst 32))
  let neg_cnt : (sbits 17) := (bits_of_int (Neg.neg (BitVec.toNatInt cnt)) 17)
  let output_dst : (BitVec 16) :=
    (bits_of_int (ash_int (BitVec.toNatInt src_dst) (BitVec.toInt neg_cnt)) 16)
  let (output_rflags, undefined_flags) ← (( do
    let v_174 := cnt
    if ((eq_bits_nat v_174 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_174 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (Sail.BitVec.extractLsb dst 0 0)
            let of : Int :=
              if (((logbit_bits 15 dst) == (logbit_bits 15 output_dst)) : Bool)
              then 0
              else 1
            let pf ← (( do (pf_spec16 output_dst) ) : SailM (BitVec 1) )
            let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt output_dst))
            let sf : (BitVec 1) := (sf_spec16 output_dst)
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_sf
                (_update_rflagsbits_zf
                  (_update_rflagsbits_pf
                    (_update_rflagsbits_of (_update_rflagsbits_cf input_rflags cf)
                      (bits_of_int of 1)) pf) zf) sf)
            let undefined_flags : rflagsbits :=
              (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
            (pure (output_rflags, undefined_flags)))
        else
          (do
            if (((BitVec.toNatInt cnt) ≤b 16) : Bool)
            then
              (do
                let cf ← (( do (bitslice dst ((BitVec.toNatInt cnt) -i 1) 1) ) : SailM (BitVec 1)
                  )
                let pf ← (( do (pf_spec16 output_dst) ) : SailM (BitVec 1) )
                let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt output_dst))
                let sf : (BitVec 1) := (sf_spec16 output_dst)
                let output_rflags : rflagsbits :=
                  (_update_rflagsbits_sf
                    (_update_rflagsbits_zf
                      (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf) zf) sf)
                let undefined_flags : rflagsbits :=
                  (_update_rflagsbits_of (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
                    1#1)
                (pure (output_rflags, undefined_flags)))
            else
              (let output_rflags : rflagsbits := input_rflags
              let undefined_flags : rflagsbits :=
                (_update_rflagsbits_cf
                  (_update_rflagsbits_of
                    (_update_rflagsbits_pf
                      (_update_rflagsbits_zf
                        (_update_rflagsbits_sf (_update_rflagsbits_af input_rflags 1#1) 1#1) 1#1)
                      1#1) 1#1) 1#1)
              (pure (output_rflags, undefined_flags))))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (output_dst, ((BitVec.toNatInt cnt) >b 16), output_rflags, undefined_flags))

def shrd_spec_32 (dst : (BitVec 32)) (src : (BitVec 32)) (cnt : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 32) × Bool × (BitVec 32) × (BitVec 32)) := do
  let src_dst : (BitVec 64) :=
    ((bits_of_int (ash_left_int (BitVec.toNatInt src) 32) 64) ||| (Sail.BitVec.zeroExtend dst 64))
  let neg_cnt : (sbits 33) := (bits_of_int (Neg.neg (BitVec.toNatInt cnt)) 33)
  let output_dst : (BitVec 32) :=
    (bits_of_int (ash_int (BitVec.toNatInt src_dst) (BitVec.toInt neg_cnt)) 32)
  let (output_rflags, undefined_flags) ← (( do
    let v_176 := cnt
    if ((eq_bits_nat v_176 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_176 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (Sail.BitVec.extractLsb dst 0 0)
            let of : Int :=
              if (((logbit_bits 31 dst) == (logbit_bits 31 output_dst)) : Bool)
              then 0
              else 1
            let pf ← (( do (pf_spec32 output_dst) ) : SailM (BitVec 1) )
            let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt output_dst))
            let sf : (BitVec 1) := (sf_spec32 output_dst)
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_sf
                (_update_rflagsbits_zf
                  (_update_rflagsbits_pf
                    (_update_rflagsbits_of (_update_rflagsbits_cf input_rflags cf)
                      (bits_of_int of 1)) pf) zf) sf)
            let undefined_flags : rflagsbits :=
              (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
            (pure (output_rflags, undefined_flags)))
        else
          (do
            if (((BitVec.toNatInt cnt) ≤b 32) : Bool)
            then
              (do
                let cf ← (( do (bitslice dst ((BitVec.toNatInt cnt) -i 1) 1) ) : SailM (BitVec 1)
                  )
                let pf ← (( do (pf_spec32 output_dst) ) : SailM (BitVec 1) )
                let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt output_dst))
                let sf : (BitVec 1) := (sf_spec32 output_dst)
                let output_rflags : rflagsbits :=
                  (_update_rflagsbits_sf
                    (_update_rflagsbits_zf
                      (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf) zf) sf)
                let undefined_flags : rflagsbits :=
                  (_update_rflagsbits_of (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
                    1#1)
                (pure (output_rflags, undefined_flags)))
            else
              (let output_rflags : rflagsbits := input_rflags
              let undefined_flags : rflagsbits :=
                (_update_rflagsbits_cf
                  (_update_rflagsbits_of
                    (_update_rflagsbits_pf
                      (_update_rflagsbits_zf
                        (_update_rflagsbits_sf (_update_rflagsbits_af input_rflags 1#1) 1#1) 1#1)
                      1#1) 1#1) 1#1)
              (pure (output_rflags, undefined_flags))))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (output_dst, ((BitVec.toNatInt cnt) >b 32), output_rflags, undefined_flags))

def shrd_spec_64 (dst : (BitVec 64)) (src : (BitVec 64)) (cnt : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 64) × Bool × (BitVec 32) × (BitVec 32)) := do
  let src_dst : (BitVec 128) :=
    ((bits_of_int (ash_left_int (BitVec.toNatInt src) 64) 128) ||| (Sail.BitVec.zeroExtend dst 128))
  let neg_cnt : (sbits 65) := (bits_of_int (Neg.neg (BitVec.toNatInt cnt)) 65)
  let output_dst : (BitVec 64) :=
    (bits_of_int (ash_int (BitVec.toNatInt src_dst) (BitVec.toInt neg_cnt)) 64)
  let (output_rflags, undefined_flags) ← (( do
    let v_178 := cnt
    if ((eq_bits_nat v_178 0) : Bool)
    then (pure (input_rflags, (Mk_rflagsbits 0x00000000#32)))
    else
      (do
        if ((eq_bits_nat v_178 1) : Bool)
        then
          (do
            let cf : (BitVec 1) := (Sail.BitVec.extractLsb dst 0 0)
            let of : Int :=
              if (((logbit_bits 63 dst) == (logbit_bits 63 output_dst)) : Bool)
              then 0
              else 1
            let pf ← (( do (pf_spec64 output_dst) ) : SailM (BitVec 1) )
            let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt output_dst))
            let sf : (BitVec 1) := (sf_spec64 output_dst)
            let output_rflags : rflagsbits :=
              (_update_rflagsbits_sf
                (_update_rflagsbits_zf
                  (_update_rflagsbits_pf
                    (_update_rflagsbits_of (_update_rflagsbits_cf input_rflags cf)
                      (bits_of_int of 1)) pf) zf) sf)
            let undefined_flags : rflagsbits :=
              (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
            (pure (output_rflags, undefined_flags)))
        else
          (do
            if (((BitVec.toNatInt cnt) ≤b 64) : Bool)
            then
              (do
                let cf ← (( do (bitslice dst ((BitVec.toNatInt cnt) -i 1) 1) ) : SailM (BitVec 1)
                  )
                let pf ← (( do (pf_spec64 output_dst) ) : SailM (BitVec 1) )
                let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt output_dst))
                let sf : (BitVec 1) := (sf_spec64 output_dst)
                let output_rflags : rflagsbits :=
                  (_update_rflagsbits_sf
                    (_update_rflagsbits_zf
                      (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf) zf) sf)
                let undefined_flags : rflagsbits :=
                  (_update_rflagsbits_of (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
                    1#1)
                (pure (output_rflags, undefined_flags)))
            else
              (let output_rflags : rflagsbits := input_rflags
              let undefined_flags : rflagsbits :=
                (_update_rflagsbits_cf
                  (_update_rflagsbits_of
                    (_update_rflagsbits_pf
                      (_update_rflagsbits_zf
                        (_update_rflagsbits_sf (_update_rflagsbits_af input_rflags 1#1) 1#1) 1#1)
                      1#1) 1#1) 1#1)
              (pure (output_rflags, undefined_flags))))) ) : SailM (rflagsbits × rflagsbits) )
  (pure (output_dst, ((BitVec.toNatInt cnt) >b 64), output_rflags, undefined_flags))

/-- Type quantifiers: size : Nat, List.elem size [2, 4, 8] -/
def shrd_spec (size : Nat) (dst : (BitVec 64)) (src : (BitVec 64)) (cnt : (BitVec 6)) (input_rflags : (BitVec 32)) : SailM ((BitVec 64) × Bool × (BitVec 32) × (BitVec 32)) := do
  match size with
  | 2 =>
    (do
      let (elem0, elem1, elem2, elem3) ← (( do
        (shrd_spec_16 (Sail.BitVec.truncate dst 16) (Sail.BitVec.truncate src 16) cnt input_rflags)
        ) : SailM ((BitVec 16) × Bool × rflagsbits × rflagsbits) )
      (pure ((Sail.BitVec.zeroExtend elem0 64), elem1, elem2, elem3)))
  | 4 =>
    (do
      let (elem0, elem1, elem2, elem3) ← (( do
        (shrd_spec_32 (Sail.BitVec.truncate dst 32) (Sail.BitVec.truncate src 32) cnt input_rflags)
        ) : SailM ((BitVec 32) × Bool × rflagsbits × rflagsbits) )
      (pure ((Sail.BitVec.zeroExtend elem0 64), elem1, elem2, elem3)))
  | 8 => (shrd_spec_64 dst src cnt input_rflags)
  | _ =>
    (pure (0x0000000000000000#64, false, (Mk_rflagsbits 0x00000000#32), (Mk_rflagsbits 0x00000000#32)))

def shlx_spec_32 (src : (BitVec 32)) (cnt : (BitVec 6)) : (BitVec 32) :=
  let raw_result : Int := (ash_left_int (BitVec.toNatInt src) (BitVec.toNatInt cnt))
  (bits_of_int raw_result 32)

def shlx_spec_64 (src : (BitVec 64)) (cnt : (BitVec 6)) : (BitVec 64) :=
  let raw_result : Int := (ash_left_int (BitVec.toNatInt src) (BitVec.toNatInt cnt))
  (bits_of_int raw_result 64)

/-- Type quantifiers: size : Nat, List.elem size [4, 8] -/
def shlx_spec (size : Nat) (src : (BitVec 64)) (cnt : (BitVec 6)) : (BitVec 64) :=
  (match size with
  | 4 => (Sail.BitVec.zeroExtend (shlx_spec_32 (Sail.BitVec.truncate src 32) cnt) 64)
  | 8 => (shlx_spec_64 src cnt)
  | _ => 0x0000000000000000#64 : (BitVec 64))

def shrx_spec_32 (src : (BitVec 32)) (cnt : (BitVec 6)) : (BitVec 32) :=
  let neg_cnt : (sbits 33) := (bits_of_int (Neg.neg (BitVec.toNatInt cnt)) 33)
  (bits_of_int (ash_int (BitVec.toNatInt src) (BitVec.toInt neg_cnt)) 32)

def shrx_spec_64 (src : (BitVec 64)) (cnt : (BitVec 6)) : (BitVec 64) :=
  let neg_cnt : (sbits 65) := (bits_of_int (Neg.neg (BitVec.toNatInt cnt)) 65)
  (bits_of_int (ash_int (BitVec.toNatInt src) (BitVec.toInt neg_cnt)) 64)

/-- Type quantifiers: size : Nat, List.elem size [4, 8] -/
def shrx_spec (size : Nat) (src : (BitVec 64)) (cnt : (BitVec 6)) : (BitVec 64) :=
  (match size with
  | 4 => (Sail.BitVec.zeroExtend (shrx_spec_32 (Sail.BitVec.truncate src 32) cnt) 64)
  | 8 => (shrx_spec_64 src cnt)
  | _ => 0x0000000000000000#64 : (BitVec 64))

def sarx_spec_32 (src : (BitVec 32)) (cnt : (BitVec 6)) : SailM (BitVec 32) := do
  let neg_cnt : (sbits 33) := (bits_of_int (Neg.neg (BitVec.toNatInt cnt)) 33)
  let raw_result ← (( do
    if (((logbit_bits 31 src) == 1#1) : Bool)
    then
      (pure (loghead_int 32
          (ash_int (← (binary_logext 32 (BitVec.toNatInt src))) (BitVec.toInt neg_cnt))))
    else
      (pure (BitVec.toNatInt (bits_of_int (ash_int (BitVec.toNatInt src) (BitVec.toInt neg_cnt)) 32)))
    ) : SailM Int )
  (pure (bits_of_int raw_result 32))

def sarx_spec_64 (src : (BitVec 64)) (cnt : (BitVec 6)) : SailM (BitVec 64) := do
  let neg_cnt : (sbits 65) := (bits_of_int (Neg.neg (BitVec.toNatInt cnt)) 65)
  let raw_result ← (( do
    if (((logbit_bits 63 src) == 1#1) : Bool)
    then
      (pure (loghead_int 64
          (ash_int (← (binary_logext 64 (BitVec.toNatInt src))) (BitVec.toInt neg_cnt))))
    else
      (pure (BitVec.toNatInt (bits_of_int (ash_int (BitVec.toNatInt src) (BitVec.toInt neg_cnt)) 64)))
    ) : SailM Int )
  (pure (bits_of_int raw_result 64))

/-- Type quantifiers: size : Nat, List.elem size [4, 8] -/
def sarx_spec (size : Nat) (src : (BitVec 64)) (cnt : (BitVec 6)) : SailM (BitVec 64) := do
  match size with
  | 4 => (pure (Sail.BitVec.zeroExtend (← (sarx_spec_32 (Sail.BitVec.truncate src 32) cnt)) 64))
  | 8 => (sarx_spec_64 src cnt)
  | _ => (pure 0x0000000000000000#64)

