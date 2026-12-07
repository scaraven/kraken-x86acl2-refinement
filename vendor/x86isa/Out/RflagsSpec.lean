import Out.Flow
import Out.Prelude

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

/-- Type quantifiers: raw_result : Nat, result_nbits : Nat, 0 ≤ result_nbits, 0 ≤ raw_result -/
def general_cf_spec_fn (result_nbits : Nat) (raw_result : Nat) : SailM (BitVec 1) := do
  (pure (bool_to_bits (! (← (unsigned_byte_p_int result_nbits raw_result)))))

def cf_spec8 (raw_result : (BitVec 9)) : SailM (BitVec 1) := do
  (pure (bool_to_bits (! (← (unsigned_byte_p_int 8 (BitVec.toNatInt raw_result))))))

def cf_spec16 (raw_result : (BitVec 17)) : SailM (BitVec 1) := do
  (pure (bool_to_bits (! (← (unsigned_byte_p_int 16 (BitVec.toNatInt raw_result))))))

def cf_spec32 (raw_result : (BitVec 33)) : SailM (BitVec 1) := do
  (pure (bool_to_bits (! (← (unsigned_byte_p_int 32 (BitVec.toNatInt raw_result))))))

def cf_spec64 (raw_result : (BitVec 65)) : SailM (BitVec 1) := do
  (pure (bool_to_bits (! (← (unsigned_byte_p_int 64 (BitVec.toNatInt raw_result))))))

/-- Type quantifiers: signed_raw_result : Int, result_nbits : Nat, 0 ≤ result_nbits -/
def general_of_spec_fn (result_nbits : Nat) (signed_raw_result : Int) : SailM (BitVec 1) := do
  (pure (bool_to_bits (! (← (signed_byte_p_int result_nbits signed_raw_result)))))

def of_spec8 (signed_raw_result : (BitVec 9)) : SailM (BitVec 1) := do
  (pure (bool_to_bits (! (← (signed_byte_p_int 8 (BitVec.toInt signed_raw_result))))))

def of_spec16 (signed_raw_result : (BitVec 17)) : SailM (BitVec 1) := do
  (pure (bool_to_bits (! (← (signed_byte_p_int 16 (BitVec.toInt signed_raw_result))))))

def of_spec32 (signed_raw_result : (BitVec 33)) : SailM (BitVec 1) := do
  (pure (bool_to_bits (! (← (signed_byte_p_int 32 (BitVec.toInt signed_raw_result))))))

def of_spec64 (signed_raw_result : (BitVec 65)) : SailM (BitVec 1) := do
  (pure (bool_to_bits (! (← (signed_byte_p_int 64 (BitVec.toInt signed_raw_result))))))

/-- Type quantifiers: result : Nat, 0 ≤ result -/
def zf_spec (result : Nat) : (BitVec 1) :=
  if ((result == 0) : Bool)
  then 1#1
  else 0#1

/-- Type quantifiers: fuel : Int -/
def bitcount8_fuel (fuel : Int) (x : (BitVec 8)) : SailM Nat := do
  if ((fuel ≤b 0) : Bool)
  then (x86_model_error "recursion fuel exhausted in bitcount8")
  else
    (do
      if ((eq_bits_nat x 0) : Bool)
      then (pure 0)
      else
        (nat_of_int
          ((BitVec.toNatInt (loghead_bits 1 x)) +i (← (check_range 0 8
                (← (bitcount8_fuel (fuel -i 1) (bits_of_int (logtail_int 1 (BitVec.toNatInt x)) 8))))))))
termination_by (let (fuel, _) := (fuel, x)
fuel).toNat

def bitcount8 (x : (BitVec 8)) : SailM Nat := do
  (bitcount8_fuel 1024 x)

def pf_spec8 (result : (BitVec 8)) : SailM (BitVec 1) := do
  (pure (bool_to_bits (! (← (logbitp_int 0 (logcount_int (BitVec.toNatInt result)))))))

def pf_spec16 (result : (BitVec 16)) : SailM (BitVec 1) := do
  (pure (bool_to_bits
      (! (← (logbitp_int 0 (logcount_int (BitVec.toNatInt (loghead_bits 8 result))))))))

def pf_spec32 (result : (BitVec 32)) : SailM (BitVec 1) := do
  (pure (bool_to_bits
      (! (← (logbitp_int 0 (logcount_int (BitVec.toNatInt (loghead_bits 8 result))))))))

def pf_spec64 (result : (BitVec 64)) : SailM (BitVec 1) := do
  (pure (bool_to_bits
      (! (← (logbitp_int 0 (logcount_int (BitVec.toNatInt (loghead_bits 8 result))))))))

/-- Type quantifiers: result : Nat, result_nbits : Nat, List.elem result_nbits [8, 16, 32, 64], 0
  ≤ result -/
def general_pf_spec_fn (result_nbits : Nat) (result : Nat) : SailM (BitVec 1) := do
  (pure (bool_to_bits (! (← (logbitp_int 0 (logcount_int (loghead_int 8 result)))))))

def sf_spec8 (result : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb result 7 7)

def sf_spec16 (result : (BitVec 16)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb result 15 15)

def sf_spec32 (result : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb result 31 31)

def sf_spec64 (result : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb result 63 63)

/-- Type quantifiers: result : Nat, result_nbits : Nat, List.elem result_nbits [8, 16, 32, 64], 0
  ≤ result -/
def general_sf_spec_fn (result_nbits : Nat) (result : Nat) : (BitVec 1) :=
  (get_slice_int 1 result (result_nbits -i 1))

def add_af_spec8 (dst : (BitVec 8)) (src : (BitVec 8)) : (BitVec 1) :=
  let dst_3_0 : (BitVec 4) := (Sail.BitVec.extractLsb dst 3 0)
  let src_3_0 : (BitVec 4) := (Sail.BitVec.extractLsb src 3 0)
  let add : (BitVec 5) := (bits_of_int ((BitVec.toNatInt dst_3_0) +i (BitVec.toNatInt src_3_0)) 5)
  (bool_to_bits (15 <b (BitVec.toNatInt add)))

def add_af_spec16 (dst : (BitVec 16)) (src : (BitVec 16)) : (BitVec 1) :=
  let dst_3_0 : (BitVec 4) := (Sail.BitVec.extractLsb dst 3 0)
  let src_3_0 : (BitVec 4) := (Sail.BitVec.extractLsb src 3 0)
  let add : (BitVec 5) := (bits_of_int ((BitVec.toNatInt dst_3_0) +i (BitVec.toNatInt src_3_0)) 5)
  (bool_to_bits (15 <b (BitVec.toNatInt add)))

def add_af_spec32 (dst : (BitVec 32)) (src : (BitVec 32)) : (BitVec 1) :=
  let dst_3_0 : (BitVec 4) := (Sail.BitVec.extractLsb dst 3 0)
  let src_3_0 : (BitVec 4) := (Sail.BitVec.extractLsb src 3 0)
  let add : (BitVec 5) := (bits_of_int ((BitVec.toNatInt dst_3_0) +i (BitVec.toNatInt src_3_0)) 5)
  (bool_to_bits (15 <b (BitVec.toNatInt add)))

def add_af_spec64 (dst : (BitVec 64)) (src : (BitVec 64)) : (BitVec 1) :=
  let dst_3_0 : (BitVec 4) := (Sail.BitVec.extractLsb dst 3 0)
  let src_3_0 : (BitVec 4) := (Sail.BitVec.extractLsb src 3 0)
  let add : (BitVec 5) := (bits_of_int ((BitVec.toNatInt dst_3_0) +i (BitVec.toNatInt src_3_0)) 5)
  (bool_to_bits (15 <b (BitVec.toNatInt add)))

def sub_af_spec8 (dst : (BitVec 8)) (src : (BitVec 8)) : (BitVec 1) :=
  let dst_3_0 : (BitVec 4) := (Sail.BitVec.extractLsb dst 3 0)
  let src_3_0 : (BitVec 4) := (Sail.BitVec.extractLsb src 3 0)
  let sub : (sbits 5) := (bits_of_int ((BitVec.toNatInt dst_3_0) -i (BitVec.toNatInt src_3_0)) 5)
  (bool_to_bits ((BitVec.toInt sub) <b 0))

def sub_af_spec16 (dst : (BitVec 16)) (src : (BitVec 16)) : (BitVec 1) :=
  let dst_3_0 : (BitVec 4) := (Sail.BitVec.extractLsb dst 3 0)
  let src_3_0 : (BitVec 4) := (Sail.BitVec.extractLsb src 3 0)
  let sub : (sbits 5) := (bits_of_int ((BitVec.toNatInt dst_3_0) -i (BitVec.toNatInt src_3_0)) 5)
  (bool_to_bits ((BitVec.toInt sub) <b 0))

def sub_af_spec32 (dst : (BitVec 32)) (src : (BitVec 32)) : (BitVec 1) :=
  let dst_3_0 : (BitVec 4) := (Sail.BitVec.extractLsb dst 3 0)
  let src_3_0 : (BitVec 4) := (Sail.BitVec.extractLsb src 3 0)
  let sub : (sbits 5) := (bits_of_int ((BitVec.toNatInt dst_3_0) -i (BitVec.toNatInt src_3_0)) 5)
  (bool_to_bits ((BitVec.toInt sub) <b 0))

def sub_af_spec64 (dst : (BitVec 64)) (src : (BitVec 64)) : (BitVec 1) :=
  let dst_3_0 : (BitVec 4) := (Sail.BitVec.extractLsb dst 3 0)
  let src_3_0 : (BitVec 4) := (Sail.BitVec.extractLsb src 3 0)
  let sub : (sbits 5) := (bits_of_int ((BitVec.toNatInt dst_3_0) -i (BitVec.toNatInt src_3_0)) 5)
  (bool_to_bits ((BitVec.toInt sub) <b 0))

def adc_af_spec8 (dst : (BitVec 8)) (src : (BitVec 8)) (cf : (BitVec 1)) : (BitVec 1) :=
  let dst_3_0 : (BitVec 4) := (Sail.BitVec.extractLsb dst 3 0)
  let src_3_0 : (BitVec 4) := (Sail.BitVec.extractLsb src 3 0)
  let adc : (BitVec 6) :=
    (bits_of_int ((BitVec.toNatInt dst_3_0) +i ((BitVec.toNatInt src_3_0) +i (BitVec.toNatInt cf)))
      6)
  (bool_to_bits (15 <b (BitVec.toNatInt adc)))

def adc_af_spec16 (dst : (BitVec 16)) (src : (BitVec 16)) (cf : (BitVec 1)) : (BitVec 1) :=
  let dst_3_0 : (BitVec 4) := (Sail.BitVec.extractLsb dst 3 0)
  let src_3_0 : (BitVec 4) := (Sail.BitVec.extractLsb src 3 0)
  let adc : (BitVec 6) :=
    (bits_of_int ((BitVec.toNatInt dst_3_0) +i ((BitVec.toNatInt src_3_0) +i (BitVec.toNatInt cf)))
      6)
  (bool_to_bits (15 <b (BitVec.toNatInt adc)))

def adc_af_spec32 (dst : (BitVec 32)) (src : (BitVec 32)) (cf : (BitVec 1)) : (BitVec 1) :=
  let dst_3_0 : (BitVec 4) := (Sail.BitVec.extractLsb dst 3 0)
  let src_3_0 : (BitVec 4) := (Sail.BitVec.extractLsb src 3 0)
  let adc : (BitVec 6) :=
    (bits_of_int ((BitVec.toNatInt dst_3_0) +i ((BitVec.toNatInt src_3_0) +i (BitVec.toNatInt cf)))
      6)
  (bool_to_bits (15 <b (BitVec.toNatInt adc)))

def adc_af_spec64 (dst : (BitVec 64)) (src : (BitVec 64)) (cf : (BitVec 1)) : (BitVec 1) :=
  let dst_3_0 : (BitVec 4) := (Sail.BitVec.extractLsb dst 3 0)
  let src_3_0 : (BitVec 4) := (Sail.BitVec.extractLsb src 3 0)
  let adc : (BitVec 6) :=
    (bits_of_int ((BitVec.toNatInt dst_3_0) +i ((BitVec.toNatInt src_3_0) +i (BitVec.toNatInt cf)))
      6)
  (bool_to_bits (15 <b (BitVec.toNatInt adc)))

def sbb_af_spec8 (dst : (BitVec 8)) (src : (BitVec 8)) (cf : (BitVec 1)) : (BitVec 1) :=
  let dst_3_0 : (BitVec 4) := (Sail.BitVec.extractLsb dst 3 0)
  let src_3_0 : (BitVec 4) := (Sail.BitVec.extractLsb src 3 0)
  let sbb : (BitVec 6) :=
    (bits_of_int
      (logand_int 63
        ((BitVec.toNatInt dst_3_0) -i ((BitVec.toNatInt src_3_0) +i (BitVec.toNatInt
              (Sail.BitVec.zeroExtend cf 4))))) 6)
  (bool_to_bits ((BitVec.toNatInt sbb) >b 15))

def sbb_af_spec16 (dst : (BitVec 16)) (src : (BitVec 16)) (cf : (BitVec 1)) : (BitVec 1) :=
  let dst_3_0 : (BitVec 4) := (Sail.BitVec.extractLsb dst 3 0)
  let src_3_0 : (BitVec 4) := (Sail.BitVec.extractLsb src 3 0)
  let sbb : (BitVec 6) :=
    (bits_of_int
      (logand_int 63
        ((BitVec.toNatInt dst_3_0) -i ((BitVec.toNatInt src_3_0) +i (BitVec.toNatInt
              (Sail.BitVec.zeroExtend cf 4))))) 6)
  (bool_to_bits ((BitVec.toNatInt sbb) >b 15))

def sbb_af_spec32 (dst : (BitVec 32)) (src : (BitVec 32)) (cf : (BitVec 1)) : (BitVec 1) :=
  let dst_3_0 : (BitVec 4) := (Sail.BitVec.extractLsb dst 3 0)
  let src_3_0 : (BitVec 4) := (Sail.BitVec.extractLsb src 3 0)
  let sbb : (BitVec 6) :=
    (bits_of_int
      (logand_int 63
        ((BitVec.toNatInt dst_3_0) -i ((BitVec.toNatInt src_3_0) +i (BitVec.toNatInt
              (Sail.BitVec.zeroExtend cf 4))))) 6)
  (bool_to_bits ((BitVec.toNatInt sbb) >b 15))

def sbb_af_spec64 (dst : (BitVec 64)) (src : (BitVec 64)) (cf : (BitVec 1)) : (BitVec 1) :=
  let dst_3_0 : (BitVec 4) := (Sail.BitVec.extractLsb dst 3 0)
  let src_3_0 : (BitVec 4) := (Sail.BitVec.extractLsb src 3 0)
  let sbb : (BitVec 6) :=
    (bits_of_int
      (logand_int 63
        ((BitVec.toNatInt dst_3_0) -i ((BitVec.toNatInt src_3_0) +i (BitVec.toNatInt
              (Sail.BitVec.zeroExtend cf 4))))) 6)
  (bool_to_bits ((BitVec.toNatInt sbb) >b 15))

