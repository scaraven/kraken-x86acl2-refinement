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

def gpr_xor_spec_1 (dst : (BitVec 8)) (src : (BitVec 8)) (input_rflags : (BitVec 32)) : SailM ((BitVec 8) × (BitVec 32) × (BitVec 32)) := do
  let result : (BitVec 8) := (Sail.BitVec.extractLsb (logxor dst src) 7 0)
  let cf : Int := 0
  let pf ← (( do (pf_spec8 result) ) : SailM (BitVec 1) )
  let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
  let sf : (BitVec 1) := (sf_spec8 result)
  let of : Int := 0
  let output_rflags : rflagsbits :=
    (_update_rflagsbits_of
      (_update_rflagsbits_sf
        (_update_rflagsbits_zf
          (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags (bits_of_int cf 1)) pf) zf) sf)
      (bits_of_int of 1))
  let undefined_flags : rflagsbits := (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
  (pure (result, output_rflags, undefined_flags))

def gpr_xor_spec_2 (dst : (BitVec 16)) (src : (BitVec 16)) (input_rflags : (BitVec 32)) : SailM ((BitVec 16) × (BitVec 32) × (BitVec 32)) := do
  let result : (BitVec 16) := (Sail.BitVec.extractLsb (logxor dst src) 15 0)
  let cf : Int := 0
  let pf ← (( do (pf_spec16 result) ) : SailM (BitVec 1) )
  let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
  let sf : (BitVec 1) := (sf_spec16 result)
  let of : Int := 0
  let output_rflags : rflagsbits :=
    (_update_rflagsbits_of
      (_update_rflagsbits_sf
        (_update_rflagsbits_zf
          (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags (bits_of_int cf 1)) pf) zf) sf)
      (bits_of_int of 1))
  let undefined_flags : rflagsbits := (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
  (pure (result, output_rflags, undefined_flags))

def gpr_xor_spec_4 (dst : (BitVec 32)) (src : (BitVec 32)) (input_rflags : (BitVec 32)) : SailM ((BitVec 32) × (BitVec 32) × (BitVec 32)) := do
  let result : (BitVec 32) := (Sail.BitVec.extractLsb (logxor dst src) 31 0)
  let cf : Int := 0
  let pf ← (( do (pf_spec32 result) ) : SailM (BitVec 1) )
  let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
  let sf : (BitVec 1) := (sf_spec32 result)
  let of : Int := 0
  let output_rflags : rflagsbits :=
    (_update_rflagsbits_of
      (_update_rflagsbits_sf
        (_update_rflagsbits_zf
          (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags (bits_of_int cf 1)) pf) zf) sf)
      (bits_of_int of 1))
  let undefined_flags : rflagsbits := (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
  (pure (result, output_rflags, undefined_flags))

def gpr_xor_spec_8 (dst : (BitVec 64)) (src : (BitVec 64)) (input_rflags : (BitVec 32)) : SailM ((BitVec 64) × (BitVec 32) × (BitVec 32)) := do
  let result : (BitVec 64) := (Sail.BitVec.extractLsb (logxor dst src) 63 0)
  let cf : Int := 0
  let pf ← (( do (pf_spec64 result) ) : SailM (BitVec 1) )
  let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
  let sf : (BitVec 1) := (sf_spec64 result)
  let of : Int := 0
  let output_rflags : rflagsbits :=
    (_update_rflagsbits_of
      (_update_rflagsbits_sf
        (_update_rflagsbits_zf
          (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags (bits_of_int cf 1)) pf) zf) sf)
      (bits_of_int of 1))
  let undefined_flags : rflagsbits := (_update_rflagsbits_af (Mk_rflagsbits 0x00000000#32) 1#1)
  (pure (result, output_rflags, undefined_flags))

