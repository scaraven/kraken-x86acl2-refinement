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

def gpr_add_spec_1 (dst : (BitVec 8)) (src : (BitVec 8)) (input_rflags : (BitVec 32)) : SailM ((BitVec 8) × (BitVec 32) × (BitVec 32)) := do
  let raw_result : (BitVec 9) := (bits_of_int ((BitVec.toNatInt dst) +i (BitVec.toNatInt src)) 9)
  let signed_raw_result : (sbits 9) := (bits_of_int ((BitVec.toInt dst) +i (BitVec.toInt src)) 9)
  let result : (BitVec 8) := (Sail.BitVec.truncate raw_result 8)
  let cf ← (( do (cf_spec8 raw_result) ) : SailM (BitVec 1) )
  let pf ← (( do (pf_spec8 result) ) : SailM (BitVec 1) )
  let af : (BitVec 1) := (add_af_spec8 dst src)
  let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
  let sf : (BitVec 1) := (sf_spec8 result)
  let of ← (( do (of_spec8 signed_raw_result) ) : SailM (BitVec 1) )
  let output_rflags : rflagsbits :=
    (_update_rflagsbits_of
      (_update_rflagsbits_sf
        (_update_rflagsbits_zf
          (_update_rflagsbits_af (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf)
            af) zf) sf) of)
  let undefined_flags : rflagsbits := (Mk_rflagsbits 0x00000000#32)
  (pure (result, output_rflags, undefined_flags))

def gpr_add_spec_2 (dst : (BitVec 16)) (src : (BitVec 16)) (input_rflags : (BitVec 32)) : SailM ((BitVec 16) × (BitVec 32) × (BitVec 32)) := do
  let raw_result : (BitVec 17) := (bits_of_int ((BitVec.toNatInt dst) +i (BitVec.toNatInt src)) 17)
  let signed_raw_result : (sbits 17) := (bits_of_int ((BitVec.toInt dst) +i (BitVec.toInt src)) 17)
  let result : (BitVec 16) := (Sail.BitVec.truncate raw_result 16)
  let cf ← (( do (cf_spec16 raw_result) ) : SailM (BitVec 1) )
  let pf ← (( do (pf_spec16 result) ) : SailM (BitVec 1) )
  let af : (BitVec 1) := (add_af_spec16 dst src)
  let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
  let sf : (BitVec 1) := (sf_spec16 result)
  let of ← (( do (of_spec16 signed_raw_result) ) : SailM (BitVec 1) )
  let output_rflags : rflagsbits :=
    (_update_rflagsbits_of
      (_update_rflagsbits_sf
        (_update_rflagsbits_zf
          (_update_rflagsbits_af (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf)
            af) zf) sf) of)
  let undefined_flags : rflagsbits := (Mk_rflagsbits 0x00000000#32)
  (pure (result, output_rflags, undefined_flags))

def gpr_add_spec_4 (dst : (BitVec 32)) (src : (BitVec 32)) (input_rflags : (BitVec 32)) : SailM ((BitVec 32) × (BitVec 32) × (BitVec 32)) := do
  let raw_result : (BitVec 33) := (bits_of_int ((BitVec.toNatInt dst) +i (BitVec.toNatInt src)) 33)
  let signed_raw_result : (sbits 33) := (bits_of_int ((BitVec.toInt dst) +i (BitVec.toInt src)) 33)
  let result : (BitVec 32) := (Sail.BitVec.truncate raw_result 32)
  let cf ← (( do (cf_spec32 raw_result) ) : SailM (BitVec 1) )
  let pf ← (( do (pf_spec32 result) ) : SailM (BitVec 1) )
  let af : (BitVec 1) := (add_af_spec32 dst src)
  let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
  let sf : (BitVec 1) := (sf_spec32 result)
  let of ← (( do (of_spec32 signed_raw_result) ) : SailM (BitVec 1) )
  let output_rflags : rflagsbits :=
    (_update_rflagsbits_of
      (_update_rflagsbits_sf
        (_update_rflagsbits_zf
          (_update_rflagsbits_af (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf)
            af) zf) sf) of)
  let undefined_flags : rflagsbits := (Mk_rflagsbits 0x00000000#32)
  (pure (result, output_rflags, undefined_flags))

def gpr_add_spec_8 (dst : (BitVec 64)) (src : (BitVec 64)) (input_rflags : (BitVec 32)) : SailM ((BitVec 64) × (BitVec 32) × (BitVec 32)) := do
  let raw_result : (BitVec 65) := (bits_of_int ((BitVec.toNatInt dst) +i (BitVec.toNatInt src)) 65)
  let signed_raw_result : (sbits 65) := (bits_of_int ((BitVec.toInt dst) +i (BitVec.toInt src)) 65)
  let result : (BitVec 64) := (Sail.BitVec.truncate raw_result 64)
  let cf ← (( do (cf_spec64 raw_result) ) : SailM (BitVec 1) )
  let pf ← (( do (pf_spec64 result) ) : SailM (BitVec 1) )
  let af : (BitVec 1) := (add_af_spec64 dst src)
  let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
  let sf : (BitVec 1) := (sf_spec64 result)
  let of ← (( do (of_spec64 signed_raw_result) ) : SailM (BitVec 1) )
  let output_rflags : rflagsbits :=
    (_update_rflagsbits_of
      (_update_rflagsbits_sf
        (_update_rflagsbits_zf
          (_update_rflagsbits_af (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf)
            af) zf) sf) of)
  let undefined_flags : rflagsbits := (Mk_rflagsbits 0x00000000#32)
  (pure (result, output_rflags, undefined_flags))

def gpr_xadd_spec_1 (dst : (BitVec 8)) (src : (BitVec 8)) (input_rflags : (BitVec 32)) : SailM ((BitVec 8) × (BitVec 32) × (BitVec 32)) := do
  let raw_result : (BitVec 9) := (bits_of_int ((BitVec.toNatInt dst) +i (BitVec.toNatInt src)) 9)
  let signed_raw_result : (sbits 9) := (bits_of_int ((BitVec.toInt dst) +i (BitVec.toInt src)) 9)
  let result : (BitVec 8) := (Sail.BitVec.truncate raw_result 8)
  let cf ← (( do (cf_spec8 raw_result) ) : SailM (BitVec 1) )
  let pf ← (( do (pf_spec8 result) ) : SailM (BitVec 1) )
  let af : (BitVec 1) := (add_af_spec8 dst src)
  let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
  let sf : (BitVec 1) := (sf_spec8 result)
  let of ← (( do (of_spec8 signed_raw_result) ) : SailM (BitVec 1) )
  let output_rflags : rflagsbits :=
    (_update_rflagsbits_of
      (_update_rflagsbits_sf
        (_update_rflagsbits_zf
          (_update_rflagsbits_af (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf)
            af) zf) sf) of)
  let undefined_flags : rflagsbits := (Mk_rflagsbits 0x00000000#32)
  (pure (result, output_rflags, undefined_flags))

def gpr_xadd_spec_2 (dst : (BitVec 16)) (src : (BitVec 16)) (input_rflags : (BitVec 32)) : SailM ((BitVec 16) × (BitVec 32) × (BitVec 32)) := do
  let raw_result : (BitVec 17) := (bits_of_int ((BitVec.toNatInt dst) +i (BitVec.toNatInt src)) 17)
  let signed_raw_result : (sbits 17) := (bits_of_int ((BitVec.toInt dst) +i (BitVec.toInt src)) 17)
  let result : (BitVec 16) := (Sail.BitVec.truncate raw_result 16)
  let cf ← (( do (cf_spec16 raw_result) ) : SailM (BitVec 1) )
  let pf ← (( do (pf_spec16 result) ) : SailM (BitVec 1) )
  let af : (BitVec 1) := (add_af_spec16 dst src)
  let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
  let sf : (BitVec 1) := (sf_spec16 result)
  let of ← (( do (of_spec16 signed_raw_result) ) : SailM (BitVec 1) )
  let output_rflags : rflagsbits :=
    (_update_rflagsbits_of
      (_update_rflagsbits_sf
        (_update_rflagsbits_zf
          (_update_rflagsbits_af (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf)
            af) zf) sf) of)
  let undefined_flags : rflagsbits := (Mk_rflagsbits 0x00000000#32)
  (pure (result, output_rflags, undefined_flags))

def gpr_xadd_spec_4 (dst : (BitVec 32)) (src : (BitVec 32)) (input_rflags : (BitVec 32)) : SailM ((BitVec 32) × (BitVec 32) × (BitVec 32)) := do
  let raw_result : (BitVec 33) := (bits_of_int ((BitVec.toNatInt dst) +i (BitVec.toNatInt src)) 33)
  let signed_raw_result : (sbits 33) := (bits_of_int ((BitVec.toInt dst) +i (BitVec.toInt src)) 33)
  let result : (BitVec 32) := (Sail.BitVec.truncate raw_result 32)
  let cf ← (( do (cf_spec32 raw_result) ) : SailM (BitVec 1) )
  let pf ← (( do (pf_spec32 result) ) : SailM (BitVec 1) )
  let af : (BitVec 1) := (add_af_spec32 dst src)
  let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
  let sf : (BitVec 1) := (sf_spec32 result)
  let of ← (( do (of_spec32 signed_raw_result) ) : SailM (BitVec 1) )
  let output_rflags : rflagsbits :=
    (_update_rflagsbits_of
      (_update_rflagsbits_sf
        (_update_rflagsbits_zf
          (_update_rflagsbits_af (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf)
            af) zf) sf) of)
  let undefined_flags : rflagsbits := (Mk_rflagsbits 0x00000000#32)
  (pure (result, output_rflags, undefined_flags))

def gpr_xadd_spec_8 (dst : (BitVec 64)) (src : (BitVec 64)) (input_rflags : (BitVec 32)) : SailM ((BitVec 64) × (BitVec 32) × (BitVec 32)) := do
  let raw_result : (BitVec 65) := (bits_of_int ((BitVec.toNatInt dst) +i (BitVec.toNatInt src)) 65)
  let signed_raw_result : (sbits 65) := (bits_of_int ((BitVec.toInt dst) +i (BitVec.toInt src)) 65)
  let result : (BitVec 64) := (Sail.BitVec.truncate raw_result 64)
  let cf ← (( do (cf_spec64 raw_result) ) : SailM (BitVec 1) )
  let pf ← (( do (pf_spec64 result) ) : SailM (BitVec 1) )
  let af : (BitVec 1) := (add_af_spec64 dst src)
  let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
  let sf : (BitVec 1) := (sf_spec64 result)
  let of ← (( do (of_spec64 signed_raw_result) ) : SailM (BitVec 1) )
  let output_rflags : rflagsbits :=
    (_update_rflagsbits_of
      (_update_rflagsbits_sf
        (_update_rflagsbits_zf
          (_update_rflagsbits_af (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf)
            af) zf) sf) of)
  let undefined_flags : rflagsbits := (Mk_rflagsbits 0x00000000#32)
  (pure (result, output_rflags, undefined_flags))

def gpr_adc_spec_1 (dst : (BitVec 8)) (src : (BitVec 8)) (input_rflags : (BitVec 32)) : SailM ((BitVec 8) × (BitVec 32) × (BitVec 32)) := do
  let input_cf : (BitVec 1) := (_get_rflagsbits_cf input_rflags)
  let raw_result : (BitVec 9) :=
    (bits_of_int ((BitVec.toNatInt dst) +i ((BitVec.toNatInt src) +i (BitVec.toNatInt input_cf))) 9)
  let signed_raw_result : (sbits 9) :=
    (bits_of_int ((BitVec.toInt dst) +i ((BitVec.toInt src) +i (BitVec.toNatInt input_cf))) 9)
  let result : (BitVec 8) := (Sail.BitVec.truncate raw_result 8)
  let cf ← (( do (cf_spec8 raw_result) ) : SailM (BitVec 1) )
  let pf ← (( do (pf_spec8 result) ) : SailM (BitVec 1) )
  let af : (BitVec 1) := (adc_af_spec8 dst src input_cf)
  let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
  let sf : (BitVec 1) := (sf_spec8 result)
  let of ← (( do (of_spec8 signed_raw_result) ) : SailM (BitVec 1) )
  let output_rflags : rflagsbits :=
    (_update_rflagsbits_of
      (_update_rflagsbits_sf
        (_update_rflagsbits_zf
          (_update_rflagsbits_af (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf)
            af) zf) sf) of)
  let undefined_flags : rflagsbits := (Mk_rflagsbits 0x00000000#32)
  (pure (result, output_rflags, undefined_flags))

def gpr_adc_spec_2 (dst : (BitVec 16)) (src : (BitVec 16)) (input_rflags : (BitVec 32)) : SailM ((BitVec 16) × (BitVec 32) × (BitVec 32)) := do
  let input_cf : (BitVec 1) := (_get_rflagsbits_cf input_rflags)
  let raw_result : (BitVec 17) :=
    (bits_of_int ((BitVec.toNatInt dst) +i ((BitVec.toNatInt src) +i (BitVec.toNatInt input_cf))) 17)
  let signed_raw_result : (sbits 17) :=
    (bits_of_int ((BitVec.toInt dst) +i ((BitVec.toInt src) +i (BitVec.toNatInt input_cf))) 17)
  let result : (BitVec 16) := (Sail.BitVec.truncate raw_result 16)
  let cf ← (( do (cf_spec16 raw_result) ) : SailM (BitVec 1) )
  let pf ← (( do (pf_spec16 result) ) : SailM (BitVec 1) )
  let af : (BitVec 1) := (adc_af_spec16 dst src input_cf)
  let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
  let sf : (BitVec 1) := (sf_spec16 result)
  let of ← (( do (of_spec16 signed_raw_result) ) : SailM (BitVec 1) )
  let output_rflags : rflagsbits :=
    (_update_rflagsbits_of
      (_update_rflagsbits_sf
        (_update_rflagsbits_zf
          (_update_rflagsbits_af (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf)
            af) zf) sf) of)
  let undefined_flags : rflagsbits := (Mk_rflagsbits 0x00000000#32)
  (pure (result, output_rflags, undefined_flags))

def gpr_adc_spec_4 (dst : (BitVec 32)) (src : (BitVec 32)) (input_rflags : (BitVec 32)) : SailM ((BitVec 32) × (BitVec 32) × (BitVec 32)) := do
  let input_cf : (BitVec 1) := (_get_rflagsbits_cf input_rflags)
  let raw_result : (BitVec 33) :=
    (bits_of_int ((BitVec.toNatInt dst) +i ((BitVec.toNatInt src) +i (BitVec.toNatInt input_cf))) 33)
  let signed_raw_result : (sbits 33) :=
    (bits_of_int ((BitVec.toInt dst) +i ((BitVec.toInt src) +i (BitVec.toNatInt input_cf))) 33)
  let result : (BitVec 32) := (Sail.BitVec.truncate raw_result 32)
  let cf ← (( do (cf_spec32 raw_result) ) : SailM (BitVec 1) )
  let pf ← (( do (pf_spec32 result) ) : SailM (BitVec 1) )
  let af : (BitVec 1) := (adc_af_spec32 dst src input_cf)
  let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
  let sf : (BitVec 1) := (sf_spec32 result)
  let of ← (( do (of_spec32 signed_raw_result) ) : SailM (BitVec 1) )
  let output_rflags : rflagsbits :=
    (_update_rflagsbits_of
      (_update_rflagsbits_sf
        (_update_rflagsbits_zf
          (_update_rflagsbits_af (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf)
            af) zf) sf) of)
  let undefined_flags : rflagsbits := (Mk_rflagsbits 0x00000000#32)
  (pure (result, output_rflags, undefined_flags))

def gpr_adc_spec_8 (dst : (BitVec 64)) (src : (BitVec 64)) (input_rflags : (BitVec 32)) : SailM ((BitVec 64) × (BitVec 32) × (BitVec 32)) := do
  let input_cf : (BitVec 1) := (_get_rflagsbits_cf input_rflags)
  let raw_result : (BitVec 65) :=
    (bits_of_int ((BitVec.toNatInt dst) +i ((BitVec.toNatInt src) +i (BitVec.toNatInt input_cf))) 65)
  let signed_raw_result : (sbits 65) :=
    (bits_of_int ((BitVec.toInt dst) +i ((BitVec.toInt src) +i (BitVec.toNatInt input_cf))) 65)
  let result : (BitVec 64) := (Sail.BitVec.truncate raw_result 64)
  let cf ← (( do (cf_spec64 raw_result) ) : SailM (BitVec 1) )
  let pf ← (( do (pf_spec64 result) ) : SailM (BitVec 1) )
  let af : (BitVec 1) := (adc_af_spec64 dst src input_cf)
  let zf : (BitVec 1) := (zf_spec (BitVec.toNatInt result))
  let sf : (BitVec 1) := (sf_spec64 result)
  let of ← (( do (of_spec64 signed_raw_result) ) : SailM (BitVec 1) )
  let output_rflags : rflagsbits :=
    (_update_rflagsbits_of
      (_update_rflagsbits_sf
        (_update_rflagsbits_zf
          (_update_rflagsbits_af (_update_rflagsbits_pf (_update_rflagsbits_cf input_rflags cf) pf)
            af) zf) sf) of)
  let undefined_flags : rflagsbits := (Mk_rflagsbits 0x00000000#32)
  (pure (result, output_rflags, undefined_flags))

/-- Type quantifiers: k_ex1110434_ : Bool -/
def gpr_adcx_adox_spec_4 (adcx : Bool) (dst : (BitVec 32)) (src : (BitVec 32)) (input_rflags : (BitVec 32)) : SailM ((BitVec 32) × (BitVec 32) × (BitVec 32)) := do
  let input_cf : (BitVec 1) :=
    if (adcx : Bool)
    then (_get_rflagsbits_cf input_rflags)
    else (_get_rflagsbits_of input_rflags)
  let raw_result : (BitVec 33) :=
    (bits_of_int ((BitVec.toNatInt dst) +i ((BitVec.toNatInt src) +i (BitVec.toNatInt input_cf))) 33)
  let result : (BitVec 32) := (Sail.BitVec.truncate raw_result 32)
  let cf ← (( do (cf_spec32 raw_result) ) : SailM (BitVec 1) )
  let output_rflags : rflagsbits :=
    if (adcx : Bool)
    then (_update_rflagsbits_cf input_rflags cf)
    else (_update_rflagsbits_of input_rflags cf)
  let undefined_flags : rflagsbits := (Mk_rflagsbits 0x00000000#32)
  (pure (result, output_rflags, undefined_flags))

/-- Type quantifiers: k_ex1110435_ : Bool -/
def gpr_adcx_adox_spec_8 (adcx : Bool) (dst : (BitVec 64)) (src : (BitVec 64)) (input_rflags : (BitVec 32)) : SailM ((BitVec 64) × (BitVec 32) × (BitVec 32)) := do
  let input_cf : (BitVec 1) :=
    if (adcx : Bool)
    then (_get_rflagsbits_cf input_rflags)
    else (_get_rflagsbits_of input_rflags)
  let raw_result : (BitVec 65) :=
    (bits_of_int ((BitVec.toNatInt dst) +i ((BitVec.toNatInt src) +i (BitVec.toNatInt input_cf))) 65)
  let result : (BitVec 64) := (Sail.BitVec.truncate raw_result 64)
  let cf ← (( do (cf_spec64 raw_result) ) : SailM (BitVec 1) )
  let output_rflags : rflagsbits :=
    if (adcx : Bool)
    then (_update_rflagsbits_cf input_rflags cf)
    else (_update_rflagsbits_of input_rflags cf)
  let undefined_flags : rflagsbits := (Mk_rflagsbits 0x00000000#32)
  (pure (result, output_rflags, undefined_flags))

