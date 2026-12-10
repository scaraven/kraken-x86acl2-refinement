import Out.Prelude
import Out.OpcodeExt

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

/-- Type quantifiers: x : Int -/
def member_check_1_2_4_6_8_10_16_32 (x : Int) : SailM Int := do
  if ((x == 1) : Bool)
  then (pure 1)
  else
    (do
      if ((x == 2) : Bool)
      then (pure 2)
      else
        (do
          if ((x == 4) : Bool)
          then (pure 4)
          else
            (do
              if ((x == 6) : Bool)
              then (pure 6)
              else
                (do
                  if ((x == 8) : Bool)
                  then (pure 8)
                  else
                    (do
                      if ((x == 10) : Bool)
                      then (pure 10)
                      else
                        (do
                          if ((x == 16) : Bool)
                          then (pure 16)
                          else
                            (do
                              if ((x == 32) : Bool)
                              then (pure 32)
                              else
                                (do
                                  (x86_model_error_unit
                                    "value outside {|1, 2, 4, 6, 8, 10, 16, 32|}")
                                  (pure 1)))))))))

/-- Type quantifiers: x : Int -/
def member_check_1_2_4_8 (x : Int) : SailM Int := do
  if ((x == 1) : Bool)
  then (pure 1)
  else
    (do
      if ((x == 2) : Bool)
      then (pure 2)
      else
        (do
          if ((x == 4) : Bool)
          then (pure 4)
          else
            (do
              if ((x == 8) : Bool)
              then (pure 8)
              else
                (do
                  (x86_model_error_unit "value outside {|1, 2, 4, 8|}")
                  (pure 1)))))

def n64_bit_compute_mandatory_prefix_for_two_byte_opcode (opcode : (BitVec 8)) (prefixes : (BitVec 52)) : (BitVec 8) :=
  let rep_pfx : (BitVec 8) := (_get_prefixes_rep prefixes)
  if ((! (rep_pfx == 0x00#8)) : Bool)
  then
    (if ((((rep_pfx == 0xF3#8) && (GetElem?.getElem!
             (#v[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, true, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false, true, true, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] : (Vector Bool 256))
             (BitVec.toNatInt opcode))) || ((rep_pfx == 0xF2#8) && (GetElem?.getElem!
             (#v[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, true, true, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] : (Vector Bool 256))
             (BitVec.toNatInt opcode)))) : Bool)
    then rep_pfx
    else 0x00#8)
  else
    (let opr_pfx : (BitVec 8) := (_get_prefixes_opr prefixes)
    if ((! (opr_pfx == 0x00#8)) : Bool)
    then
      (if ((GetElem?.getElem!
           (#v[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false] : (Vector Bool 256))
           (BitVec.toNatInt opcode)) : Bool)
      then opr_pfx
      else 0x00#8)
    else 0x00#8)

def n32_bit_compute_mandatory_prefix_for_two_byte_opcode (opcode : (BitVec 8)) (prefixes : (BitVec 52)) : (BitVec 8) :=
  let rep_pfx : (BitVec 8) := (_get_prefixes_rep prefixes)
  if ((! (rep_pfx == 0x00#8)) : Bool)
  then
    (if ((((rep_pfx == 0xF3#8) && (GetElem?.getElem!
             (#v[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, true, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, true, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] : (Vector Bool 256))
             (BitVec.toNatInt opcode))) || ((rep_pfx == 0xF2#8) && (GetElem?.getElem!
             (#v[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, true, true, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] : (Vector Bool 256))
             (BitVec.toNatInt opcode)))) : Bool)
    then rep_pfx
    else 0x00#8)
  else
    (let opr_pfx : (BitVec 8) := (_get_prefixes_opr prefixes)
    if ((! (opr_pfx == 0x00#8)) : Bool)
    then
      (if ((GetElem?.getElem!
           (#v[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false] : (Vector Bool 256))
           (BitVec.toNatInt opcode)) : Bool)
      then opr_pfx
      else 0x00#8)
    else 0x00#8)

def n64_bit_compute_mandatory_prefix_for_0f_38_three_byte_opcode (opcode : (BitVec 8)) (prefixes : (BitVec 52)) : (BitVec 8) :=
  let rep_pfx : (BitVec 8) := (_get_prefixes_rep prefixes)
  if ((! (rep_pfx == 0x00#8)) : Bool)
  then
    (if ((((rep_pfx == 0xF3#8) && (GetElem?.getElem!
             (#v[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false] : (Vector Bool 256))
             (BitVec.toNatInt opcode))) || ((rep_pfx == 0xF2#8) && (GetElem?.getElem!
             (#v[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false] : (Vector Bool 256))
             (BitVec.toNatInt opcode)))) : Bool)
    then rep_pfx
    else 0x00#8)
  else
    (let opr_pfx : (BitVec 8) := (_get_prefixes_opr prefixes)
    if ((! (opr_pfx == 0x00#8)) : Bool)
    then
      (if ((GetElem?.getElem!
           (#v[true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, true, false, false, false, true, true, false, true, false, false, false, false, true, true, true, false, true, true, true, true, true, true, false, false, true, true, true, true, false, false, false, false, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false] : (Vector Bool 256))
           (BitVec.toNatInt opcode)) : Bool)
      then opr_pfx
      else 0x00#8)
    else 0x00#8)

def n32_bit_compute_mandatory_prefix_for_0f_38_three_byte_opcode (opcode : (BitVec 8)) (prefixes : (BitVec 52)) : (BitVec 8) :=
  let rep_pfx : (BitVec 8) := (_get_prefixes_rep prefixes)
  if ((! (rep_pfx == 0x00#8)) : Bool)
  then
    (if ((((rep_pfx == 0xF3#8) && (GetElem?.getElem!
             (#v[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false] : (Vector Bool 256))
             (BitVec.toNatInt opcode))) || ((rep_pfx == 0xF2#8) && (GetElem?.getElem!
             (#v[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false] : (Vector Bool 256))
             (BitVec.toNatInt opcode)))) : Bool)
    then rep_pfx
    else 0x00#8)
  else
    (let opr_pfx : (BitVec 8) := (_get_prefixes_opr prefixes)
    if ((! (opr_pfx == 0x00#8)) : Bool)
    then
      (if ((GetElem?.getElem!
           (#v[true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, true, false, false, false, true, true, false, true, false, false, false, false, true, true, true, false, true, true, true, true, true, true, false, false, true, true, true, true, false, false, false, false, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false] : (Vector Bool 256))
           (BitVec.toNatInt opcode)) : Bool)
      then opr_pfx
      else 0x00#8)
    else 0x00#8)

def n64_bit_compute_mandatory_prefix_for_0f_3a_three_byte_opcode (opcode : (BitVec 8)) (prefixes : (BitVec 52)) : (BitVec 8) :=
  let rep_pfx : (BitVec 8) := (_get_prefixes_rep prefixes)
  if ((! (rep_pfx == 0x00#8)) : Bool)
  then
    (if ((((rep_pfx == 0xF3#8) && (GetElem?.getElem!
             (#v[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] : (Vector Bool 256))
             (BitVec.toNatInt opcode))) || ((rep_pfx == 0xF2#8) && (GetElem?.getElem!
             (#v[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] : (Vector Bool 256))
             (BitVec.toNatInt opcode)))) : Bool)
    then rep_pfx
    else 0x00#8)
  else
    (let opr_pfx : (BitVec 8) := (_get_prefixes_opr prefixes)
    if ((! (opr_pfx == 0x00#8)) : Bool)
    then
      (if ((GetElem?.getElem!
           (#v[false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] : (Vector Bool 256))
           (BitVec.toNatInt opcode)) : Bool)
      then opr_pfx
      else 0x00#8)
    else 0x00#8)

def n32_bit_compute_mandatory_prefix_for_0f_3a_three_byte_opcode (opcode : (BitVec 8)) (prefixes : (BitVec 52)) : (BitVec 8) :=
  let rep_pfx : (BitVec 8) := (_get_prefixes_rep prefixes)
  if ((! (rep_pfx == 0x00#8)) : Bool)
  then
    (if ((((rep_pfx == 0xF3#8) && (GetElem?.getElem!
             (#v[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] : (Vector Bool 256))
             (BitVec.toNatInt opcode))) || ((rep_pfx == 0xF2#8) && (GetElem?.getElem!
             (#v[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] : (Vector Bool 256))
             (BitVec.toNatInt opcode)))) : Bool)
    then rep_pfx
    else 0x00#8)
  else
    (let opr_pfx : (BitVec 8) := (_get_prefixes_opr prefixes)
    if ((! (opr_pfx == 0x00#8)) : Bool)
    then
      (if ((GetElem?.getElem!
           (#v[false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] : (Vector Bool 256))
           (BitVec.toNatInt opcode)) : Bool)
      then opr_pfx
      else 0x00#8)
    else 0x00#8)

def unimplemented_x86_sgdt (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-SGDT not in translated slice")

def unimplemented_x86_invlpg (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-INVLPG not in translated slice")

def unimplemented_x86_swapgs (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-SWAPGS not in translated slice")

def unimplemented_x86_endbr32_endbr64 (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-ENDBR32/ENDBR64 not in translated slice")

/-- Type quantifiers: x_0 : Int -/
def unimplemented_x86_cvtsi2s?_op_en_rm (x_0 : Int) (x_1 : proc_mode) (x_2 : (BitVec 48)) (x_3 : (BitVec 48)) (x_4 : (BitVec 52)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) (x_8 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-CVTSI2S?-OP/EN-RM not in translated slice")

/-- Type quantifiers: k_ex1110564_ : Bool, x_0 : Int -/
def unimplemented_x86_cvts?2si_cvtts?2si_op_en_rm (x_0 : Int) (x_1 : Bool) (x_2 : proc_mode) (x_3 : (BitVec 48)) (x_4 : (BitVec 48)) (x_5 : (BitVec 52)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) (x_8 : (BitVec 8)) (x_9 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-CVTS?2SI/CVTTS?2SI-OP/EN-RM not in translated slice")

/-- Type quantifiers: x_1 : Int, x_0 : Int -/
def unimplemented_x86_comis?_ucomis?_op_en_rm (x_0 : Int) (x_1 : Int) (x_2 : proc_mode) (x_3 : (BitVec 48)) (x_4 : (BitVec 48)) (x_5 : (BitVec 52)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) (x_8 : (BitVec 8)) (x_9 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-COMIS?/UCOMIS?-OP/EN-RM not in translated slice")

def unimplemented_x86_wrmsr (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-WRMSR not in translated slice")

def unimplemented_x86_rdtsc (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-RDTSC not in translated slice")

def unimplemented_x86_rdmsr (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-RDMSR not in translated slice")

def unimplemented_x86_sqrtps_op_en_rm (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-SQRTPS-OP/EN-RM not in translated slice")

def unimplemented_x86_sqrtpd_op_en_rm (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-SQRTPD-OP/EN-RM not in translated slice")

/-- Type quantifiers: x_0 : Int -/
def unimplemented_x86_sqrts?_op_en_rm (x_0 : Int) (x_1 : proc_mode) (x_2 : (BitVec 48)) (x_3 : (BitVec 48)) (x_4 : (BitVec 52)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) (x_8 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-SQRTS?-OP/EN-RM not in translated slice")

/-- Type quantifiers: x_0 : Int -/
def unimplemented_x86_addps_subps_mulps_divps_maxps_minps_op_en_rm (x_0 : Int) (x_1 : proc_mode) (x_2 : (BitVec 48)) (x_3 : (BitVec 48)) (x_4 : (BitVec 52)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) (x_8 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-ADDPS/SUBPS/MULPS/DIVPS/MAXPS/MINPS-OP/EN-RM not in translated slice")

/-- Type quantifiers: x_0 : Int -/
def unimplemented_x86_addpd_subpd_mulpd_divpd_maxpd_minpd_op_en_rm (x_0 : Int) (x_1 : proc_mode) (x_2 : (BitVec 48)) (x_3 : (BitVec 48)) (x_4 : (BitVec 52)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) (x_8 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-ADDPD/SUBPD/MULPD/DIVPD/MAXPD/MINPD-OP/EN-RM not in translated slice")

/-- Type quantifiers: x_1 : Int, x_0 : Int -/
def unimplemented_x86_adds?_subs?_muls?_divs?_maxs?_mins?_op_en_rm (x_0 : Int) (x_1 : Int) (x_2 : proc_mode) (x_3 : (BitVec 48)) (x_4 : (BitVec 48)) (x_5 : (BitVec 52)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) (x_8 : (BitVec 8)) (x_9 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-ADDS?/SUBS?/MULS?/DIVS?/MAXS?/MINS?-OP/EN-RM not in translated slice")

def unimplemented_x86_cvtps2pd_op_en_rm (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-CVTPS2PD-OP/EN-RM not in translated slice")

def unimplemented_x86_cvtpd2ps_op_en_rm (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-CVTPD2PS-OP/EN-RM not in translated slice")

/-- Type quantifiers: x_0 : Int -/
def unimplemented_x86_cvts?2s?_op_en_rm (x_0 : Int) (x_1 : proc_mode) (x_2 : (BitVec 48)) (x_3 : (BitVec 48)) (x_4 : (BitVec 52)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) (x_8 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-CVTS?2S?-OP/EN-RM not in translated slice")

def unimplemented_x86_punpckl_mmx (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-PUNPCKL-MMX not in translated slice")

def unimplemented_x86_punpckl_sse (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-PUNPCKL-SSE not in translated slice")

def unimplemented_x86_packsswb_mmx (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-PACKSSWB-MMX not in translated slice")

def unimplemented_x86_pcmpgtb_pcmpgtw_pcmpgtd_mmx (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-PCMPGTB/PCMPGTW/PCMPGTD-MMX not in translated slice")

def unimplemented_x86_pcmpgtb_pcmpgtw_pcmpgtd_sse (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-PCMPGTB/PCMPGTW/PCMPGTD-SSE not in translated slice")

def unimplemented_x86_packuswb_mmx (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-PACKUSWB-MMX not in translated slice")

def unimplemented_x86_packuswb_sse (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-PACKUSWB-SSE not in translated slice")

def unimplemented_x86_punpckh_mmx (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-PUNPCKH-MMX not in translated slice")

def unimplemented_x86_punpckh_sse (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-PUNPCKH-SSE not in translated slice")

def unimplemented_x86_packssdw_mmx (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-PACKSSDW-MMX not in translated slice")

def unimplemented_x86_movd_movq_to_mmx (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-MOVD/MOVQ-TO-MMX not in translated slice")

def unimplemented_x86_movq_from_mmx_mem (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-MOVQ-FROM-MMX/MEM not in translated slice")

def unimplemented_x86_psrl_imm_mmx (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-PSRL-IMM-MMX not in translated slice")

def unimplemented_x86_psrl_imm_sse (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-PSRL-IMM-SSE not in translated slice")

def unimplemented_x86_psra_imm_mmx (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-PSRA-IMM-MMX not in translated slice")

def unimplemented_x86_psra_imm_sse (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-PSRA-IMM-SSE not in translated slice")

def unimplemented_x86_psll_imm_mmx (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-PSLL-IMM-MMX not in translated slice")

def unimplemented_x86_psll_imm_sse (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-PSLL-IMM-SSE not in translated slice")

def unimplemented_x86_pslldq_psrldq (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-PSLLDQ/PSRLDQ not in translated slice")

def unimplemented_x86_pcmpeqb_pcmpeqw_pcmpeqd_mmx (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-PCMPEQB/PCMPEQW/PCMPEQD-MMX not in translated slice")

def unimplemented_x86_pcmpeqb_pcmpeqw_pcmpeqd_sse (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-PCMPEQB/PCMPEQW/PCMPEQD-SSE not in translated slice")

def unimplemented_x86_emms (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-EMMS not in translated slice")

def unimplemented_x86_movd_movq_from_mmx (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-MOVD/MOVQ-FROM-MMX not in translated slice")

def unimplemented_x86_movq_to_mmx_mem (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-MOVQ-TO-MMX/MEM not in translated slice")

def unimplemented_x86_cpuid (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-CPUID not in translated slice")

def unimplemented_x86_fxsave_fxsave64 (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-FXSAVE/FXSAVE64 not in translated slice")

def unimplemented_x86_fxrstor_fxrstor64 (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-FXRSTOR/FXRSTOR64 not in translated slice")

def unimplemented_x86_ldmxcsr_stmxcsr_op_en_m (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-LDMXCSR/STMXCSR-OP/EN-M not in translated slice")

def unimplemented_x86_load_far_pointer (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-LOAD-FAR-POINTER not in translated slice")

def unimplemented_x86_cmpps_op_en_rmi (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-CMPPS-OP/EN-RMI not in translated slice")

def unimplemented_x86_cmppd_op_en_rmi (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-CMPPD-OP/EN-RMI not in translated slice")

/-- Type quantifiers: x_0 : Int -/
def unimplemented_x86_cmpss_cmpsd_op_en_rmi (x_0 : Int) (x_1 : proc_mode) (x_2 : (BitVec 48)) (x_3 : (BitVec 48)) (x_4 : (BitVec 52)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) (x_8 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-CMPSS/CMPSD-OP/EN-RMI not in translated slice")

def unimplemented_x86_rdrand (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-RDRAND not in translated slice")

def unimplemented_x86_psrl_mm_m64_mmx (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-PSRL-MM/M64-MMX not in translated slice")

def unimplemented_x86_psrl_xmm_sse (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-PSRL-XMM-SSE not in translated slice")

def unimplemented_x86_pmullw_mmx (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-PMULLW-MMX not in translated slice")

def unimplemented_x86_pmovmskb_op_en_rm (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-PMOVMSKB-OP/EN-RM not in translated slice")

def unimplemented_x86_psra_mm_m64_mmx (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-PSRA-MM/M64-MMX not in translated slice")

def unimplemented_x86_psra_xmm_sse (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-PSRA-XMM-SSE not in translated slice")

def unimplemented_x86_pmulhw_mmx (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-PMULHW-MMX not in translated slice")

def unimplemented_x86_psll_mm_m64_mmx (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-PSLL-MM/M64-MMX not in translated slice")

def unimplemented_x86_psll_xmm_sse (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-PSLL-XMM-SSE not in translated slice")

def unimplemented_x86_pmaddwd_mmx (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-PMADDWD-MMX not in translated slice")

def unimplemented_x86_daa (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-DAA not in translated slice")

def unimplemented_x86_das (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-DAS not in translated slice")

def unimplemented_x86_aaa (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-AAA not in translated slice")

def unimplemented_x86_aas (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-AAS not in translated slice")

def unimplemented_x86_int3 (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-INT3 not in translated slice")

def unimplemented_x86_iret (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-IRET not in translated slice")

def unimplemented_x86_aam (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-AAM not in translated slice")

def unimplemented_x86_aad (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-AAD not in translated slice")

def unimplemented_x86_out (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-OUT not in translated slice")

def unimplemented_x86_cli (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-CLI not in translated slice")

def unimplemented_x86_sti (x_0 : proc_mode) (x_1 : (BitVec 48)) (x_2 : (BitVec 48)) (x_3 : (BitVec 52)) (x_4 : (BitVec 8)) (x_5 : (BitVec 8)) (x_6 : (BitVec 8)) (x_7 : (BitVec 8)) : SailM Unit := do
  (x86_model_error "X86-STI not in translated slice")

