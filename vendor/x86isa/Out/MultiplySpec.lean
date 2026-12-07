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

def mul_spec_8 (dst : (BitVec 8)) (src : (BitVec 8)) : ((BitVec 8) × (BitVec 8) × (BitVec 16)) :=
  let product : (BitVec 16) := (bits_of_int ((BitVec.toNatInt dst) *i (BitVec.toNatInt src)) 16)
  let product_high : (BitVec 8) := (Sail.BitVec.extractLsb product 15 8)
  let product_low : (BitVec 8) := (Sail.BitVec.extractLsb product 7 0)
  (product_high, product_low, product)

def mul_spec_16 (dst : (BitVec 16)) (src : (BitVec 16)) : ((BitVec 16) × (BitVec 16) × (BitVec 32)) :=
  let product : (BitVec 32) := (bits_of_int ((BitVec.toNatInt dst) *i (BitVec.toNatInt src)) 32)
  let product_high : (BitVec 16) := (Sail.BitVec.extractLsb product 31 16)
  let product_low : (BitVec 16) := (Sail.BitVec.extractLsb product 15 0)
  (product_high, product_low, product)

def mul_spec_32 (dst : (BitVec 32)) (src : (BitVec 32)) : ((BitVec 32) × (BitVec 32) × (BitVec 64)) :=
  let product : (BitVec 64) := (bits_of_int ((BitVec.toNatInt dst) *i (BitVec.toNatInt src)) 64)
  let product_high : (BitVec 32) := (Sail.BitVec.extractLsb product 63 32)
  let product_low : (BitVec 32) := (Sail.BitVec.extractLsb product 31 0)
  (product_high, product_low, product)

def mul_spec_64 (dst : (BitVec 64)) (src : (BitVec 64)) : ((BitVec 64) × (BitVec 64) × (BitVec 128)) :=
  let product : (BitVec 128) := (bits_of_int ((BitVec.toNatInt dst) *i (BitVec.toNatInt src)) 128)
  let product_high : (BitVec 64) := (Sail.BitVec.extractLsb product 127 64)
  let product_low : (BitVec 64) := (Sail.BitVec.extractLsb product 63 0)
  (product_high, product_low, product)

/-- Type quantifiers: size : Nat, List.elem size [1, 2, 4, 8] -/
def mul_spec (size : Nat) (dst : (BitVec 64)) (src : (BitVec 64)) : ((BitVec 64) × (BitVec 64) × (BitVec 128)) :=
  (match size with
  | 1 =>
    (let (elem0, elem1, elem2) : ((BitVec 8) × (BitVec 8) × (BitVec 16)) :=
      (mul_spec_8 (Sail.BitVec.truncate dst 8) (Sail.BitVec.truncate src 8))
    ((Sail.BitVec.zeroExtend elem0 64), (Sail.BitVec.zeroExtend elem1 64), (Sail.BitVec.zeroExtend
      elem2 128)))
  | 2 =>
    (let (elem0, elem1, elem2) : ((BitVec 16) × (BitVec 16) × (BitVec 32)) :=
      (mul_spec_16 (Sail.BitVec.truncate dst 16) (Sail.BitVec.truncate src 16))
    ((Sail.BitVec.zeroExtend elem0 64), (Sail.BitVec.zeroExtend elem1 64), (Sail.BitVec.zeroExtend
      elem2 128)))
  | 4 =>
    (let (elem0, elem1, elem2) : ((BitVec 32) × (BitVec 32) × (BitVec 64)) :=
      (mul_spec_32 (Sail.BitVec.truncate dst 32) (Sail.BitVec.truncate src 32))
    ((Sail.BitVec.zeroExtend elem0 64), (Sail.BitVec.zeroExtend elem1 64), (Sail.BitVec.zeroExtend
      elem2 128)))
  | 8 => (mul_spec_64 dst src)
  | _ => (0x0000000000000000#64, 0x0000000000000000#64, 0x00000000000000000000000000000000#128) : ((BitVec 64) × (BitVec 64) × (BitVec 128)))

def imul_spec_8 (dst : (BitVec 8)) (src : (BitVec 8)) : ((BitVec 8) × (BitVec 8) × (BitVec 16) × (BitVec 1)) :=
  let dst_int : (sbits 8) := dst
  let src_int : (sbits 8) := src
  let product_int : (sbits 16) :=
    (bits_of_int ((BitVec.toInt dst_int) *i (BitVec.toInt src_int)) 16)
  let product : (BitVec 16) := product_int
  let product_high : (BitVec 8) := (Sail.BitVec.extractLsb product 15 8)
  let product_low : (BitVec 8) := (Sail.BitVec.extractLsb product 7 0)
  let product_low_int : (sbits 8) := product_low
  let cf_and_of : (BitVec 1) :=
    (bool_to_bits (! ((Sail.BitVec.signExtend product_low_int 16) == product_int)))
  (product_high, product_low, product, cf_and_of)

def imul_spec_16 (dst : (BitVec 16)) (src : (BitVec 16)) : ((BitVec 16) × (BitVec 16) × (BitVec 32) × (BitVec 1)) :=
  let dst_int : (sbits 16) := dst
  let src_int : (sbits 16) := src
  let product_int : (sbits 32) :=
    (bits_of_int ((BitVec.toInt dst_int) *i (BitVec.toInt src_int)) 32)
  let product : (BitVec 32) := product_int
  let product_high : (BitVec 16) := (Sail.BitVec.extractLsb product 31 16)
  let product_low : (BitVec 16) := (Sail.BitVec.extractLsb product 15 0)
  let product_low_int : (sbits 16) := product_low
  let cf_and_of : (BitVec 1) :=
    (bool_to_bits (! ((Sail.BitVec.signExtend product_low_int 32) == product_int)))
  (product_high, product_low, product, cf_and_of)

def imul_spec_32 (dst : (BitVec 32)) (src : (BitVec 32)) : ((BitVec 32) × (BitVec 32) × (BitVec 64) × (BitVec 1)) :=
  let dst_int : (sbits 32) := dst
  let src_int : (sbits 32) := src
  let product_int : (sbits 64) :=
    (bits_of_int ((BitVec.toInt dst_int) *i (BitVec.toInt src_int)) 64)
  let product : (BitVec 64) := product_int
  let product_high : (BitVec 32) := (Sail.BitVec.extractLsb product 63 32)
  let product_low : (BitVec 32) := (Sail.BitVec.extractLsb product 31 0)
  let product_low_int : (sbits 32) := product_low
  let cf_and_of : (BitVec 1) :=
    (bool_to_bits (! ((Sail.BitVec.signExtend product_low_int 64) == product_int)))
  (product_high, product_low, product, cf_and_of)

def imul_spec_64 (dst : (BitVec 64)) (src : (BitVec 64)) : ((BitVec 64) × (BitVec 64) × (BitVec 128) × (BitVec 1)) :=
  let dst_int : (sbits 64) := dst
  let src_int : (sbits 64) := src
  let product_int : (sbits 128) :=
    (bits_of_int ((BitVec.toInt dst_int) *i (BitVec.toInt src_int)) 128)
  let product : (BitVec 128) := product_int
  let product_high : (BitVec 64) := (Sail.BitVec.extractLsb product 127 64)
  let product_low : (BitVec 64) := (Sail.BitVec.extractLsb product 63 0)
  let product_low_int : (sbits 64) := product_low
  let cf_and_of : (BitVec 1) :=
    (bool_to_bits (! ((Sail.BitVec.signExtend product_low_int 128) == product_int)))
  (product_high, product_low, product, cf_and_of)

/-- Type quantifiers: size : Nat, List.elem size [1, 2, 4, 8] -/
def imul_spec (size : Nat) (dst : (BitVec 64)) (src : (BitVec 64)) : ((BitVec 64) × (BitVec 64) × (BitVec 128) × (BitVec 1)) :=
  (match size with
  | 1 =>
    (let (elem0, elem1, elem2, elem3) : ((BitVec 8) × (BitVec 8) × (BitVec 16) × (BitVec 1)) :=
      (imul_spec_8 (Sail.BitVec.truncate dst 8) (Sail.BitVec.truncate src 8))
    ((Sail.BitVec.zeroExtend elem0 64), (Sail.BitVec.zeroExtend elem1 64), (Sail.BitVec.zeroExtend
      elem2 128), elem3))
  | 2 =>
    (let (elem0, elem1, elem2, elem3) : ((BitVec 16) × (BitVec 16) × (BitVec 32) × (BitVec 1)) :=
      (imul_spec_16 (Sail.BitVec.truncate dst 16) (Sail.BitVec.truncate src 16))
    ((Sail.BitVec.zeroExtend elem0 64), (Sail.BitVec.zeroExtend elem1 64), (Sail.BitVec.zeroExtend
      elem2 128), elem3))
  | 4 =>
    (let (elem0, elem1, elem2, elem3) : ((BitVec 32) × (BitVec 32) × (BitVec 64) × (BitVec 1)) :=
      (imul_spec_32 (Sail.BitVec.truncate dst 32) (Sail.BitVec.truncate src 32))
    ((Sail.BitVec.zeroExtend elem0 64), (Sail.BitVec.zeroExtend elem1 64), (Sail.BitVec.zeroExtend
      elem2 128), elem3))
  | 8 => (imul_spec_64 dst src)
  | _ => (0x0000000000000000#64, 0x0000000000000000#64, 0x00000000000000000000000000000000#128, 0#1) : ((BitVec 64) × (BitVec 64) × (BitVec 128) × (BitVec 1)))

