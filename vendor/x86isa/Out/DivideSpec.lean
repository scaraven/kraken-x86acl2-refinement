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

def div_spec_8 (dst : (BitVec 16)) (src : (BitVec 8)) : (Bool × (BitVec 16) × (BitVec 8)) :=
  let quotient : (BitVec 16) :=
    (bits_of_int (floor2 (BitVec.toNatInt dst) (BitVec.toNatInt src)) 16)
  let remainder : (BitVec 8) := (bits_of_int (mod (BitVec.toNatInt dst) (BitVec.toNatInt src)) 8)
  let overflow? : Bool := (255 <b (BitVec.toNatInt quotient))
  if (overflow? : Bool)
  then (true, 0x0000#16, 0x00#8)
  else (overflow?, quotient, remainder)

def div_spec_16 (dst : (BitVec 32)) (src : (BitVec 16)) : (Bool × (BitVec 32) × (BitVec 16)) :=
  let quotient : (BitVec 32) :=
    (bits_of_int (floor2 (BitVec.toNatInt dst) (BitVec.toNatInt src)) 32)
  let remainder : (BitVec 16) := (bits_of_int (mod (BitVec.toNatInt dst) (BitVec.toNatInt src)) 16)
  let overflow? : Bool := (65535 <b (BitVec.toNatInt quotient))
  if (overflow? : Bool)
  then (true, 0x00000000#32, 0x0000#16)
  else (overflow?, quotient, remainder)

def div_spec_32 (dst : (BitVec 64)) (src : (BitVec 32)) : (Bool × (BitVec 64) × (BitVec 32)) :=
  let quotient : (BitVec 64) :=
    (bits_of_int (floor2 (BitVec.toNatInt dst) (BitVec.toNatInt src)) 64)
  let remainder : (BitVec 32) := (bits_of_int (mod (BitVec.toNatInt dst) (BitVec.toNatInt src)) 32)
  let overflow? : Bool := (4294967295 <b (BitVec.toNatInt quotient))
  if (overflow? : Bool)
  then (true, 0x0000000000000000#64, 0x00000000#32)
  else (overflow?, quotient, remainder)

def div_spec_64 (dst : (BitVec 128)) (src : (BitVec 64)) : (Bool × (BitVec 128) × (BitVec 64)) :=
  let quotient : (BitVec 128) :=
    (bits_of_int (floor2 (BitVec.toNatInt dst) (BitVec.toNatInt src)) 128)
  let remainder : (BitVec 64) := (bits_of_int (mod (BitVec.toNatInt dst) (BitVec.toNatInt src)) 64)
  let overflow? : Bool := (18446744073709551615 <b (BitVec.toNatInt quotient))
  if (overflow? : Bool)
  then (true, 0x00000000000000000000000000000000#128, 0x0000000000000000#64)
  else (overflow?, quotient, remainder)

/-- Type quantifiers: size : Nat, List.elem size [1, 2, 4, 8] -/
def div_spec (size : Nat) (dst : (BitVec 128)) (src : (BitVec 64)) : (Bool × (BitVec 128) × (BitVec 64)) :=
  (match size with
  | 1 =>
    (let (elem0, elem1, elem2) : (Bool × (BitVec 16) × (BitVec 8)) :=
      (div_spec_8 (Sail.BitVec.truncate dst 16) (Sail.BitVec.truncate src 8))
    (elem0, (Sail.BitVec.zeroExtend elem1 128), (Sail.BitVec.zeroExtend elem2 64)))
  | 2 =>
    (let (elem0, elem1, elem2) : (Bool × (BitVec 32) × (BitVec 16)) :=
      (div_spec_16 (Sail.BitVec.truncate dst 32) (Sail.BitVec.truncate src 16))
    (elem0, (Sail.BitVec.zeroExtend elem1 128), (Sail.BitVec.zeroExtend elem2 64)))
  | 4 =>
    (let (elem0, elem1, elem2) : (Bool × (BitVec 64) × (BitVec 32)) :=
      (div_spec_32 (Sail.BitVec.truncate dst 64) (Sail.BitVec.truncate src 32))
    (elem0, (Sail.BitVec.zeroExtend elem1 128), (Sail.BitVec.zeroExtend elem2 64)))
  | 8 => (div_spec_64 dst src)
  | _ => (false, 0x00000000000000000000000000000000#128, 0x0000000000000000#64) : (Bool × (BitVec 128) × (BitVec 64)))

def idiv_spec_8 (dst : (BitVec 16)) (src : (BitVec 8)) : (Bool × (BitVec 8) × (BitVec 8)) :=
  let dst_int : (sbits 16) := dst
  let src_int : (sbits 8) := src
  let quotient_int : (sbits 17) :=
    (bits_of_int (Int.tdiv (BitVec.toInt dst_int) (BitVec.toInt src_int)) 17)
  let remainder_int : (sbits 8) :=
    (bits_of_int (Int.tmod (BitVec.toInt dst_int) (BitVec.toInt src_int)) 8)
  let overflow? : Bool :=
    (((BitVec.toInt quotient_int) <b (Neg.neg 128)) || ((127 <b (BitVec.toInt quotient_int)) : Bool))
  if (overflow? : Bool)
  then (true, 0x00#8, 0x00#8)
  else
    (let quotient : (BitVec 8) := (Sail.BitVec.truncate quotient_int 8)
    let remainder : (BitVec 8) := remainder_int
    (overflow?, quotient, remainder))

def idiv_spec_16 (dst : (BitVec 32)) (src : (BitVec 16)) : (Bool × (BitVec 16) × (BitVec 16)) :=
  let dst_int : (sbits 32) := dst
  let src_int : (sbits 16) := src
  let quotient_int : (sbits 33) :=
    (bits_of_int (Int.tdiv (BitVec.toInt dst_int) (BitVec.toInt src_int)) 33)
  let remainder_int : (sbits 16) :=
    (bits_of_int (Int.tmod (BitVec.toInt dst_int) (BitVec.toInt src_int)) 16)
  let overflow? : Bool :=
    (((BitVec.toInt quotient_int) <b (Neg.neg 32768)) || ((32767 <b (BitVec.toInt quotient_int)) : Bool))
  if (overflow? : Bool)
  then (true, 0x0000#16, 0x0000#16)
  else
    (let quotient : (BitVec 16) := (Sail.BitVec.truncate quotient_int 16)
    let remainder : (BitVec 16) := remainder_int
    (overflow?, quotient, remainder))

def idiv_spec_32 (dst : (BitVec 64)) (src : (BitVec 32)) : (Bool × (BitVec 32) × (BitVec 32)) :=
  let dst_int : (sbits 64) := dst
  let src_int : (sbits 32) := src
  let quotient_int : (sbits 65) :=
    (bits_of_int (Int.tdiv (BitVec.toInt dst_int) (BitVec.toInt src_int)) 65)
  let remainder_int : (sbits 32) :=
    (bits_of_int (Int.tmod (BitVec.toInt dst_int) (BitVec.toInt src_int)) 32)
  let overflow? : Bool :=
    (((BitVec.toInt quotient_int) <b (Neg.neg 2147483648)) || ((2147483647 <b (BitVec.toInt
          quotient_int)) : Bool))
  if (overflow? : Bool)
  then (true, 0x00000000#32, 0x00000000#32)
  else
    (let quotient : (BitVec 32) := (Sail.BitVec.truncate quotient_int 32)
    let remainder : (BitVec 32) := remainder_int
    (overflow?, quotient, remainder))

def idiv_spec_64 (dst : (BitVec 128)) (src : (BitVec 64)) : (Bool × (BitVec 64) × (BitVec 64)) :=
  let dst_int : (sbits 128) := dst
  let src_int : (sbits 64) := src
  let quotient_int : (sbits 129) :=
    (bits_of_int (Int.tdiv (BitVec.toInt dst_int) (BitVec.toInt src_int)) 129)
  let remainder_int : (sbits 64) :=
    (bits_of_int (Int.tmod (BitVec.toInt dst_int) (BitVec.toInt src_int)) 64)
  let overflow? : Bool :=
    (((BitVec.toInt quotient_int) <b (Neg.neg 9223372036854775808)) || ((9223372036854775807 <b (BitVec.toInt
          quotient_int)) : Bool))
  if (overflow? : Bool)
  then (true, 0x0000000000000000#64, 0x0000000000000000#64)
  else
    (let quotient : (BitVec 64) := (Sail.BitVec.truncate quotient_int 64)
    let remainder : (BitVec 64) := remainder_int
    (overflow?, quotient, remainder))

/-- Type quantifiers: size : Nat, List.elem size [1, 2, 4, 8] -/
def idiv_spec (size : Nat) (dst : (BitVec 128)) (src : (BitVec 64)) : (Bool × (BitVec 64) × (BitVec 64)) :=
  (match size with
  | 1 =>
    (let (elem0, elem1, elem2) : (Bool × (BitVec 8) × (BitVec 8)) :=
      (idiv_spec_8 (Sail.BitVec.truncate dst 16) (Sail.BitVec.truncate src 8))
    (elem0, (Sail.BitVec.zeroExtend elem1 64), (Sail.BitVec.zeroExtend elem2 64)))
  | 2 =>
    (let (elem0, elem1, elem2) : (Bool × (BitVec 16) × (BitVec 16)) :=
      (idiv_spec_16 (Sail.BitVec.truncate dst 32) (Sail.BitVec.truncate src 16))
    (elem0, (Sail.BitVec.zeroExtend elem1 64), (Sail.BitVec.zeroExtend elem2 64)))
  | 4 =>
    (let (elem0, elem1, elem2) : (Bool × (BitVec 32) × (BitVec 32)) :=
      (idiv_spec_32 (Sail.BitVec.truncate dst 64) (Sail.BitVec.truncate src 32))
    (elem0, (Sail.BitVec.zeroExtend elem1 64), (Sail.BitVec.zeroExtend elem2 64)))
  | 8 => (idiv_spec_64 dst src)
  | _ => (false, 0x0000000000000000#64, 0x0000000000000000#64) : (Bool × (BitVec 64) × (BitVec 64)))

