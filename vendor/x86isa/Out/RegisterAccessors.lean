import Out.Prelude
import Out.RegisterTypes
import Out.Registers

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

/-- Type quantifiers: regNum : Int -/
def write_rgfi (regNum : Int) (regval_to_write : (BitVec 64)) : SailM Unit := do
  (assert ((0 ≤b regNum) && (regNum <b 16)) "register_accessors.sail:12.36-12.37")
  (write_gpr regNum (regval_into_reg regval_to_write))

def log_rip_write (_ : Unit) : SailM Unit := do
  (pure (x86_print_bits "rip = " (← (read_rip ()))))

def write_rip (value : (BitVec 48)) : SailM Unit := do
  writeReg rip (regval_into_reg (Sail.BitVec.signExtend value 64))
  if ((← readReg log_register_writes) : Bool)
  then (log_rip_write ())
  else (pure ())

/-- Type quantifiers: idx : Nat, 0 ≤ idx ∧ idx ≤ 6 -/
def write_msr (idx : Nat) (value : (BitVec 64)) : SailM Unit := do
  writeReg msrs (vectorUpdate (← readReg msrs) idx value)

