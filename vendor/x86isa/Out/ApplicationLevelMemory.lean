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

def rvm08 (addr : (BitVec 48)) : SailM (BitVec 8) := do
  if ((← (canonical_address_p (BitVec.toInt addr))) : Bool)
  then (memi (Sail.BitVec.zeroExtend addr 64))
  else (x86_model_error "rvm08")

def wvm08 (addr : (BitVec 48)) (sailval : (BitVec 8)) : SailM Unit := do
  if ((← (canonical_address_p (BitVec.toInt addr))) : Bool)
  then (bang_memi (Sail.BitVec.zeroExtend addr 64) sailval)
  else (x86_model_error "wvm08")

