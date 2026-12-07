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

/-- Type quantifiers: lin_addr_2 : Int, lin_addr : Int -/
def same_page (lin_addr : Int) (lin_addr_2 : Int) : Bool :=
  ((lin_addr == lin_addr_2) || (true && ((logtail_int 12 lin_addr) == (logtail_int 12 lin_addr_2))))

/-- Type quantifiers: lin_addr_2 : Int, lin_addr : Int -/
def same_page_offset (lin_addr : Int) (lin_addr_2 : Int) : Bool :=
  ((loghead_int 12 lin_addr) == (loghead_int 12 lin_addr_2))

def la_to_pa (lin_addr : (BitVec 48)) (r_w_x : String) : SailM (BitVec 52) := do
  (assert ((← (canonical_address_p (BitVec.toInt lin_addr))) && (! (← readReg app_view))) "./paging.sail:415.71-415.72")
  (ia32e_la_to_pa lin_addr r_w_x)

