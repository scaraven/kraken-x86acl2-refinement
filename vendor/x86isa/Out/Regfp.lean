import Sail
import Out.Defs
import Out.SpecializationV1
import Out.FakeReal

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

def undefined_read_kind (_ : Unit) : SailM read_kind := do
  (internal_pick
    [Read_plain, Read_reserve, Read_acquire, Read_exclusive, Read_exclusive_acquire, Read_stream, Read_ifetch, Read_RISCV_acquire, Read_RISCV_strong_acquire, Read_RISCV_reserved, Read_RISCV_reserved_acquire, Read_RISCV_reserved_strong_acquire, Read_X86_locked])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 12 -/
def read_kind_of_num (arg_ : Nat) : read_kind :=
  match arg_ with
  | 0 => Read_plain
  | 1 => Read_reserve
  | 2 => Read_acquire
  | 3 => Read_exclusive
  | 4 => Read_exclusive_acquire
  | 5 => Read_stream
  | 6 => Read_ifetch
  | 7 => Read_RISCV_acquire
  | 8 => Read_RISCV_strong_acquire
  | 9 => Read_RISCV_reserved
  | 10 => Read_RISCV_reserved_acquire
  | 11 => Read_RISCV_reserved_strong_acquire
  | _ => Read_X86_locked

def num_of_read_kind (arg_ : read_kind) : Int :=
  match arg_ with
  | .Read_plain => 0
  | .Read_reserve => 1
  | .Read_acquire => 2
  | .Read_exclusive => 3
  | .Read_exclusive_acquire => 4
  | .Read_stream => 5
  | .Read_ifetch => 6
  | .Read_RISCV_acquire => 7
  | .Read_RISCV_strong_acquire => 8
  | .Read_RISCV_reserved => 9
  | .Read_RISCV_reserved_acquire => 10
  | .Read_RISCV_reserved_strong_acquire => 11
  | .Read_X86_locked => 12

def undefined_write_kind (_ : Unit) : SailM write_kind := do
  (internal_pick
    [Write_plain, Write_conditional, Write_release, Write_exclusive, Write_exclusive_release, Write_RISCV_release, Write_RISCV_strong_release, Write_RISCV_conditional, Write_RISCV_conditional_release, Write_RISCV_conditional_strong_release, Write_X86_locked])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 10 -/
def write_kind_of_num (arg_ : Nat) : write_kind :=
  match arg_ with
  | 0 => Write_plain
  | 1 => Write_conditional
  | 2 => Write_release
  | 3 => Write_exclusive
  | 4 => Write_exclusive_release
  | 5 => Write_RISCV_release
  | 6 => Write_RISCV_strong_release
  | 7 => Write_RISCV_conditional
  | 8 => Write_RISCV_conditional_release
  | 9 => Write_RISCV_conditional_strong_release
  | _ => Write_X86_locked

def num_of_write_kind (arg_ : write_kind) : Int :=
  match arg_ with
  | .Write_plain => 0
  | .Write_conditional => 1
  | .Write_release => 2
  | .Write_exclusive => 3
  | .Write_exclusive_release => 4
  | .Write_RISCV_release => 5
  | .Write_RISCV_strong_release => 6
  | .Write_RISCV_conditional => 7
  | .Write_RISCV_conditional_release => 8
  | .Write_RISCV_conditional_strong_release => 9
  | .Write_X86_locked => 10

def undefined_a64_barrier_domain (_ : Unit) : SailM a64_barrier_domain := do
  (internal_pick [A64_FullShare, A64_InnerShare, A64_OuterShare, A64_NonShare])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 3 -/
def a64_barrier_domain_of_num (arg_ : Nat) : a64_barrier_domain :=
  match arg_ with
  | 0 => A64_FullShare
  | 1 => A64_InnerShare
  | 2 => A64_OuterShare
  | _ => A64_NonShare

def num_of_a64_barrier_domain (arg_ : a64_barrier_domain) : Int :=
  match arg_ with
  | .A64_FullShare => 0
  | .A64_InnerShare => 1
  | .A64_OuterShare => 2
  | .A64_NonShare => 3

def undefined_a64_barrier_type (_ : Unit) : SailM a64_barrier_type := do
  (internal_pick [A64_barrier_all, A64_barrier_LD, A64_barrier_ST])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 2 -/
def a64_barrier_type_of_num (arg_ : Nat) : a64_barrier_type :=
  match arg_ with
  | 0 => A64_barrier_all
  | 1 => A64_barrier_LD
  | _ => A64_barrier_ST

def num_of_a64_barrier_type (arg_ : a64_barrier_type) : Int :=
  match arg_ with
  | .A64_barrier_all => 0
  | .A64_barrier_LD => 1
  | .A64_barrier_ST => 2

def undefined_trans_kind (_ : Unit) : SailM trans_kind := do
  (internal_pick [Transaction_start, Transaction_commit, Transaction_abort])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 2 -/
def trans_kind_of_num (arg_ : Nat) : trans_kind :=
  match arg_ with
  | 0 => Transaction_start
  | 1 => Transaction_commit
  | _ => Transaction_abort

def num_of_trans_kind (arg_ : trans_kind) : Int :=
  match arg_ with
  | .Transaction_start => 0
  | .Transaction_commit => 1
  | .Transaction_abort => 2

def undefined_cache_op_kind (_ : Unit) : SailM cache_op_kind := do
  (internal_pick
    [Cache_op_D_IVAC, Cache_op_D_ISW, Cache_op_D_CSW, Cache_op_D_CISW, Cache_op_D_ZVA, Cache_op_D_CVAC, Cache_op_D_CVAU, Cache_op_D_CIVAC, Cache_op_I_IALLUIS, Cache_op_I_IALLU, Cache_op_I_IVAU])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 10 -/
def cache_op_kind_of_num (arg_ : Nat) : cache_op_kind :=
  match arg_ with
  | 0 => Cache_op_D_IVAC
  | 1 => Cache_op_D_ISW
  | 2 => Cache_op_D_CSW
  | 3 => Cache_op_D_CISW
  | 4 => Cache_op_D_ZVA
  | 5 => Cache_op_D_CVAC
  | 6 => Cache_op_D_CVAU
  | 7 => Cache_op_D_CIVAC
  | 8 => Cache_op_I_IALLUIS
  | 9 => Cache_op_I_IALLU
  | _ => Cache_op_I_IVAU

def num_of_cache_op_kind (arg_ : cache_op_kind) : Int :=
  match arg_ with
  | .Cache_op_D_IVAC => 0
  | .Cache_op_D_ISW => 1
  | .Cache_op_D_CSW => 2
  | .Cache_op_D_CISW => 3
  | .Cache_op_D_ZVA => 4
  | .Cache_op_D_CVAC => 5
  | .Cache_op_D_CVAU => 6
  | .Cache_op_D_CIVAC => 7
  | .Cache_op_I_IALLUIS => 8
  | .Cache_op_I_IALLU => 9
  | .Cache_op_I_IVAU => 10

