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

/-- Type quantifiers: idx : Nat, 0 ≤ idx ∧ idx ≤ 15 -/
def read_gpr (idx : Nat) : SailM (BitVec 64) := do
  match idx with
  | 0 => readReg rax
  | 1 => readReg rcx
  | 2 => readReg rdx
  | 3 => readReg rbx
  | 4 => readReg rsp
  | 5 => readReg rbp
  | 6 => readReg rsi
  | 7 => readReg rdi
  | 8 => readReg r8
  | 9 => readReg r9
  | 10 => readReg r10
  | 11 => readReg r11
  | 12 => readReg r12
  | 13 => readReg r13
  | 14 => readReg r14
  | _ => readReg r15

/-- Type quantifiers: regNum : Int -/
def rgfi (regNum : Int) : SailM (BitVec 64) := do
  (assert ((0 ≤b regNum) && (regNum <b 16)) "register_accessors.sail:6.36-6.37")
  (pure (regval_from_reg (← (read_gpr regNum))))

/-- Type quantifiers: k_n : Int -/
def x86_print_bits (s : String) (b : (BitVec k_n)) : Unit :=
  (print_endline (HAppend.hAppend s (BitVec.toFormatted b)))

/-- Type quantifiers: idx : Nat, 0 ≤ idx ∧ idx ≤ 15 -/
def log_gpr_write (idx : Nat) : SailM Unit := do
  match idx with
  | 0 => (pure (x86_print_bits "rax = " (← (rgfi 0))))
  | 1 => (pure (x86_print_bits "rcx = " (← (rgfi 1))))
  | 2 => (pure (x86_print_bits "rdx = " (← (rgfi 2))))
  | 3 => (pure (x86_print_bits "rbx = " (← (rgfi 3))))
  | 4 => (pure (x86_print_bits "rsp = " (← (rgfi 4))))
  | 5 => (pure (x86_print_bits "rbp = " (← (rgfi 5))))
  | 6 => (pure (x86_print_bits "rsi = " (← (rgfi 6))))
  | 7 => (pure (x86_print_bits "rdi = " (← (rgfi 7))))
  | 8 => (pure (x86_print_bits "r8 = " (← (rgfi 8))))
  | 9 => (pure (x86_print_bits "r9 = " (← (rgfi 9))))
  | 10 => (pure (x86_print_bits "r10 = " (← (rgfi 10))))
  | 11 => (pure (x86_print_bits "r11 = " (← (rgfi 11))))
  | 12 => (pure (x86_print_bits "r12 = " (← (rgfi 12))))
  | 13 => (pure (x86_print_bits "r13 = " (← (rgfi 13))))
  | 14 => (pure (x86_print_bits "r14 = " (← (rgfi 14))))
  | _ => (pure (x86_print_bits "r15 = " (← (rgfi 15))))

/-- Type quantifiers: idx : Nat, 0 ≤ idx ∧ idx ≤ 15 -/
def write_gpr (idx : Nat) (value : (BitVec 64)) : SailM Unit := do
  match idx with
  | 0 => writeReg rax value
  | 1 => writeReg rcx value
  | 2 => writeReg rdx value
  | 3 => writeReg rbx value
  | 4 => writeReg rsp value
  | 5 => writeReg rbp value
  | 6 => writeReg rsi value
  | 7 => writeReg rdi value
  | 8 => writeReg r8 value
  | 9 => writeReg r9 value
  | 10 => writeReg r10 value
  | 11 => writeReg r11 value
  | 12 => writeReg r12 value
  | 13 => writeReg r13 value
  | 14 => writeReg r14 value
  | _ => writeReg r15 value
  if ((← readReg log_register_writes) : Bool)
  then (log_gpr_write idx)
  else (pure ())

