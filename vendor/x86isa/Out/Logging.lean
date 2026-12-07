import Out.Prelude
import Out.Registers

set_option maxHeartbeats 1_000_000_000
set_option maxRecDepth 1_000_000
set_option linter.unusedVariables false
set_option match.ignoreUnusedAlts true
set_option backward.do.legacy true  -- kraken-refinement post-processing (T4)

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

def printState (_ : Unit) : SailM Unit := do
  (pure (x86_print_bits "rax = " (← (rgfi 0))))
  (pure (x86_print_bits "rbx = " (← (rgfi 3))))
  (pure (x86_print_bits "rcx = " (← (rgfi 1))))
  (pure (x86_print_bits "rdx = " (← (rgfi 2))))
  (pure (x86_print_bits "rsi = " (← (rgfi 6))))
  (pure (x86_print_bits "rdi = " (← (rgfi 7))))
  (pure (x86_print_bits "rbp = " (← (rgfi 5))))
  (pure (x86_print_bits "rsp = " (← (rgfi 4))))
  (pure (x86_print_bits "r8 = " (← (rgfi 8))))
  (pure (x86_print_bits "r9 = " (← (rgfi 9))))
  (pure (x86_print_bits "r10 = " (← (rgfi 10))))
  (pure (x86_print_bits "r11 = " (← (rgfi 11))))
  (pure (x86_print_bits "r12 = " (← (rgfi 12))))
  (pure (x86_print_bits "r13 = " (← (rgfi 13))))
  (pure (x86_print_bits "r14 = " (← (rgfi 14))))
  (pure (x86_print_bits "r15 = " (← (rgfi 15))))
  (pure (x86_print_bits "rflags = " (← readReg rflags)))
  (pure (x86_print_bits "rip = " (← (read_rip ()))))

def log_rflags_write (_ : Unit) : SailM Unit := do
  (pure (x86_print_bits "rflags = " (← readReg rflags)))

