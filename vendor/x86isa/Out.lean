import Out.Prelude
import Out.Structures
import Out.Registers
import Out.Main
import Out.Main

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

def initialize_registers (_ : Unit) : SailM Unit := do
  writeReg app_view (← (undefined_bool ()))
  writeReg marking_view (← (undefined_bool ()))
  writeReg implicit_supervisor_access (← (undefined_bool ()))
  writeReg inhibit_interrupts_one_instruction (← (undefined_bool ()))
  writeReg enable_peripherals (← (undefined_bool ()))
  writeReg handle_exceptions (← (undefined_bool ()))
  writeReg log_register_writes (← (undefined_bool ()))
  writeReg ms_reg (← (undefined_bool ()))
  writeReg fault_reg (← (undefined_bool ()))
  writeReg rflags (← (undefined_rflagsbits ()))
  writeReg rip (← (undefined_bitvector 64))
  writeReg rax (← (undefined_bitvector 64))
  writeReg rbx (← (undefined_bitvector 64))
  writeReg rcx (← (undefined_bitvector 64))
  writeReg rdx (← (undefined_bitvector 64))
  writeReg rsi (← (undefined_bitvector 64))
  writeReg rdi (← (undefined_bitvector 64))
  writeReg rsp (← (undefined_bitvector 64))
  writeReg rbp (← (undefined_bitvector 64))
  writeReg r8 (← (undefined_bitvector 64))
  writeReg r9 (← (undefined_bitvector 64))
  writeReg r10 (← (undefined_bitvector 64))
  writeReg r11 (← (undefined_bitvector 64))
  writeReg r12 (← (undefined_bitvector 64))
  writeReg r13 (← (undefined_bitvector 64))
  writeReg r14 (← (undefined_bitvector 64))
  writeReg r15 (← (undefined_bitvector 64))
  writeReg msrs (← (undefined_vector 7 (← (undefined_bitvector 64))))
  writeReg seg_visibles (← (undefined_vector 6 (← (undefined_bitvector 16))))
  writeReg seg_hidden_attrs (← (undefined_vector 6 (← (undefined_bitvector 16))))
  writeReg seg_hidden_bases (← (undefined_vector 6 (← (undefined_bitvector 64))))
  writeReg seg_hidden_limits (← (undefined_vector 6 (← (undefined_bitvector 32))))
  writeReg zmms (← (undefined_vector 32 (← (undefined_bitvector 512))))
  writeReg ctrs (← (undefined_vector 17 (← (undefined_bitvector 64))))
  writeReg strs (← (undefined_vector 2 (← (undefined_bitvector 80))))
  writeReg ssr_visibles (← (undefined_vector 2 (← (undefined_bitvector 16))))
  writeReg ssr_hidden_bases (← (undefined_vector 2 (← (undefined_bitvector 64))))
  writeReg ssr_hidden_limits (← (undefined_vector 2 (← (undefined_bitvector 32))))
  writeReg ssr_hidden_attrs (← (undefined_vector 2 (← (undefined_bitvector 16))))
  writeReg haltAddrReg (← (undefined_bitvector 48))

def sail_model_init (x_0 : Unit) : SailM Unit := do
  (initialize_registers ())

end Out.Functions

open Out
open Out.Functions

def main (_ : List String) : IO UInt32 := do
  letI : SailChoice := ⟨trivialChoiceSource⟩  -- kraken-refinement post-processing (T2)
  main_of_sail_main default (sail_model_init >=> sail_main)
