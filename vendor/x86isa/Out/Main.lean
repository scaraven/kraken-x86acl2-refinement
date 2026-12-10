import Out.Flow
import Out.Prelude
import Out.Structures
import Out.Registers
import Out.RegisterAccessors
import Out.OpcodeExt
import Out.Init
import Out.Logging
import Out.Step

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

def initialise_64_bit_mode (_ : Unit) : SailM Unit := do
  let msr0 ← do (read_msr 0)
  let efer := (Mk_ia32_eferbits (Sail.BitVec.extractLsb msr0 11 0))
  let new_efer := (_update_ia32_eferbits_lma efer 1#1)
  (write_msr 0 (Sail.BitVec.updateSubrange msr0 11 0 new_efer))
  writeReg seg_hidden_attrs (vectorUpdate (← readReg seg_hidden_attrs) 1
    (_update_code_segment_descriptor_attributesbits_l
      (Mk_code_segment_descriptor_attributesbits
        (GetElem?.getElem! (← readReg seg_hidden_attrs) 1)) 1#1))

/-- Type quantifiers: arg1 : Int -/
def __SetConfig (arg0 : String) (arg1 : Int) : SailM Unit := do
  let merge_var := (arg0, arg1)
  match merge_var with
  | ("rip", value) => (write_rip (get_slice_int 48 value 0))
  | ("rax", value) => (write_rgfi 0 (get_slice_int 64 value 0))
  | ("rbx", value) => (write_rgfi 3 (get_slice_int 64 value 0))
  | ("rcx", value) => (write_rgfi 1 (get_slice_int 64 value 0))
  | ("rdx", value) => (write_rgfi 2 (get_slice_int 64 value 0))
  | ("rsi", value) => (write_rgfi 6 (get_slice_int 64 value 0))
  | ("rdi", value) => (write_rgfi 7 (get_slice_int 64 value 0))
  | ("rsp", value) => (write_rgfi 4 (get_slice_int 64 value 0))
  | ("rbp", value) => (write_rgfi 5 (get_slice_int 64 value 0))
  | ("r8", value) => (write_rgfi 8 (get_slice_int 64 value 0))
  | ("r9", value) => (write_rgfi 9 (get_slice_int 64 value 0))
  | ("r10", value) => (write_rgfi 10 (get_slice_int 64 value 0))
  | ("r11", value) => (write_rgfi 11 (get_slice_int 64 value 0))
  | ("r12", value) => (write_rgfi 12 (get_slice_int 64 value 0))
  | ("r13", value) => (write_rgfi 13 (get_slice_int 64 value 0))
  | ("r14", value) => (write_rgfi 14 (get_slice_int 64 value 0))
  | ("r15", value) => (write_rgfi 15 (get_slice_int 64 value 0))
  | ("rflags", value) =>
    (do
      writeReg rflags (Mk_rflagsbits (get_slice_int 32 value 0))
      if ((← readReg log_register_writes) : Bool)
      then (log_rflags_write ())
      else (pure ()))
  | ("cr4", value) => writeReg ctrs (vectorUpdate (← readReg ctrs) 4 (get_slice_int 64 value 0))
  | ("app_view", value) => writeReg app_view (value != 0)
  | ("log_register_writes", value) => writeReg log_register_writes (value != 0)
  | ("ha", value) => writeReg haltAddrReg (get_slice_int 48 value 0)
  | ("set64bit", value) => (initialise_64_bit_mode ())
  | (c, _) => sailThrow ((Emsg (HAppend.hAppend "Unrecognised config " c)))

/-- Type quantifiers: count : Int, k_ex1110699_ : Bool, k_ex1110698_ : Bool -/
def x86_step_print_halt (haltAddr : (BitVec 48)) (printEachStep : Bool) (printCount : Bool) (count : Int) : SailM Bool := do
  if (((← (read_rip ())) == haltAddr) : Bool)
  then (pure true)
  else
    (do
      (x86_fetch_decode_execute ())
      if (printEachStep : Bool)
      then (printState ())
      else (pure ())
      let _ : Unit :=
        if (printCount : Bool)
        then (print_int "Steps = " (count +i 1))
        else ()
      (pure false))

/-- Type quantifiers: count : Int, k_ex1110703_ : Bool, k_ex1110702_ : Bool, maxSteps : Int -/
def x86_run_halt (haltAddr : (BitVec 48)) (maxSteps : Int) (printEachStep : Bool) (printCount : Bool) (count : Int) : SailM Int := SailME.run do
  if ((maxSteps ≤b 0) : Bool)
  then SailME.throw (count : Int)
  else
    sailTryCatchE ((do
        let halt? ← (( do (x86_step_print_halt haltAddr printEachStep printCount (count +i 1)) ) :
          SailME Int Bool )
        if (halt? : Bool)
        then SailME.throw (count : Int)
        else
          SailME.throw (← do
              (x86_run_halt haltAddr (maxSteps -i 1) printEachStep printCount (count +i 1))))) (fun the_exception => 
      match the_exception with
        | .Emsg msg =>
          (do
            let _ : Unit := (print_endline msg)
            SailME.throw (count : Int))
        | e => sailThrow (e))
termination_by (let (_, maxSteps, _, _, _) := (haltAddr, maxSteps, printEachStep, printCount, count)
maxSteps).toNat

def sail_main (_ : Unit) : SailM Unit := do
  let _ : Unit := (initialize_model ())
  let steps ← do
    (x86_run_halt (← readReg haltAddrReg) 10000 (! (← readReg log_register_writes)) false 0)
  (pure (print_int "Steps = " steps))

