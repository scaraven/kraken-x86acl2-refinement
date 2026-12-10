import Out.Flow
import Out.Prelude
import Out.Structures
import Out.OpcodeExt
import Out.MemoryAccessors
import Out.TopLevelMemory
import Out.DecodingAndSpecUtils
import Out.ArithAndLogic
import Out.Move
import Out.DispatchMacros
import Out.PrefixModrmSibDecoding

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

def first_three_byte_opcode_execute (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (mandatory_prefix : (BitVec 8)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let v_263 := opcode
  if ((eq_bits_nat v_263 0) : Bool)
  then
    (do
      if ((mandatory_prefix == 0x00#8) : Bool)
      then
        (do
          (chk_exc_fn ":LEGACY" ":TYPE-4" [":SSSE3"] proc_mode prefixes rex_byte opcode modr_m sib)
          if (((feature_flags_fn [":SSSE3"]) == 0) : Bool)
          then (x86_fault "(:UD)")
          else (pure ())
          (x86_model_error "Opcode Unimplemented in x86isa!"))
      else
        (do
          if ((mandatory_prefix == 0x66#8) : Bool)
          then
            (do
              (chk_exc_fn ":LEGACY" ":TYPE-4" [":SSSE3"] proc_mode prefixes rex_byte opcode modr_m
                sib)
              if (((feature_flags_fn [":SSSE3"]) == 0) : Bool)
              then (x86_fault "(:UD)")
              else (pure ())
              (x86_model_error "Opcode Unimplemented in x86isa!"))
          else (x86_fault "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))
  else
    (do
      if ((eq_bits_nat v_263 1) : Bool)
      then
        (do
          if ((mandatory_prefix == 0x00#8) : Bool)
          then
            (do
              (chk_exc_fn ":LEGACY" ":TYPE-4" [":SSSE3"] proc_mode prefixes rex_byte opcode modr_m
                sib)
              if (((feature_flags_fn [":SSSE3"]) == 0) : Bool)
              then (x86_fault "(:UD)")
              else (pure ())
              (x86_model_error "Opcode Unimplemented in x86isa!"))
          else
            (do
              if ((mandatory_prefix == 0x66#8) : Bool)
              then
                (do
                  (chk_exc_fn ":LEGACY" ":TYPE-4" [":SSSE3"] proc_mode prefixes rex_byte opcode
                    modr_m sib)
                  if (((feature_flags_fn [":SSSE3"]) == 0) : Bool)
                  then (x86_fault "(:UD)")
                  else (pure ())
                  (x86_model_error "Opcode Unimplemented in x86isa!"))
              else
                (x86_fault "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))
      else
        (do
          if ((eq_bits_nat v_263 2) : Bool)
          then
            (do
              if ((mandatory_prefix == 0x00#8) : Bool)
              then
                (do
                  (chk_exc_fn ":LEGACY" ":TYPE-4" [":SSSE3"] proc_mode prefixes rex_byte opcode
                    modr_m sib)
                  if (((feature_flags_fn [":SSSE3"]) == 0) : Bool)
                  then (x86_fault "(:UD)")
                  else (pure ())
                  (x86_model_error "Opcode Unimplemented in x86isa!"))
              else
                (do
                  if ((mandatory_prefix == 0x66#8) : Bool)
                  then
                    (do
                      (chk_exc_fn ":LEGACY" ":TYPE-4" [":SSSE3"] proc_mode prefixes rex_byte opcode
                        modr_m sib)
                      if (((feature_flags_fn [":SSSE3"]) == 0) : Bool)
                      then (x86_fault "(:UD)")
                      else (pure ())
                      (x86_model_error "Opcode Unimplemented in x86isa!"))
                  else
                    (x86_fault
                      "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))
          else
            (do
              if ((eq_bits_nat v_263 3) : Bool)
              then
                (do
                  if ((mandatory_prefix == 0x00#8) : Bool)
                  then
                    (do
                      (chk_exc_fn ":LEGACY" ":TYPE-4" [":SSSE3"] proc_mode prefixes rex_byte opcode
                        modr_m sib)
                      if (((feature_flags_fn [":SSSE3"]) == 0) : Bool)
                      then (x86_fault "(:UD)")
                      else (pure ())
                      (x86_model_error "Opcode Unimplemented in x86isa!"))
                  else
                    (do
                      if ((mandatory_prefix == 0x66#8) : Bool)
                      then
                        (do
                          (chk_exc_fn ":LEGACY" ":TYPE-4" [":SSSE3"] proc_mode prefixes rex_byte
                            opcode modr_m sib)
                          if (((feature_flags_fn [":SSSE3"]) == 0) : Bool)
                          then (x86_fault "(:UD)")
                          else (pure ())
                          (x86_model_error "Opcode Unimplemented in x86isa!"))
                      else
                        (x86_fault
                          "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))
              else
                (do
                  if ((eq_bits_nat v_263 4) : Bool)
                  then
                    (do
                      if ((mandatory_prefix == 0x00#8) : Bool)
                      then
                        (do
                          (chk_exc_fn ":LEGACY" ":TYPE-4" [":SSSE3"] proc_mode prefixes rex_byte
                            opcode modr_m sib)
                          if (((feature_flags_fn [":SSSE3"]) == 0) : Bool)
                          then (x86_fault "(:UD)")
                          else (pure ())
                          (x86_model_error "Opcode Unimplemented in x86isa!"))
                      else
                        (do
                          if ((mandatory_prefix == 0x66#8) : Bool)
                          then
                            (do
                              (chk_exc_fn ":LEGACY" ":TYPE-4" [":SSSE3"] proc_mode prefixes rex_byte
                                opcode modr_m sib)
                              if (((feature_flags_fn [":SSSE3"]) == 0) : Bool)
                              then (x86_fault "(:UD)")
                              else (pure ())
                              (x86_model_error "Opcode Unimplemented in x86isa!"))
                          else
                            (x86_fault
                              "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))
                  else
                    (do
                      if ((eq_bits_nat v_263 5) : Bool)
                      then
                        (do
                          if ((mandatory_prefix == 0x00#8) : Bool)
                          then
                            (do
                              (chk_exc_fn ":LEGACY" ":TYPE-4" [":SSSE3"] proc_mode prefixes rex_byte
                                opcode modr_m sib)
                              if (((feature_flags_fn [":SSSE3"]) == 0) : Bool)
                              then (x86_fault "(:UD)")
                              else (pure ())
                              (x86_model_error "Opcode Unimplemented in x86isa!"))
                          else
                            (do
                              if ((mandatory_prefix == 0x66#8) : Bool)
                              then
                                (do
                                  (chk_exc_fn ":LEGACY" ":TYPE-4" [":SSSE3"] proc_mode prefixes
                                    rex_byte opcode modr_m sib)
                                  if (((feature_flags_fn [":SSSE3"]) == 0) : Bool)
                                  then (x86_fault "(:UD)")
                                  else (pure ())
                                  (x86_model_error "Opcode Unimplemented in x86isa!"))
                              else
                                (x86_fault
                                  "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))
                      else
                        (do
                          if ((eq_bits_nat v_263 6) : Bool)
                          then
                            (do
                              if ((mandatory_prefix == 0x00#8) : Bool)
                              then
                                (do
                                  (chk_exc_fn ":LEGACY" ":TYPE-4" [":SSSE3"] proc_mode prefixes
                                    rex_byte opcode modr_m sib)
                                  if (((feature_flags_fn [":SSSE3"]) == 0) : Bool)
                                  then (x86_fault "(:UD)")
                                  else (pure ())
                                  (x86_model_error "Opcode Unimplemented in x86isa!"))
                              else
                                (do
                                  if ((mandatory_prefix == 0x66#8) : Bool)
                                  then
                                    (do
                                      (chk_exc_fn ":LEGACY" ":TYPE-4" [":SSSE3"] proc_mode prefixes
                                        rex_byte opcode modr_m sib)
                                      if (((feature_flags_fn [":SSSE3"]) == 0) : Bool)
                                      then (x86_fault "(:UD)")
                                      else (pure ())
                                      (x86_model_error "Opcode Unimplemented in x86isa!"))
                                  else
                                    (x86_fault
                                      "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))
                          else
                            (do
                              if ((eq_bits_nat v_263 7) : Bool)
                              then
                                (do
                                  if ((mandatory_prefix == 0x00#8) : Bool)
                                  then
                                    (do
                                      (chk_exc_fn ":LEGACY" ":TYPE-4" [":SSSE3"] proc_mode prefixes
                                        rex_byte opcode modr_m sib)
                                      if (((feature_flags_fn [":SSSE3"]) == 0) : Bool)
                                      then (x86_fault "(:UD)")
                                      else (pure ())
                                      (x86_model_error "Opcode Unimplemented in x86isa!"))
                                  else
                                    (do
                                      if ((mandatory_prefix == 0x66#8) : Bool)
                                      then
                                        (do
                                          (chk_exc_fn ":LEGACY" ":TYPE-4" [":SSSE3"] proc_mode
                                            prefixes rex_byte opcode modr_m sib)
                                          if (((feature_flags_fn [":SSSE3"]) == 0) : Bool)
                                          then (x86_fault "(:UD)")
                                          else (pure ())
                                          (x86_model_error "Opcode Unimplemented in x86isa!"))
                                      else
                                        (x86_fault
                                          "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))
                              else
                                (do
                                  if ((eq_bits_nat v_263 8) : Bool)
                                  then
                                    (do
                                      if ((mandatory_prefix == 0x00#8) : Bool)
                                      then
                                        (do
                                          (chk_exc_fn ":LEGACY" ":TYPE-4" [":SSSE3"] proc_mode
                                            prefixes rex_byte opcode modr_m sib)
                                          if (((feature_flags_fn [":SSSE3"]) == 0) : Bool)
                                          then (x86_fault "(:UD)")
                                          else (pure ())
                                          (x86_model_error "Opcode Unimplemented in x86isa!"))
                                      else
                                        (do
                                          if ((mandatory_prefix == 0x66#8) : Bool)
                                          then
                                            (do
                                              (chk_exc_fn ":LEGACY" ":TYPE-4" [":SSSE3"] proc_mode
                                                prefixes rex_byte opcode modr_m sib)
                                              if (((feature_flags_fn [":SSSE3"]) == 0) : Bool)
                                              then (x86_fault "(:UD)")
                                              else (pure ())
                                              (x86_model_error "Opcode Unimplemented in x86isa!"))
                                          else
                                            (x86_fault
                                              "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))
                                  else
                                    (do
                                      if ((eq_bits_nat v_263 9) : Bool)
                                      then
                                        (do
                                          if ((mandatory_prefix == 0x00#8) : Bool)
                                          then
                                            (do
                                              (chk_exc_fn ":LEGACY" ":TYPE-4" [":SSSE3"] proc_mode
                                                prefixes rex_byte opcode modr_m sib)
                                              if (((feature_flags_fn [":SSSE3"]) == 0) : Bool)
                                              then (x86_fault "(:UD)")
                                              else (pure ())
                                              (x86_model_error "Opcode Unimplemented in x86isa!"))
                                          else
                                            (do
                                              if ((mandatory_prefix == 0x66#8) : Bool)
                                              then
                                                (do
                                                  (chk_exc_fn ":LEGACY" ":TYPE-4" [":SSSE3"]
                                                    proc_mode prefixes rex_byte opcode modr_m sib)
                                                  if (((feature_flags_fn [":SSSE3"]) == 0) : Bool)
                                                  then (x86_fault "(:UD)")
                                                  else (pure ())
                                                  (x86_model_error "Opcode Unimplemented in x86isa!"))
                                              else
                                                (x86_fault
                                                  "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))
                                      else
                                        (do
                                          if ((eq_bits_nat v_263 10) : Bool)
                                          then
                                            (do
                                              if ((mandatory_prefix == 0x00#8) : Bool)
                                              then
                                                (do
                                                  (chk_exc_fn ":LEGACY" ":TYPE-4" [":SSSE3"]
                                                    proc_mode prefixes rex_byte opcode modr_m sib)
                                                  if (((feature_flags_fn [":SSSE3"]) == 0) : Bool)
                                                  then (x86_fault "(:UD)")
                                                  else (pure ())
                                                  (x86_model_error "Opcode Unimplemented in x86isa!"))
                                              else
                                                (do
                                                  if ((mandatory_prefix == 0x66#8) : Bool)
                                                  then
                                                    (do
                                                      (chk_exc_fn ":LEGACY" ":TYPE-4" [":SSSE3"]
                                                        proc_mode prefixes rex_byte opcode modr_m
                                                        sib)
                                                      if (((feature_flags_fn [":SSSE3"]) == 0) : Bool)
                                                      then (x86_fault "(:UD)")
                                                      else (pure ())
                                                      (x86_model_error
                                                        "Opcode Unimplemented in x86isa!"))
                                                  else
                                                    (x86_fault
                                                      "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))
                                          else
                                            (do
                                              if ((eq_bits_nat v_263 11) : Bool)
                                              then
                                                (do
                                                  if ((mandatory_prefix == 0x00#8) : Bool)
                                                  then
                                                    (do
                                                      (chk_exc_fn ":LEGACY" ":TYPE-4" [":SSSE3"]
                                                        proc_mode prefixes rex_byte opcode modr_m
                                                        sib)
                                                      if (((feature_flags_fn [":SSSE3"]) == 0) : Bool)
                                                      then (x86_fault "(:UD)")
                                                      else (pure ())
                                                      (x86_model_error
                                                        "Opcode Unimplemented in x86isa!"))
                                                  else
                                                    (do
                                                      if ((mandatory_prefix == 0x66#8) : Bool)
                                                      then
                                                        (do
                                                          (chk_exc_fn ":LEGACY" ":TYPE-4" [":SSSE3"]
                                                            proc_mode prefixes rex_byte opcode
                                                            modr_m sib)
                                                          if (((feature_flags_fn [":SSSE3"]) == 0) : Bool)
                                                          then (x86_fault "(:UD)")
                                                          else (pure ())
                                                          (x86_model_error
                                                            "Opcode Unimplemented in x86isa!"))
                                                      else
                                                        (x86_fault
                                                          "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))
                                              else
                                                (do
                                                  if ((eq_bits_nat v_263 16) : Bool)
                                                  then
                                                    (do
                                                      if ((mandatory_prefix == 0x66#8) : Bool)
                                                      then
                                                        (do
                                                          (chk_exc_fn ":LEGACY" ":TYPE-4"
                                                            [":SSE4.1"] proc_mode prefixes rex_byte
                                                            opcode modr_m sib)
                                                          if (((feature_flags_fn [":SSE4.1"]) == 0) : Bool)
                                                          then (x86_fault "(:UD)")
                                                          else (pure ())
                                                          (x86_model_error
                                                            "Opcode Unimplemented in x86isa!"))
                                                      else
                                                        (x86_fault
                                                          "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                  else
                                                    (do
                                                      if ((eq_bits_nat v_263 20) : Bool)
                                                      then
                                                        (do
                                                          if ((mandatory_prefix == 0x66#8) : Bool)
                                                          then
                                                            (do
                                                              (chk_exc_fn ":LEGACY" ":TYPE-4"
                                                                [":SSE4.1"] proc_mode prefixes
                                                                rex_byte opcode modr_m sib)
                                                              if (((feature_flags_fn [":SSE4.1"]) == 0) : Bool)
                                                              then (x86_fault "(:UD)")
                                                              else (pure ())
                                                              (x86_model_error
                                                                "Opcode Unimplemented in x86isa!"))
                                                          else
                                                            (x86_fault
                                                              "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                      else
                                                        (do
                                                          if ((eq_bits_nat v_263 21) : Bool)
                                                          then
                                                            (do
                                                              if ((mandatory_prefix == 0x66#8) : Bool)
                                                              then
                                                                (do
                                                                  (chk_exc_fn ":LEGACY" ":TYPE-4"
                                                                    [":SSE4.1"] proc_mode prefixes
                                                                    rex_byte opcode modr_m sib)
                                                                  if (((feature_flags_fn [":SSE4.1"]) == 0) : Bool)
                                                                  then (x86_fault "(:UD)")
                                                                  else (pure ())
                                                                  (x86_model_error
                                                                    "Opcode Unimplemented in x86isa!"))
                                                              else
                                                                (x86_fault
                                                                  "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                          else
                                                            (do
                                                              if ((eq_bits_nat v_263 23) : Bool)
                                                              then
                                                                (do
                                                                  if ((mandatory_prefix == 0x66#8) : Bool)
                                                                  then
                                                                    (do
                                                                      (chk_exc_fn ":LEGACY"
                                                                        ":TYPE-4" [":SSE4.1"]
                                                                        proc_mode prefixes rex_byte
                                                                        opcode modr_m sib)
                                                                      if (((feature_flags_fn
                                                                             [":SSE4.1"]) == 0) : Bool)
                                                                      then (x86_fault "(:UD)")
                                                                      else (pure ())
                                                                      (x86_model_error
                                                                        "Opcode Unimplemented in x86isa!"))
                                                                  else
                                                                    (x86_fault
                                                                      "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                              else
                                                                (do
                                                                  if ((eq_bits_nat v_263 28) : Bool)
                                                                  then
                                                                    (do
                                                                      if ((mandatory_prefix == 0x00#8) : Bool)
                                                                      then
                                                                        (do
                                                                          (chk_exc_fn ":LEGACY"
                                                                            ":TYPE-4" [":SSSE3"]
                                                                            proc_mode prefixes
                                                                            rex_byte opcode modr_m
                                                                            sib)
                                                                          if (((feature_flags_fn
                                                                                 [":SSSE3"]) == 0) : Bool)
                                                                          then (x86_fault "(:UD)")
                                                                          else (pure ())
                                                                          (x86_model_error
                                                                            "Opcode Unimplemented in x86isa!"))
                                                                      else
                                                                        (do
                                                                          if ((mandatory_prefix == 0x66#8) : Bool)
                                                                          then
                                                                            (do
                                                                              (chk_exc_fn ":LEGACY"
                                                                                ":TYPE-4" [":SSSE3"]
                                                                                proc_mode prefixes
                                                                                rex_byte opcode
                                                                                modr_m sib)
                                                                              if (((feature_flags_fn
                                                                                     [":SSSE3"]) == 0) : Bool)
                                                                              then
                                                                                (x86_fault "(:UD)")
                                                                              else (pure ())
                                                                              (x86_model_error
                                                                                "Opcode Unimplemented in x86isa!"))
                                                                          else
                                                                            (x86_fault
                                                                              "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))
                                                                  else
                                                                    (do
                                                                      if ((eq_bits_nat v_263 29) : Bool)
                                                                      then
                                                                        (do
                                                                          if ((mandatory_prefix == 0x00#8) : Bool)
                                                                          then
                                                                            (do
                                                                              (chk_exc_fn ":LEGACY"
                                                                                ":TYPE-4" [":SSSE3"]
                                                                                proc_mode prefixes
                                                                                rex_byte opcode
                                                                                modr_m sib)
                                                                              if (((feature_flags_fn
                                                                                     [":SSSE3"]) == 0) : Bool)
                                                                              then
                                                                                (x86_fault "(:UD)")
                                                                              else (pure ())
                                                                              (x86_model_error
                                                                                "Opcode Unimplemented in x86isa!"))
                                                                          else
                                                                            (do
                                                                              if ((mandatory_prefix == 0x66#8) : Bool)
                                                                              then
                                                                                (do
                                                                                  (chk_exc_fn
                                                                                    ":LEGACY"
                                                                                    ":TYPE-4"
                                                                                    [":SSSE3"]
                                                                                    proc_mode
                                                                                    prefixes
                                                                                    rex_byte opcode
                                                                                    modr_m sib)
                                                                                  if (((feature_flags_fn
                                                                                         [":SSSE3"]) == 0) : Bool)
                                                                                  then
                                                                                    (x86_fault
                                                                                      "(:UD)")
                                                                                  else (pure ())
                                                                                  (x86_model_error
                                                                                    "Opcode Unimplemented in x86isa!"))
                                                                              else
                                                                                (x86_fault
                                                                                  "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))
                                                                      else
                                                                        (do
                                                                          if ((eq_bits_nat v_263 30) : Bool)
                                                                          then
                                                                            (do
                                                                              if ((mandatory_prefix == 0x00#8) : Bool)
                                                                              then
                                                                                (do
                                                                                  (chk_exc_fn
                                                                                    ":LEGACY"
                                                                                    ":TYPE-4"
                                                                                    [":SSSE3"]
                                                                                    proc_mode
                                                                                    prefixes
                                                                                    rex_byte opcode
                                                                                    modr_m sib)
                                                                                  if (((feature_flags_fn
                                                                                         [":SSSE3"]) == 0) : Bool)
                                                                                  then
                                                                                    (x86_fault
                                                                                      "(:UD)")
                                                                                  else (pure ())
                                                                                  (x86_model_error
                                                                                    "Opcode Unimplemented in x86isa!"))
                                                                              else
                                                                                (do
                                                                                  if ((mandatory_prefix == 0x66#8) : Bool)
                                                                                  then
                                                                                    (do
                                                                                      (chk_exc_fn
                                                                                        ":LEGACY"
                                                                                        ":TYPE-4"
                                                                                        [":SSSE3"]
                                                                                        proc_mode
                                                                                        prefixes
                                                                                        rex_byte
                                                                                        opcode
                                                                                        modr_m sib)
                                                                                      if (((feature_flags_fn
                                                                                             [":SSSE3"]) == 0) : Bool)
                                                                                      then
                                                                                        (x86_fault
                                                                                          "(:UD)")
                                                                                      else (pure ())
                                                                                      (x86_model_error
                                                                                        "Opcode Unimplemented in x86isa!"))
                                                                                  else
                                                                                    (x86_fault
                                                                                      "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))
                                                                          else
                                                                            (do
                                                                              if ((eq_bits_nat v_263
                                                                                   32) : Bool)
                                                                              then
                                                                                (do
                                                                                  if (((! ((_get_modr_m_mod
                                                                                             modr_m) == 0b11#2)) && (mandatory_prefix == 0x66#8)) : Bool)
                                                                                  then
                                                                                    (do
                                                                                      (chk_exc_fn
                                                                                        ":LEGACY"
                                                                                        ":TYPE-5"
                                                                                        [":AVX2"]
                                                                                        proc_mode
                                                                                        prefixes
                                                                                        rex_byte
                                                                                        opcode
                                                                                        modr_m sib)
                                                                                      if (((feature_flags_fn
                                                                                             [":SSE4.1"]) == 0) : Bool)
                                                                                      then
                                                                                        (x86_fault
                                                                                          "(:UD)")
                                                                                      else (pure ())
                                                                                      (x86_model_error
                                                                                        "Opcode Unimplemented in x86isa!"))
                                                                                  else
                                                                                    (do
                                                                                      if ((((_get_modr_m_mod
                                                                                               modr_m) == 0b11#2) && (mandatory_prefix == 0x66#8)) : Bool)
                                                                                      then
                                                                                        (do
                                                                                          (chk_exc_fn
                                                                                            ":LEGACY"
                                                                                            ":TYPE-5"
                                                                                            [":AVX2"]
                                                                                            proc_mode
                                                                                            prefixes
                                                                                            rex_byte
                                                                                            opcode
                                                                                            modr_m
                                                                                            sib)
                                                                                          if (((feature_flags_fn
                                                                                                 [":SSE4.1"]) == 0) : Bool)
                                                                                          then
                                                                                            (x86_fault
                                                                                              "(:UD)")
                                                                                          else
                                                                                            (pure ())
                                                                                          (x86_model_error
                                                                                            "Opcode Unimplemented in x86isa!"))
                                                                                      else
                                                                                        (x86_fault
                                                                                          "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))
                                                                              else
                                                                                (do
                                                                                  if ((eq_bits_nat
                                                                                       v_263 33) : Bool)
                                                                                  then
                                                                                    (do
                                                                                      if (((! ((_get_modr_m_mod
                                                                                                 modr_m) == 0b11#2)) && (mandatory_prefix == 0x66#8)) : Bool)
                                                                                      then
                                                                                        (do
                                                                                          (chk_exc_fn
                                                                                            ":LEGACY"
                                                                                            ":TYPE-5"
                                                                                            [":AVX2"]
                                                                                            proc_mode
                                                                                            prefixes
                                                                                            rex_byte
                                                                                            opcode
                                                                                            modr_m
                                                                                            sib)
                                                                                          if (((feature_flags_fn
                                                                                                 [":SSE4.1"]) == 0) : Bool)
                                                                                          then
                                                                                            (x86_fault
                                                                                              "(:UD)")
                                                                                          else
                                                                                            (pure ())
                                                                                          (x86_model_error
                                                                                            "Opcode Unimplemented in x86isa!"))
                                                                                      else
                                                                                        (do
                                                                                          if ((((_get_modr_m_mod
                                                                                                   modr_m) == 0b11#2) && (mandatory_prefix == 0x66#8)) : Bool)
                                                                                          then
                                                                                            (do
                                                                                              (chk_exc_fn
                                                                                                ":LEGACY"
                                                                                                ":TYPE-5"
                                                                                                [":AVX2"]
                                                                                                proc_mode
                                                                                                prefixes
                                                                                                rex_byte
                                                                                                opcode
                                                                                                modr_m
                                                                                                sib)
                                                                                              if (((feature_flags_fn
                                                                                                     [":SSE4.1"]) == 0) : Bool)
                                                                                              then
                                                                                                (x86_fault
                                                                                                  "(:UD)")
                                                                                              else
                                                                                                (pure ())
                                                                                              (x86_model_error
                                                                                                "Opcode Unimplemented in x86isa!"))
                                                                                          else
                                                                                            (x86_fault
                                                                                              "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))
                                                                                  else
                                                                                    (do
                                                                                      if ((eq_bits_nat
                                                                                           v_263 34) : Bool)
                                                                                      then
                                                                                        (do
                                                                                          if (((! ((_get_modr_m_mod
                                                                                                     modr_m) == 0b11#2)) && (mandatory_prefix == 0x66#8)) : Bool)
                                                                                          then
                                                                                            (do
                                                                                              (chk_exc_fn
                                                                                                ":LEGACY"
                                                                                                ":TYPE-5"
                                                                                                [":AVX2"]
                                                                                                proc_mode
                                                                                                prefixes
                                                                                                rex_byte
                                                                                                opcode
                                                                                                modr_m
                                                                                                sib)
                                                                                              if (((feature_flags_fn
                                                                                                     [":SSE4.1"]) == 0) : Bool)
                                                                                              then
                                                                                                (x86_fault
                                                                                                  "(:UD)")
                                                                                              else
                                                                                                (pure ())
                                                                                              (x86_model_error
                                                                                                "Opcode Unimplemented in x86isa!"))
                                                                                          else
                                                                                            (do
                                                                                              if ((((_get_modr_m_mod
                                                                                                       modr_m) == 0b11#2) && (mandatory_prefix == 0x66#8)) : Bool)
                                                                                              then
                                                                                                (do
                                                                                                  (chk_exc_fn
                                                                                                    ":LEGACY"
                                                                                                    ":TYPE-5"
                                                                                                    [":AVX2"]
                                                                                                    proc_mode
                                                                                                    prefixes
                                                                                                    rex_byte
                                                                                                    opcode
                                                                                                    modr_m
                                                                                                    sib)
                                                                                                  if (((feature_flags_fn
                                                                                                         [":SSE4.1"]) == 0) : Bool)
                                                                                                  then
                                                                                                    (x86_fault
                                                                                                      "(:UD)")
                                                                                                  else
                                                                                                    (pure ())
                                                                                                  (x86_model_error
                                                                                                    "Opcode Unimplemented in x86isa!"))
                                                                                              else
                                                                                                (x86_fault
                                                                                                  "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))
                                                                                      else
                                                                                        (do
                                                                                          if ((eq_bits_nat
                                                                                               v_263
                                                                                               35) : Bool)
                                                                                          then
                                                                                            (do
                                                                                              if (((! ((_get_modr_m_mod
                                                                                                         modr_m) == 0b11#2)) && (mandatory_prefix == 0x66#8)) : Bool)
                                                                                              then
                                                                                                (do
                                                                                                  (chk_exc_fn
                                                                                                    ":LEGACY"
                                                                                                    ":TYPE-5"
                                                                                                    [":AVX2"]
                                                                                                    proc_mode
                                                                                                    prefixes
                                                                                                    rex_byte
                                                                                                    opcode
                                                                                                    modr_m
                                                                                                    sib)
                                                                                                  if (((feature_flags_fn
                                                                                                         [":SSE4.1"]) == 0) : Bool)
                                                                                                  then
                                                                                                    (x86_fault
                                                                                                      "(:UD)")
                                                                                                  else
                                                                                                    (pure ())
                                                                                                  (x86_model_error
                                                                                                    "Opcode Unimplemented in x86isa!"))
                                                                                              else
                                                                                                (do
                                                                                                  if ((((_get_modr_m_mod
                                                                                                           modr_m) == 0b11#2) && (mandatory_prefix == 0x66#8)) : Bool)
                                                                                                  then
                                                                                                    (do
                                                                                                      (chk_exc_fn
                                                                                                        ":LEGACY"
                                                                                                        ":TYPE-5"
                                                                                                        [":AVX2"]
                                                                                                        proc_mode
                                                                                                        prefixes
                                                                                                        rex_byte
                                                                                                        opcode
                                                                                                        modr_m
                                                                                                        sib)
                                                                                                      if (((feature_flags_fn
                                                                                                             [":SSE4.1"]) == 0) : Bool)
                                                                                                      then
                                                                                                        (x86_fault
                                                                                                          "(:UD)")
                                                                                                      else
                                                                                                        (pure ())
                                                                                                      (x86_model_error
                                                                                                        "Opcode Unimplemented in x86isa!"))
                                                                                                  else
                                                                                                    (x86_fault
                                                                                                      "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))
                                                                                          else
                                                                                            (do
                                                                                              if ((eq_bits_nat
                                                                                                   v_263
                                                                                                   36) : Bool)
                                                                                              then
                                                                                                (do
                                                                                                  if (((! ((_get_modr_m_mod
                                                                                                             modr_m) == 0b11#2)) && (mandatory_prefix == 0x66#8)) : Bool)
                                                                                                  then
                                                                                                    (do
                                                                                                      (chk_exc_fn
                                                                                                        ":LEGACY"
                                                                                                        ":TYPE-5"
                                                                                                        [":SSE4.1"]
                                                                                                        proc_mode
                                                                                                        prefixes
                                                                                                        rex_byte
                                                                                                        opcode
                                                                                                        modr_m
                                                                                                        sib)
                                                                                                      if (((feature_flags_fn
                                                                                                             [":SSE4.1"]) == 0) : Bool)
                                                                                                      then
                                                                                                        (x86_fault
                                                                                                          "(:UD)")
                                                                                                      else
                                                                                                        (pure ())
                                                                                                      (x86_model_error
                                                                                                        "Opcode Unimplemented in x86isa!"))
                                                                                                  else
                                                                                                    (do
                                                                                                      if ((((_get_modr_m_mod
                                                                                                               modr_m) == 0b11#2) && (mandatory_prefix == 0x66#8)) : Bool)
                                                                                                      then
                                                                                                        (do
                                                                                                          (chk_exc_fn
                                                                                                            ":LEGACY"
                                                                                                            ":TYPE-5"
                                                                                                            [":SSE4.1"]
                                                                                                            proc_mode
                                                                                                            prefixes
                                                                                                            rex_byte
                                                                                                            opcode
                                                                                                            modr_m
                                                                                                            sib)
                                                                                                          if (((feature_flags_fn
                                                                                                                 [":SSE4.1"]) == 0) : Bool)
                                                                                                          then
                                                                                                            (x86_fault
                                                                                                              "(:UD)")
                                                                                                          else
                                                                                                            (pure ())
                                                                                                          (x86_model_error
                                                                                                            "Opcode Unimplemented in x86isa!"))
                                                                                                      else
                                                                                                        (x86_fault
                                                                                                          "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))
                                                                                              else
                                                                                                (do
                                                                                                  if ((eq_bits_nat
                                                                                                       v_263
                                                                                                       37) : Bool)
                                                                                                  then
                                                                                                    (do
                                                                                                      if (((! ((_get_modr_m_mod
                                                                                                                 modr_m) == 0b11#2)) && (mandatory_prefix == 0x66#8)) : Bool)
                                                                                                      then
                                                                                                        (do
                                                                                                          (chk_exc_fn
                                                                                                            ":LEGACY"
                                                                                                            ":TYPE-5"
                                                                                                            [":SSE4.1"]
                                                                                                            proc_mode
                                                                                                            prefixes
                                                                                                            rex_byte
                                                                                                            opcode
                                                                                                            modr_m
                                                                                                            sib)
                                                                                                          if (((feature_flags_fn
                                                                                                                 [":SSE4.1"]) == 0) : Bool)
                                                                                                          then
                                                                                                            (x86_fault
                                                                                                              "(:UD)")
                                                                                                          else
                                                                                                            (pure ())
                                                                                                          (x86_model_error
                                                                                                            "Opcode Unimplemented in x86isa!"))
                                                                                                      else
                                                                                                        (do
                                                                                                          if ((((_get_modr_m_mod
                                                                                                                   modr_m) == 0b11#2) && (mandatory_prefix == 0x66#8)) : Bool)
                                                                                                          then
                                                                                                            (do
                                                                                                              (chk_exc_fn
                                                                                                                ":LEGACY"
                                                                                                                ":TYPE-5"
                                                                                                                [":SSE4.1"]
                                                                                                                proc_mode
                                                                                                                prefixes
                                                                                                                rex_byte
                                                                                                                opcode
                                                                                                                modr_m
                                                                                                                sib)
                                                                                                              if (((feature_flags_fn
                                                                                                                     [":SSE4.1"]) == 0) : Bool)
                                                                                                              then
                                                                                                                (x86_fault
                                                                                                                  "(:UD)")
                                                                                                              else
                                                                                                                (pure ())
                                                                                                              (x86_model_error
                                                                                                                "Opcode Unimplemented in x86isa!"))
                                                                                                          else
                                                                                                            (x86_fault
                                                                                                              "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))
                                                                                                  else
                                                                                                    (do
                                                                                                      if ((eq_bits_nat
                                                                                                           v_263
                                                                                                           40) : Bool)
                                                                                                      then
                                                                                                        (do
                                                                                                          if ((mandatory_prefix == 0x66#8) : Bool)
                                                                                                          then
                                                                                                            (do
                                                                                                              (chk_exc_fn
                                                                                                                ":LEGACY"
                                                                                                                ":TYPE-4"
                                                                                                                [":SSE4.1"]
                                                                                                                proc_mode
                                                                                                                prefixes
                                                                                                                rex_byte
                                                                                                                opcode
                                                                                                                modr_m
                                                                                                                sib)
                                                                                                              if (((feature_flags_fn
                                                                                                                     [":SSE4.1"]) == 0) : Bool)
                                                                                                              then
                                                                                                                (x86_fault
                                                                                                                  "(:UD)")
                                                                                                              else
                                                                                                                (pure ())
                                                                                                              (x86_model_error
                                                                                                                "Opcode Unimplemented in x86isa!"))
                                                                                                          else
                                                                                                            (x86_fault
                                                                                                              "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                                                                      else
                                                                                                        (do
                                                                                                          if ((eq_bits_nat
                                                                                                               v_263
                                                                                                               41) : Bool)
                                                                                                          then
                                                                                                            (do
                                                                                                              if ((mandatory_prefix == 0x66#8) : Bool)
                                                                                                              then
                                                                                                                (do
                                                                                                                  (chk_exc_fn
                                                                                                                    ":LEGACY"
                                                                                                                    ":TYPE-4"
                                                                                                                    [":SSE4.1"]
                                                                                                                    proc_mode
                                                                                                                    prefixes
                                                                                                                    rex_byte
                                                                                                                    opcode
                                                                                                                    modr_m
                                                                                                                    sib)
                                                                                                                  if (((feature_flags_fn
                                                                                                                         [":SSE4.1"]) == 0) : Bool)
                                                                                                                  then
                                                                                                                    (x86_fault
                                                                                                                      "(:UD)")
                                                                                                                  else
                                                                                                                    (pure ())
                                                                                                                  (x86_model_error
                                                                                                                    "Opcode Unimplemented in x86isa!"))
                                                                                                              else
                                                                                                                (x86_fault
                                                                                                                  "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                                                                          else
                                                                                                            (do
                                                                                                              if ((eq_bits_nat
                                                                                                                   v_263
                                                                                                                   42) : Bool)
                                                                                                              then
                                                                                                                (do
                                                                                                                  if ((mandatory_prefix == 0x66#8) : Bool)
                                                                                                                  then
                                                                                                                    (do
                                                                                                                      (chk_exc_fn
                                                                                                                        ":LEGACY"
                                                                                                                        ":TYPE-1"
                                                                                                                        [":SSE4.1"]
                                                                                                                        proc_mode
                                                                                                                        prefixes
                                                                                                                        rex_byte
                                                                                                                        opcode
                                                                                                                        modr_m
                                                                                                                        sib)
                                                                                                                      if ((((feature_flags_fn
                                                                                                                               [":SSE4.1"]) == 0) || ((_get_modr_m_mod
                                                                                                                               modr_m) == 0b11#2)) : Bool)
                                                                                                                      then
                                                                                                                        (x86_fault
                                                                                                                          "(:UD)")
                                                                                                                      else
                                                                                                                        (pure ())
                                                                                                                      (x86_model_error
                                                                                                                        "Opcode Unimplemented in x86isa!"))
                                                                                                                  else
                                                                                                                    (x86_fault
                                                                                                                      "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                                                                              else
                                                                                                                (do
                                                                                                                  if ((eq_bits_nat
                                                                                                                       v_263
                                                                                                                       43) : Bool)
                                                                                                                  then
                                                                                                                    (do
                                                                                                                      if ((mandatory_prefix == 0x66#8) : Bool)
                                                                                                                      then
                                                                                                                        (do
                                                                                                                          (chk_exc_fn
                                                                                                                            ":LEGACY"
                                                                                                                            ":TYPE-4"
                                                                                                                            [":SSE4.1"]
                                                                                                                            proc_mode
                                                                                                                            prefixes
                                                                                                                            rex_byte
                                                                                                                            opcode
                                                                                                                            modr_m
                                                                                                                            sib)
                                                                                                                          if (((feature_flags_fn
                                                                                                                                 [":SSE4.1"]) == 0) : Bool)
                                                                                                                          then
                                                                                                                            (x86_fault
                                                                                                                              "(:UD)")
                                                                                                                          else
                                                                                                                            (pure ())
                                                                                                                          (x86_model_error
                                                                                                                            "Opcode Unimplemented in x86isa!"))
                                                                                                                      else
                                                                                                                        (x86_fault
                                                                                                                          "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                                                                                  else
                                                                                                                    (do
                                                                                                                      if ((eq_bits_nat
                                                                                                                           v_263
                                                                                                                           48) : Bool)
                                                                                                                      then
                                                                                                                        (do
                                                                                                                          if (((! ((_get_modr_m_mod
                                                                                                                                     modr_m) == 0b11#2)) && (mandatory_prefix == 0x66#8)) : Bool)
                                                                                                                          then
                                                                                                                            (do
                                                                                                                              (chk_exc_fn
                                                                                                                                ":LEGACY"
                                                                                                                                ":TYPE-5"
                                                                                                                                [":AVX2"]
                                                                                                                                proc_mode
                                                                                                                                prefixes
                                                                                                                                rex_byte
                                                                                                                                opcode
                                                                                                                                modr_m
                                                                                                                                sib)
                                                                                                                              if (((feature_flags_fn
                                                                                                                                     [":SSE4.1"]) == 0) : Bool)
                                                                                                                              then
                                                                                                                                (x86_fault
                                                                                                                                  "(:UD)")
                                                                                                                              else
                                                                                                                                (pure ())
                                                                                                                              (x86_model_error
                                                                                                                                "Opcode Unimplemented in x86isa!"))
                                                                                                                          else
                                                                                                                            (do
                                                                                                                              if ((((_get_modr_m_mod
                                                                                                                                       modr_m) == 0b11#2) && (mandatory_prefix == 0x66#8)) : Bool)
                                                                                                                              then
                                                                                                                                (do
                                                                                                                                  (chk_exc_fn
                                                                                                                                    ":LEGACY"
                                                                                                                                    ":TYPE-5"
                                                                                                                                    [":AVX2"]
                                                                                                                                    proc_mode
                                                                                                                                    prefixes
                                                                                                                                    rex_byte
                                                                                                                                    opcode
                                                                                                                                    modr_m
                                                                                                                                    sib)
                                                                                                                                  if (((feature_flags_fn
                                                                                                                                         [":SSE4.1"]) == 0) : Bool)
                                                                                                                                  then
                                                                                                                                    (x86_fault
                                                                                                                                      "(:UD)")
                                                                                                                                  else
                                                                                                                                    (pure ())
                                                                                                                                  (x86_model_error
                                                                                                                                    "Opcode Unimplemented in x86isa!"))
                                                                                                                              else
                                                                                                                                (x86_fault
                                                                                                                                  "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))
                                                                                                                      else
                                                                                                                        (do
                                                                                                                          if ((eq_bits_nat
                                                                                                                               v_263
                                                                                                                               49) : Bool)
                                                                                                                          then
                                                                                                                            (do
                                                                                                                              if (((! ((_get_modr_m_mod
                                                                                                                                         modr_m) == 0b11#2)) && (mandatory_prefix == 0x66#8)) : Bool)
                                                                                                                              then
                                                                                                                                (do
                                                                                                                                  (chk_exc_fn
                                                                                                                                    ":LEGACY"
                                                                                                                                    ":TYPE-5"
                                                                                                                                    [":AVX2"]
                                                                                                                                    proc_mode
                                                                                                                                    prefixes
                                                                                                                                    rex_byte
                                                                                                                                    opcode
                                                                                                                                    modr_m
                                                                                                                                    sib)
                                                                                                                                  if (((feature_flags_fn
                                                                                                                                         [":SSE4.1"]) == 0) : Bool)
                                                                                                                                  then
                                                                                                                                    (x86_fault
                                                                                                                                      "(:UD)")
                                                                                                                                  else
                                                                                                                                    (pure ())
                                                                                                                                  (x86_model_error
                                                                                                                                    "Opcode Unimplemented in x86isa!"))
                                                                                                                              else
                                                                                                                                (do
                                                                                                                                  if ((((_get_modr_m_mod
                                                                                                                                           modr_m) == 0b11#2) && (mandatory_prefix == 0x66#8)) : Bool)
                                                                                                                                  then
                                                                                                                                    (do
                                                                                                                                      (chk_exc_fn
                                                                                                                                        ":LEGACY"
                                                                                                                                        ":TYPE-5"
                                                                                                                                        [":AVX2"]
                                                                                                                                        proc_mode
                                                                                                                                        prefixes
                                                                                                                                        rex_byte
                                                                                                                                        opcode
                                                                                                                                        modr_m
                                                                                                                                        sib)
                                                                                                                                      if (((feature_flags_fn
                                                                                                                                             [":SSE4.1"]) == 0) : Bool)
                                                                                                                                      then
                                                                                                                                        (x86_fault
                                                                                                                                          "(:UD)")
                                                                                                                                      else
                                                                                                                                        (pure ())
                                                                                                                                      (x86_model_error
                                                                                                                                        "Opcode Unimplemented in x86isa!"))
                                                                                                                                  else
                                                                                                                                    (x86_fault
                                                                                                                                      "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))
                                                                                                                          else
                                                                                                                            (do
                                                                                                                              if ((eq_bits_nat
                                                                                                                                   v_263
                                                                                                                                   50) : Bool)
                                                                                                                              then
                                                                                                                                (do
                                                                                                                                  if (((! ((_get_modr_m_mod
                                                                                                                                             modr_m) == 0b11#2)) && (mandatory_prefix == 0x66#8)) : Bool)
                                                                                                                                  then
                                                                                                                                    (do
                                                                                                                                      (chk_exc_fn
                                                                                                                                        ":LEGACY"
                                                                                                                                        ":TYPE-5"
                                                                                                                                        [":AVX2"]
                                                                                                                                        proc_mode
                                                                                                                                        prefixes
                                                                                                                                        rex_byte
                                                                                                                                        opcode
                                                                                                                                        modr_m
                                                                                                                                        sib)
                                                                                                                                      if (((feature_flags_fn
                                                                                                                                             [":SSE4.1"]) == 0) : Bool)
                                                                                                                                      then
                                                                                                                                        (x86_fault
                                                                                                                                          "(:UD)")
                                                                                                                                      else
                                                                                                                                        (pure ())
                                                                                                                                      (x86_model_error
                                                                                                                                        "Opcode Unimplemented in x86isa!"))
                                                                                                                                  else
                                                                                                                                    (do
                                                                                                                                      if ((((_get_modr_m_mod
                                                                                                                                               modr_m) == 0b11#2) && (mandatory_prefix == 0x66#8)) : Bool)
                                                                                                                                      then
                                                                                                                                        (do
                                                                                                                                          (chk_exc_fn
                                                                                                                                            ":LEGACY"
                                                                                                                                            ":TYPE-5"
                                                                                                                                            [":AVX2"]
                                                                                                                                            proc_mode
                                                                                                                                            prefixes
                                                                                                                                            rex_byte
                                                                                                                                            opcode
                                                                                                                                            modr_m
                                                                                                                                            sib)
                                                                                                                                          if (((feature_flags_fn
                                                                                                                                                 [":SSE4.1"]) == 0) : Bool)
                                                                                                                                          then
                                                                                                                                            (x86_fault
                                                                                                                                              "(:UD)")
                                                                                                                                          else
                                                                                                                                            (pure ())
                                                                                                                                          (x86_model_error
                                                                                                                                            "Opcode Unimplemented in x86isa!"))
                                                                                                                                      else
                                                                                                                                        (x86_fault
                                                                                                                                          "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))
                                                                                                                              else
                                                                                                                                (do
                                                                                                                                  if ((eq_bits_nat
                                                                                                                                       v_263
                                                                                                                                       51) : Bool)
                                                                                                                                  then
                                                                                                                                    (do
                                                                                                                                      if (((! ((_get_modr_m_mod
                                                                                                                                                 modr_m) == 0b11#2)) && (mandatory_prefix == 0x66#8)) : Bool)
                                                                                                                                      then
                                                                                                                                        (do
                                                                                                                                          (chk_exc_fn
                                                                                                                                            ":LEGACY"
                                                                                                                                            ":TYPE-5"
                                                                                                                                            [":AVX2"]
                                                                                                                                            proc_mode
                                                                                                                                            prefixes
                                                                                                                                            rex_byte
                                                                                                                                            opcode
                                                                                                                                            modr_m
                                                                                                                                            sib)
                                                                                                                                          if (((feature_flags_fn
                                                                                                                                                 [":SSE4.1"]) == 0) : Bool)
                                                                                                                                          then
                                                                                                                                            (x86_fault
                                                                                                                                              "(:UD)")
                                                                                                                                          else
                                                                                                                                            (pure ())
                                                                                                                                          (x86_model_error
                                                                                                                                            "Opcode Unimplemented in x86isa!"))
                                                                                                                                      else
                                                                                                                                        (do
                                                                                                                                          if ((((_get_modr_m_mod
                                                                                                                                                   modr_m) == 0b11#2) && (mandatory_prefix == 0x66#8)) : Bool)
                                                                                                                                          then
                                                                                                                                            (do
                                                                                                                                              (chk_exc_fn
                                                                                                                                                ":LEGACY"
                                                                                                                                                ":TYPE-5"
                                                                                                                                                [":AVX2"]
                                                                                                                                                proc_mode
                                                                                                                                                prefixes
                                                                                                                                                rex_byte
                                                                                                                                                opcode
                                                                                                                                                modr_m
                                                                                                                                                sib)
                                                                                                                                              if (((feature_flags_fn
                                                                                                                                                     [":SSE4.1"]) == 0) : Bool)
                                                                                                                                              then
                                                                                                                                                (x86_fault
                                                                                                                                                  "(:UD)")
                                                                                                                                              else
                                                                                                                                                (pure ())
                                                                                                                                              (x86_model_error
                                                                                                                                                "Opcode Unimplemented in x86isa!"))
                                                                                                                                          else
                                                                                                                                            (x86_fault
                                                                                                                                              "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))
                                                                                                                                  else
                                                                                                                                    (do
                                                                                                                                      if ((eq_bits_nat
                                                                                                                                           v_263
                                                                                                                                           52) : Bool)
                                                                                                                                      then
                                                                                                                                        (do
                                                                                                                                          if (((! ((_get_modr_m_mod
                                                                                                                                                     modr_m) == 0b11#2)) && (mandatory_prefix == 0x66#8)) : Bool)
                                                                                                                                          then
                                                                                                                                            (do
                                                                                                                                              (chk_exc_fn
                                                                                                                                                ":LEGACY"
                                                                                                                                                ":TYPE-5"
                                                                                                                                                [":AVX2"]
                                                                                                                                                proc_mode
                                                                                                                                                prefixes
                                                                                                                                                rex_byte
                                                                                                                                                opcode
                                                                                                                                                modr_m
                                                                                                                                                sib)
                                                                                                                                              if (((feature_flags_fn
                                                                                                                                                     [":SSE4.1"]) == 0) : Bool)
                                                                                                                                              then
                                                                                                                                                (x86_fault
                                                                                                                                                  "(:UD)")
                                                                                                                                              else
                                                                                                                                                (pure ())
                                                                                                                                              (x86_model_error
                                                                                                                                                "Opcode Unimplemented in x86isa!"))
                                                                                                                                          else
                                                                                                                                            (do
                                                                                                                                              if ((((_get_modr_m_mod
                                                                                                                                                       modr_m) == 0b11#2) && (mandatory_prefix == 0x66#8)) : Bool)
                                                                                                                                              then
                                                                                                                                                (do
                                                                                                                                                  (chk_exc_fn
                                                                                                                                                    ":LEGACY"
                                                                                                                                                    ":TYPE-5"
                                                                                                                                                    [":AVX2"]
                                                                                                                                                    proc_mode
                                                                                                                                                    prefixes
                                                                                                                                                    rex_byte
                                                                                                                                                    opcode
                                                                                                                                                    modr_m
                                                                                                                                                    sib)
                                                                                                                                                  if (((feature_flags_fn
                                                                                                                                                         [":SSE4.1"]) == 0) : Bool)
                                                                                                                                                  then
                                                                                                                                                    (x86_fault
                                                                                                                                                      "(:UD)")
                                                                                                                                                  else
                                                                                                                                                    (pure ())
                                                                                                                                                  (x86_model_error
                                                                                                                                                    "Opcode Unimplemented in x86isa!"))
                                                                                                                                              else
                                                                                                                                                (x86_fault
                                                                                                                                                  "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))
                                                                                                                                      else
                                                                                                                                        (do
                                                                                                                                          if ((eq_bits_nat
                                                                                                                                               v_263
                                                                                                                                               53) : Bool)
                                                                                                                                          then
                                                                                                                                            (do
                                                                                                                                              if (((! ((_get_modr_m_mod
                                                                                                                                                         modr_m) == 0b11#2)) && (mandatory_prefix == 0x66#8)) : Bool)
                                                                                                                                              then
                                                                                                                                                (do
                                                                                                                                                  (chk_exc_fn
                                                                                                                                                    ":LEGACY"
                                                                                                                                                    ":TYPE-5"
                                                                                                                                                    [":AVX2"]
                                                                                                                                                    proc_mode
                                                                                                                                                    prefixes
                                                                                                                                                    rex_byte
                                                                                                                                                    opcode
                                                                                                                                                    modr_m
                                                                                                                                                    sib)
                                                                                                                                                  if (((feature_flags_fn
                                                                                                                                                         [":SSE4.1"]) == 0) : Bool)
                                                                                                                                                  then
                                                                                                                                                    (x86_fault
                                                                                                                                                      "(:UD)")
                                                                                                                                                  else
                                                                                                                                                    (pure ())
                                                                                                                                                  (x86_model_error
                                                                                                                                                    "Opcode Unimplemented in x86isa!"))
                                                                                                                                              else
                                                                                                                                                (do
                                                                                                                                                  if ((((_get_modr_m_mod
                                                                                                                                                           modr_m) == 0b11#2) && (mandatory_prefix == 0x66#8)) : Bool)
                                                                                                                                                  then
                                                                                                                                                    (do
                                                                                                                                                      (chk_exc_fn
                                                                                                                                                        ":LEGACY"
                                                                                                                                                        ":TYPE-5"
                                                                                                                                                        [":AVX2"]
                                                                                                                                                        proc_mode
                                                                                                                                                        prefixes
                                                                                                                                                        rex_byte
                                                                                                                                                        opcode
                                                                                                                                                        modr_m
                                                                                                                                                        sib)
                                                                                                                                                      if (((feature_flags_fn
                                                                                                                                                             [":SSE4.1"]) == 0) : Bool)
                                                                                                                                                      then
                                                                                                                                                        (x86_fault
                                                                                                                                                          "(:UD)")
                                                                                                                                                      else
                                                                                                                                                        (pure ())
                                                                                                                                                      (x86_model_error
                                                                                                                                                        "Opcode Unimplemented in x86isa!"))
                                                                                                                                                  else
                                                                                                                                                    (x86_fault
                                                                                                                                                      "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))
                                                                                                                                          else
                                                                                                                                            (do
                                                                                                                                              if ((eq_bits_nat
                                                                                                                                                   v_263
                                                                                                                                                   55) : Bool)
                                                                                                                                              then
                                                                                                                                                (do
                                                                                                                                                  if ((mandatory_prefix == 0x66#8) : Bool)
                                                                                                                                                  then
                                                                                                                                                    (do
                                                                                                                                                      (chk_exc_fn
                                                                                                                                                        ":LEGACY"
                                                                                                                                                        ":TYPE-4"
                                                                                                                                                        [":SSE4.2"]
                                                                                                                                                        proc_mode
                                                                                                                                                        prefixes
                                                                                                                                                        rex_byte
                                                                                                                                                        opcode
                                                                                                                                                        modr_m
                                                                                                                                                        sib)
                                                                                                                                                      if (((feature_flags_fn
                                                                                                                                                             [":SSE4.2"]) == 0) : Bool)
                                                                                                                                                      then
                                                                                                                                                        (x86_fault
                                                                                                                                                          "(:UD)")
                                                                                                                                                      else
                                                                                                                                                        (pure ())
                                                                                                                                                      (x86_model_error
                                                                                                                                                        "Opcode Unimplemented in x86isa!"))
                                                                                                                                                  else
                                                                                                                                                    (x86_fault
                                                                                                                                                      "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                                                                                                              else
                                                                                                                                                (do
                                                                                                                                                  if ((eq_bits_nat
                                                                                                                                                       v_263
                                                                                                                                                       56) : Bool)
                                                                                                                                                  then
                                                                                                                                                    (do
                                                                                                                                                      if ((mandatory_prefix == 0x66#8) : Bool)
                                                                                                                                                      then
                                                                                                                                                        (do
                                                                                                                                                          (chk_exc_fn
                                                                                                                                                            ":LEGACY"
                                                                                                                                                            ":TYPE-4"
                                                                                                                                                            [":SSE4.1"]
                                                                                                                                                            proc_mode
                                                                                                                                                            prefixes
                                                                                                                                                            rex_byte
                                                                                                                                                            opcode
                                                                                                                                                            modr_m
                                                                                                                                                            sib)
                                                                                                                                                          if (((feature_flags_fn
                                                                                                                                                                 [":SSE4.1"]) == 0) : Bool)
                                                                                                                                                          then
                                                                                                                                                            (x86_fault
                                                                                                                                                              "(:UD)")
                                                                                                                                                          else
                                                                                                                                                            (pure ())
                                                                                                                                                          (x86_model_error
                                                                                                                                                            "Opcode Unimplemented in x86isa!"))
                                                                                                                                                      else
                                                                                                                                                        (x86_fault
                                                                                                                                                          "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                                                                                                                  else
                                                                                                                                                    (do
                                                                                                                                                      if ((eq_bits_nat
                                                                                                                                                           v_263
                                                                                                                                                           57) : Bool)
                                                                                                                                                      then
                                                                                                                                                        (do
                                                                                                                                                          if ((mandatory_prefix == 0x66#8) : Bool)
                                                                                                                                                          then
                                                                                                                                                            (do
                                                                                                                                                              (chk_exc_fn
                                                                                                                                                                ":LEGACY"
                                                                                                                                                                ":TYPE-4"
                                                                                                                                                                [":SSE4.1"]
                                                                                                                                                                proc_mode
                                                                                                                                                                prefixes
                                                                                                                                                                rex_byte
                                                                                                                                                                opcode
                                                                                                                                                                modr_m
                                                                                                                                                                sib)
                                                                                                                                                              if (((feature_flags_fn
                                                                                                                                                                     [":SSE4.1"]) == 0) : Bool)
                                                                                                                                                              then
                                                                                                                                                                (x86_fault
                                                                                                                                                                  "(:UD)")
                                                                                                                                                              else
                                                                                                                                                                (pure ())
                                                                                                                                                              (x86_model_error
                                                                                                                                                                "Opcode Unimplemented in x86isa!"))
                                                                                                                                                          else
                                                                                                                                                            (x86_fault
                                                                                                                                                              "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                                                                                                                      else
                                                                                                                                                        (do
                                                                                                                                                          if ((eq_bits_nat
                                                                                                                                                               v_263
                                                                                                                                                               58) : Bool)
                                                                                                                                                          then
                                                                                                                                                            (do
                                                                                                                                                              if ((mandatory_prefix == 0x66#8) : Bool)
                                                                                                                                                              then
                                                                                                                                                                (do
                                                                                                                                                                  (chk_exc_fn
                                                                                                                                                                    ":LEGACY"
                                                                                                                                                                    ":TYPE-4"
                                                                                                                                                                    [":SSE2"]
                                                                                                                                                                    proc_mode
                                                                                                                                                                    prefixes
                                                                                                                                                                    rex_byte
                                                                                                                                                                    opcode
                                                                                                                                                                    modr_m
                                                                                                                                                                    sib)
                                                                                                                                                                  if (((feature_flags_fn
                                                                                                                                                                         [":SSE4.1"]) == 0) : Bool)
                                                                                                                                                                  then
                                                                                                                                                                    (x86_fault
                                                                                                                                                                      "(:UD)")
                                                                                                                                                                  else
                                                                                                                                                                    (pure ())
                                                                                                                                                                  (x86_model_error
                                                                                                                                                                    "Opcode Unimplemented in x86isa!"))
                                                                                                                                                              else
                                                                                                                                                                (x86_fault
                                                                                                                                                                  "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                                                                                                                          else
                                                                                                                                                            (do
                                                                                                                                                              if ((eq_bits_nat
                                                                                                                                                                   v_263
                                                                                                                                                                   59) : Bool)
                                                                                                                                                              then
                                                                                                                                                                (do
                                                                                                                                                                  if ((mandatory_prefix == 0x66#8) : Bool)
                                                                                                                                                                  then
                                                                                                                                                                    (do
                                                                                                                                                                      (chk_exc_fn
                                                                                                                                                                        ":LEGACY"
                                                                                                                                                                        ":TYPE-4"
                                                                                                                                                                        [":SSE4.1"]
                                                                                                                                                                        proc_mode
                                                                                                                                                                        prefixes
                                                                                                                                                                        rex_byte
                                                                                                                                                                        opcode
                                                                                                                                                                        modr_m
                                                                                                                                                                        sib)
                                                                                                                                                                      if (((feature_flags_fn
                                                                                                                                                                             [":SSE4.1"]) == 0) : Bool)
                                                                                                                                                                      then
                                                                                                                                                                        (x86_fault
                                                                                                                                                                          "(:UD)")
                                                                                                                                                                      else
                                                                                                                                                                        (pure ())
                                                                                                                                                                      (x86_model_error
                                                                                                                                                                        "Opcode Unimplemented in x86isa!"))
                                                                                                                                                                  else
                                                                                                                                                                    (x86_fault
                                                                                                                                                                      "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                                                                                                                              else
                                                                                                                                                                (do
                                                                                                                                                                  if ((eq_bits_nat
                                                                                                                                                                       v_263
                                                                                                                                                                       60) : Bool)
                                                                                                                                                                  then
                                                                                                                                                                    (do
                                                                                                                                                                      if ((mandatory_prefix == 0x66#8) : Bool)
                                                                                                                                                                      then
                                                                                                                                                                        (do
                                                                                                                                                                          (chk_exc_fn
                                                                                                                                                                            ":LEGACY"
                                                                                                                                                                            ":TYPE-4"
                                                                                                                                                                            [":SSE4.1"]
                                                                                                                                                                            proc_mode
                                                                                                                                                                            prefixes
                                                                                                                                                                            rex_byte
                                                                                                                                                                            opcode
                                                                                                                                                                            modr_m
                                                                                                                                                                            sib)
                                                                                                                                                                          if (((feature_flags_fn
                                                                                                                                                                                 [":SSE4.1"]) == 0) : Bool)
                                                                                                                                                                          then
                                                                                                                                                                            (x86_fault
                                                                                                                                                                              "(:UD)")
                                                                                                                                                                          else
                                                                                                                                                                            (pure ())
                                                                                                                                                                          (x86_model_error
                                                                                                                                                                            "Opcode Unimplemented in x86isa!"))
                                                                                                                                                                      else
                                                                                                                                                                        (x86_fault
                                                                                                                                                                          "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                                                                                                                                  else
                                                                                                                                                                    (do
                                                                                                                                                                      if ((eq_bits_nat
                                                                                                                                                                           v_263
                                                                                                                                                                           61) : Bool)
                                                                                                                                                                      then
                                                                                                                                                                        (do
                                                                                                                                                                          if ((mandatory_prefix == 0x66#8) : Bool)
                                                                                                                                                                          then
                                                                                                                                                                            (do
                                                                                                                                                                              (chk_exc_fn
                                                                                                                                                                                ":LEGACY"
                                                                                                                                                                                ":TYPE-4"
                                                                                                                                                                                [":SSE4.1"]
                                                                                                                                                                                proc_mode
                                                                                                                                                                                prefixes
                                                                                                                                                                                rex_byte
                                                                                                                                                                                opcode
                                                                                                                                                                                modr_m
                                                                                                                                                                                sib)
                                                                                                                                                                              if (((feature_flags_fn
                                                                                                                                                                                     [":SSE4.1"]) == 0) : Bool)
                                                                                                                                                                              then
                                                                                                                                                                                (x86_fault
                                                                                                                                                                                  "(:UD)")
                                                                                                                                                                              else
                                                                                                                                                                                (pure ())
                                                                                                                                                                              (x86_model_error
                                                                                                                                                                                "Opcode Unimplemented in x86isa!"))
                                                                                                                                                                          else
                                                                                                                                                                            (x86_fault
                                                                                                                                                                              "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                                                                                                                                      else
                                                                                                                                                                        (do
                                                                                                                                                                          if ((eq_bits_nat
                                                                                                                                                                               v_263
                                                                                                                                                                               62) : Bool)
                                                                                                                                                                          then
                                                                                                                                                                            (do
                                                                                                                                                                              if ((mandatory_prefix == 0x66#8) : Bool)
                                                                                                                                                                              then
                                                                                                                                                                                (do
                                                                                                                                                                                  (chk_exc_fn
                                                                                                                                                                                    ":LEGACY"
                                                                                                                                                                                    ":TYPE-4"
                                                                                                                                                                                    [":SSE4.1"]
                                                                                                                                                                                    proc_mode
                                                                                                                                                                                    prefixes
                                                                                                                                                                                    rex_byte
                                                                                                                                                                                    opcode
                                                                                                                                                                                    modr_m
                                                                                                                                                                                    sib)
                                                                                                                                                                                  if (((feature_flags_fn
                                                                                                                                                                                         [":SSE4.1"]) == 0) : Bool)
                                                                                                                                                                                  then
                                                                                                                                                                                    (x86_fault
                                                                                                                                                                                      "(:UD)")
                                                                                                                                                                                  else
                                                                                                                                                                                    (pure ())
                                                                                                                                                                                  (x86_model_error
                                                                                                                                                                                    "Opcode Unimplemented in x86isa!"))
                                                                                                                                                                              else
                                                                                                                                                                                (x86_fault
                                                                                                                                                                                  "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                                                                                                                                          else
                                                                                                                                                                            (do
                                                                                                                                                                              if ((eq_bits_nat
                                                                                                                                                                                   v_263
                                                                                                                                                                                   63) : Bool)
                                                                                                                                                                              then
                                                                                                                                                                                (do
                                                                                                                                                                                  if ((mandatory_prefix == 0x66#8) : Bool)
                                                                                                                                                                                  then
                                                                                                                                                                                    (do
                                                                                                                                                                                      (chk_exc_fn
                                                                                                                                                                                        ":LEGACY"
                                                                                                                                                                                        ":TYPE-4"
                                                                                                                                                                                        [":SSE4.1"]
                                                                                                                                                                                        proc_mode
                                                                                                                                                                                        prefixes
                                                                                                                                                                                        rex_byte
                                                                                                                                                                                        opcode
                                                                                                                                                                                        modr_m
                                                                                                                                                                                        sib)
                                                                                                                                                                                      if (((feature_flags_fn
                                                                                                                                                                                             [":SSE4.1"]) == 0) : Bool)
                                                                                                                                                                                      then
                                                                                                                                                                                        (x86_fault
                                                                                                                                                                                          "(:UD)")
                                                                                                                                                                                      else
                                                                                                                                                                                        (pure ())
                                                                                                                                                                                      (x86_model_error
                                                                                                                                                                                        "Opcode Unimplemented in x86isa!"))
                                                                                                                                                                                  else
                                                                                                                                                                                    (x86_fault
                                                                                                                                                                                      "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                                                                                                                                              else
                                                                                                                                                                                (do
                                                                                                                                                                                  if ((eq_bits_nat
                                                                                                                                                                                       v_263
                                                                                                                                                                                       64) : Bool)
                                                                                                                                                                                  then
                                                                                                                                                                                    (do
                                                                                                                                                                                      if ((mandatory_prefix == 0x66#8) : Bool)
                                                                                                                                                                                      then
                                                                                                                                                                                        (do
                                                                                                                                                                                          (chk_exc_fn
                                                                                                                                                                                            ":LEGACY"
                                                                                                                                                                                            ":TYPE-4"
                                                                                                                                                                                            [":SSE4.1"]
                                                                                                                                                                                            proc_mode
                                                                                                                                                                                            prefixes
                                                                                                                                                                                            rex_byte
                                                                                                                                                                                            opcode
                                                                                                                                                                                            modr_m
                                                                                                                                                                                            sib)
                                                                                                                                                                                          if (((feature_flags_fn
                                                                                                                                                                                                 [":SSE4.1"]) == 0) : Bool)
                                                                                                                                                                                          then
                                                                                                                                                                                            (x86_fault
                                                                                                                                                                                              "(:UD)")
                                                                                                                                                                                          else
                                                                                                                                                                                            (pure ())
                                                                                                                                                                                          (x86_model_error
                                                                                                                                                                                            "Opcode Unimplemented in x86isa!"))
                                                                                                                                                                                      else
                                                                                                                                                                                        (x86_fault
                                                                                                                                                                                          "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                                                                                                                                                  else
                                                                                                                                                                                    (do
                                                                                                                                                                                      if ((eq_bits_nat
                                                                                                                                                                                           v_263
                                                                                                                                                                                           65) : Bool)
                                                                                                                                                                                      then
                                                                                                                                                                                        (do
                                                                                                                                                                                          if ((mandatory_prefix == 0x66#8) : Bool)
                                                                                                                                                                                          then
                                                                                                                                                                                            (do
                                                                                                                                                                                              (chk_exc_fn
                                                                                                                                                                                                ":LEGACY"
                                                                                                                                                                                                ":TYPE-4"
                                                                                                                                                                                                [":SSE4.1"]
                                                                                                                                                                                                proc_mode
                                                                                                                                                                                                prefixes
                                                                                                                                                                                                rex_byte
                                                                                                                                                                                                opcode
                                                                                                                                                                                                modr_m
                                                                                                                                                                                                sib)
                                                                                                                                                                                              if (((feature_flags_fn
                                                                                                                                                                                                     [":SSE4.1"]) == 0) : Bool)
                                                                                                                                                                                              then
                                                                                                                                                                                                (x86_fault
                                                                                                                                                                                                  "(:UD)")
                                                                                                                                                                                              else
                                                                                                                                                                                                (pure ())
                                                                                                                                                                                              (x86_model_error
                                                                                                                                                                                                "Opcode Unimplemented in x86isa!"))
                                                                                                                                                                                          else
                                                                                                                                                                                            (x86_fault
                                                                                                                                                                                              "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                                                                                                                                                      else
                                                                                                                                                                                        (do
                                                                                                                                                                                          if ((eq_bits_nat
                                                                                                                                                                                               v_263
                                                                                                                                                                                               128) : Bool)
                                                                                                                                                                                          then
                                                                                                                                                                                            (do
                                                                                                                                                                                              if ((mandatory_prefix == 0x66#8) : Bool)
                                                                                                                                                                                              then
                                                                                                                                                                                                (do
                                                                                                                                                                                                  if (((0xF0#8 == (_get_prefixes_lck
                                                                                                                                                                                                           prefixes)) || ((! ((in_64bit_mode
                                                                                                                                                                                                               proc_mode) || (in_protected_mode
                                                                                                                                                                                                               proc_mode))) || ((_get_modr_m_mod
                                                                                                                                                                                                             modr_m) == 0b11#2))) : Bool)
                                                                                                                                                                                                  then
                                                                                                                                                                                                    (x86_fault
                                                                                                                                                                                                      "(:UD)")
                                                                                                                                                                                                  else
                                                                                                                                                                                                    (do
                                                                                                                                                                                                      if ((! ((BitVec.toNatInt
                                                                                                                                                                                                               (_get_segment_selectorbits_rpl
                                                                                                                                                                                                                 (Mk_segment_selectorbits
                                                                                                                                                                                                                   (GetElem?.getElem!
                                                                                                                                                                                                                     (← readReg seg_visibles)
                                                                                                                                                                                                                     1)))) == 0)) : Bool)
                                                                                                                                                                                                      then
                                                                                                                                                                                                        (x86_fault
                                                                                                                                                                                                          "(:GP)")
                                                                                                                                                                                                      else
                                                                                                                                                                                                        (pure ()))
                                                                                                                                                                                                  (x86_model_error
                                                                                                                                                                                                    "Opcode Unimplemented in x86isa!"))
                                                                                                                                                                                              else
                                                                                                                                                                                                (x86_fault
                                                                                                                                                                                                  "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                                                                                                                                                          else
                                                                                                                                                                                            (do
                                                                                                                                                                                              if ((eq_bits_nat
                                                                                                                                                                                                   v_263
                                                                                                                                                                                                   129) : Bool)
                                                                                                                                                                                              then
                                                                                                                                                                                                (do
                                                                                                                                                                                                  if ((mandatory_prefix == 0x66#8) : Bool)
                                                                                                                                                                                                  then
                                                                                                                                                                                                    (do
                                                                                                                                                                                                      if (((0xF0#8 == (_get_prefixes_lck
                                                                                                                                                                                                               prefixes)) || ((! ((in_64bit_mode
                                                                                                                                                                                                                   proc_mode) || (in_protected_mode
                                                                                                                                                                                                                   proc_mode))) || ((_get_modr_m_mod
                                                                                                                                                                                                                 modr_m) == 0b11#2))) : Bool)
                                                                                                                                                                                                      then
                                                                                                                                                                                                        (x86_fault
                                                                                                                                                                                                          "(:UD)")
                                                                                                                                                                                                      else
                                                                                                                                                                                                        (do
                                                                                                                                                                                                          if ((! ((BitVec.toNatInt
                                                                                                                                                                                                                   (_get_segment_selectorbits_rpl
                                                                                                                                                                                                                     (Mk_segment_selectorbits
                                                                                                                                                                                                                       (GetElem?.getElem!
                                                                                                                                                                                                                         (← readReg seg_visibles)
                                                                                                                                                                                                                         1)))) == 0)) : Bool)
                                                                                                                                                                                                          then
                                                                                                                                                                                                            (x86_fault
                                                                                                                                                                                                              "(:GP)")
                                                                                                                                                                                                          else
                                                                                                                                                                                                            (pure ()))
                                                                                                                                                                                                      (x86_model_error
                                                                                                                                                                                                        "Opcode Unimplemented in x86isa!"))
                                                                                                                                                                                                  else
                                                                                                                                                                                                    (x86_fault
                                                                                                                                                                                                      "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                                                                                                                                                              else
                                                                                                                                                                                                (do
                                                                                                                                                                                                  if ((eq_bits_nat
                                                                                                                                                                                                       v_263
                                                                                                                                                                                                       130) : Bool)
                                                                                                                                                                                                  then
                                                                                                                                                                                                    (do
                                                                                                                                                                                                      if ((mandatory_prefix == 0x66#8) : Bool)
                                                                                                                                                                                                      then
                                                                                                                                                                                                        (do
                                                                                                                                                                                                          if (((0xF0#8 == (_get_prefixes_lck
                                                                                                                                                                                                                   prefixes)) || (((cpuid_flag_fn
                                                                                                                                                                                                                     7
                                                                                                                                                                                                                     0
                                                                                                                                                                                                                     3
                                                                                                                                                                                                                     10
                                                                                                                                                                                                                     1) == 0) || ((_get_modr_m_mod
                                                                                                                                                                                                                     modr_m) == 0b11#2))) : Bool)
                                                                                                                                                                                                          then
                                                                                                                                                                                                            (x86_fault
                                                                                                                                                                                                              "(:UD)")
                                                                                                                                                                                                          else
                                                                                                                                                                                                            (do
                                                                                                                                                                                                              if ((! ((BitVec.toNatInt
                                                                                                                                                                                                                       (_get_segment_selectorbits_rpl
                                                                                                                                                                                                                         (Mk_segment_selectorbits
                                                                                                                                                                                                                           (GetElem?.getElem!
                                                                                                                                                                                                                             (← readReg seg_visibles)
                                                                                                                                                                                                                             1)))) == 0)) : Bool)
                                                                                                                                                                                                              then
                                                                                                                                                                                                                (x86_fault
                                                                                                                                                                                                                  "(:GP)")
                                                                                                                                                                                                              else
                                                                                                                                                                                                                (pure ()))
                                                                                                                                                                                                          (x86_model_error
                                                                                                                                                                                                            "Opcode Unimplemented in x86isa!"))
                                                                                                                                                                                                      else
                                                                                                                                                                                                        (x86_fault
                                                                                                                                                                                                          "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                                                                                                                                                                  else
                                                                                                                                                                                                    (do
                                                                                                                                                                                                      if ((eq_bits_nat
                                                                                                                                                                                                           v_263
                                                                                                                                                                                                           200) : Bool)
                                                                                                                                                                                                      then
                                                                                                                                                                                                        (do
                                                                                                                                                                                                          (chk_exc_fn
                                                                                                                                                                                                            ":LEGACY"
                                                                                                                                                                                                            ":TYPE-4"
                                                                                                                                                                                                            [":SHA"]
                                                                                                                                                                                                            proc_mode
                                                                                                                                                                                                            prefixes
                                                                                                                                                                                                            rex_byte
                                                                                                                                                                                                            opcode
                                                                                                                                                                                                            modr_m
                                                                                                                                                                                                            sib)
                                                                                                                                                                                                          if (((feature_flags_fn
                                                                                                                                                                                                                 [":SHA"]) == 0) : Bool)
                                                                                                                                                                                                          then
                                                                                                                                                                                                            (x86_fault
                                                                                                                                                                                                              "(:UD)")
                                                                                                                                                                                                          else
                                                                                                                                                                                                            (pure ())
                                                                                                                                                                                                          (x86_model_error
                                                                                                                                                                                                            "Opcode Unimplemented in x86isa!"))
                                                                                                                                                                                                      else
                                                                                                                                                                                                        (do
                                                                                                                                                                                                          if ((eq_bits_nat
                                                                                                                                                                                                               v_263
                                                                                                                                                                                                               201) : Bool)
                                                                                                                                                                                                          then
                                                                                                                                                                                                            (do
                                                                                                                                                                                                              (chk_exc_fn
                                                                                                                                                                                                                ":LEGACY"
                                                                                                                                                                                                                ":TYPE-4"
                                                                                                                                                                                                                [":SHA"]
                                                                                                                                                                                                                proc_mode
                                                                                                                                                                                                                prefixes
                                                                                                                                                                                                                rex_byte
                                                                                                                                                                                                                opcode
                                                                                                                                                                                                                modr_m
                                                                                                                                                                                                                sib)
                                                                                                                                                                                                              if (((feature_flags_fn
                                                                                                                                                                                                                     [":SHA"]) == 0) : Bool)
                                                                                                                                                                                                              then
                                                                                                                                                                                                                (x86_fault
                                                                                                                                                                                                                  "(:UD)")
                                                                                                                                                                                                              else
                                                                                                                                                                                                                (pure ())
                                                                                                                                                                                                              (x86_model_error
                                                                                                                                                                                                                "Opcode Unimplemented in x86isa!"))
                                                                                                                                                                                                          else
                                                                                                                                                                                                            (do
                                                                                                                                                                                                              if ((eq_bits_nat
                                                                                                                                                                                                                   v_263
                                                                                                                                                                                                                   202) : Bool)
                                                                                                                                                                                                              then
                                                                                                                                                                                                                (do
                                                                                                                                                                                                                  (chk_exc_fn
                                                                                                                                                                                                                    ":LEGACY"
                                                                                                                                                                                                                    ":TYPE-4"
                                                                                                                                                                                                                    [":SHA"]
                                                                                                                                                                                                                    proc_mode
                                                                                                                                                                                                                    prefixes
                                                                                                                                                                                                                    rex_byte
                                                                                                                                                                                                                    opcode
                                                                                                                                                                                                                    modr_m
                                                                                                                                                                                                                    sib)
                                                                                                                                                                                                                  if (((feature_flags_fn
                                                                                                                                                                                                                         [":SHA"]) == 0) : Bool)
                                                                                                                                                                                                                  then
                                                                                                                                                                                                                    (x86_fault
                                                                                                                                                                                                                      "(:UD)")
                                                                                                                                                                                                                  else
                                                                                                                                                                                                                    (pure ())
                                                                                                                                                                                                                  (x86_model_error
                                                                                                                                                                                                                    "Opcode Unimplemented in x86isa!"))
                                                                                                                                                                                                              else
                                                                                                                                                                                                                (do
                                                                                                                                                                                                                  if ((eq_bits_nat
                                                                                                                                                                                                                       v_263
                                                                                                                                                                                                                       203) : Bool)
                                                                                                                                                                                                                  then
                                                                                                                                                                                                                    (do
                                                                                                                                                                                                                      (chk_exc_fn
                                                                                                                                                                                                                        ":LEGACY"
                                                                                                                                                                                                                        ":TYPE-4"
                                                                                                                                                                                                                        [":SHA"]
                                                                                                                                                                                                                        proc_mode
                                                                                                                                                                                                                        prefixes
                                                                                                                                                                                                                        rex_byte
                                                                                                                                                                                                                        opcode
                                                                                                                                                                                                                        modr_m
                                                                                                                                                                                                                        sib)
                                                                                                                                                                                                                      if (((feature_flags_fn
                                                                                                                                                                                                                             [":SHA"]) == 0) : Bool)
                                                                                                                                                                                                                      then
                                                                                                                                                                                                                        (x86_fault
                                                                                                                                                                                                                          "(:UD)")
                                                                                                                                                                                                                      else
                                                                                                                                                                                                                        (pure ())
                                                                                                                                                                                                                      (x86_model_error
                                                                                                                                                                                                                        "Opcode Unimplemented in x86isa!"))
                                                                                                                                                                                                                  else
                                                                                                                                                                                                                    (do
                                                                                                                                                                                                                      if ((eq_bits_nat
                                                                                                                                                                                                                           v_263
                                                                                                                                                                                                                           204) : Bool)
                                                                                                                                                                                                                      then
                                                                                                                                                                                                                        (do
                                                                                                                                                                                                                          (chk_exc_fn
                                                                                                                                                                                                                            ":LEGACY"
                                                                                                                                                                                                                            ":TYPE-4"
                                                                                                                                                                                                                            [":SHA"]
                                                                                                                                                                                                                            proc_mode
                                                                                                                                                                                                                            prefixes
                                                                                                                                                                                                                            rex_byte
                                                                                                                                                                                                                            opcode
                                                                                                                                                                                                                            modr_m
                                                                                                                                                                                                                            sib)
                                                                                                                                                                                                                          if (((feature_flags_fn
                                                                                                                                                                                                                                 [":SHA"]) == 0) : Bool)
                                                                                                                                                                                                                          then
                                                                                                                                                                                                                            (x86_fault
                                                                                                                                                                                                                              "(:UD)")
                                                                                                                                                                                                                          else
                                                                                                                                                                                                                            (pure ())
                                                                                                                                                                                                                          (x86_model_error
                                                                                                                                                                                                                            "Opcode Unimplemented in x86isa!"))
                                                                                                                                                                                                                      else
                                                                                                                                                                                                                        (do
                                                                                                                                                                                                                          if ((eq_bits_nat
                                                                                                                                                                                                                               v_263
                                                                                                                                                                                                                               205) : Bool)
                                                                                                                                                                                                                          then
                                                                                                                                                                                                                            (do
                                                                                                                                                                                                                              (chk_exc_fn
                                                                                                                                                                                                                                ":LEGACY"
                                                                                                                                                                                                                                ":TYPE-4"
                                                                                                                                                                                                                                [":SHA"]
                                                                                                                                                                                                                                proc_mode
                                                                                                                                                                                                                                prefixes
                                                                                                                                                                                                                                rex_byte
                                                                                                                                                                                                                                opcode
                                                                                                                                                                                                                                modr_m
                                                                                                                                                                                                                                sib)
                                                                                                                                                                                                                              if (((feature_flags_fn
                                                                                                                                                                                                                                     [":SHA"]) == 0) : Bool)
                                                                                                                                                                                                                              then
                                                                                                                                                                                                                                (x86_fault
                                                                                                                                                                                                                                  "(:UD)")
                                                                                                                                                                                                                              else
                                                                                                                                                                                                                                (pure ())
                                                                                                                                                                                                                              (x86_model_error
                                                                                                                                                                                                                                "Opcode Unimplemented in x86isa!"))
                                                                                                                                                                                                                          else
                                                                                                                                                                                                                            (do
                                                                                                                                                                                                                              if ((eq_bits_nat
                                                                                                                                                                                                                                   v_263
                                                                                                                                                                                                                                   219) : Bool)
                                                                                                                                                                                                                              then
                                                                                                                                                                                                                                (do
                                                                                                                                                                                                                                  if ((mandatory_prefix == 0x66#8) : Bool)
                                                                                                                                                                                                                                  then
                                                                                                                                                                                                                                    (do
                                                                                                                                                                                                                                      (chk_exc_fn
                                                                                                                                                                                                                                        ":LEGACY"
                                                                                                                                                                                                                                        ":TYPE-4"
                                                                                                                                                                                                                                        [":AES"]
                                                                                                                                                                                                                                        proc_mode
                                                                                                                                                                                                                                        prefixes
                                                                                                                                                                                                                                        rex_byte
                                                                                                                                                                                                                                        opcode
                                                                                                                                                                                                                                        modr_m
                                                                                                                                                                                                                                        sib)
                                                                                                                                                                                                                                      if (((feature_flags_fn
                                                                                                                                                                                                                                             [":AES"]) == 0) : Bool)
                                                                                                                                                                                                                                      then
                                                                                                                                                                                                                                        (x86_fault
                                                                                                                                                                                                                                          "(:UD)")
                                                                                                                                                                                                                                      else
                                                                                                                                                                                                                                        (pure ())
                                                                                                                                                                                                                                      (x86_model_error
                                                                                                                                                                                                                                        "Opcode Unimplemented in x86isa!"))
                                                                                                                                                                                                                                  else
                                                                                                                                                                                                                                    (x86_fault
                                                                                                                                                                                                                                      "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                                                                                                                                                                                              else
                                                                                                                                                                                                                                (do
                                                                                                                                                                                                                                  if ((eq_bits_nat
                                                                                                                                                                                                                                       v_263
                                                                                                                                                                                                                                       220) : Bool)
                                                                                                                                                                                                                                  then
                                                                                                                                                                                                                                    (do
                                                                                                                                                                                                                                      if ((mandatory_prefix == 0x66#8) : Bool)
                                                                                                                                                                                                                                      then
                                                                                                                                                                                                                                        (do
                                                                                                                                                                                                                                          (chk_exc_fn
                                                                                                                                                                                                                                            ":LEGACY"
                                                                                                                                                                                                                                            ":TYPE-4"
                                                                                                                                                                                                                                            [":AES"]
                                                                                                                                                                                                                                            proc_mode
                                                                                                                                                                                                                                            prefixes
                                                                                                                                                                                                                                            rex_byte
                                                                                                                                                                                                                                            opcode
                                                                                                                                                                                                                                            modr_m
                                                                                                                                                                                                                                            sib)
                                                                                                                                                                                                                                          if (((feature_flags_fn
                                                                                                                                                                                                                                                 [":AES"]) == 0) : Bool)
                                                                                                                                                                                                                                          then
                                                                                                                                                                                                                                            (x86_fault
                                                                                                                                                                                                                                              "(:UD)")
                                                                                                                                                                                                                                          else
                                                                                                                                                                                                                                            (pure ())
                                                                                                                                                                                                                                          (x86_model_error
                                                                                                                                                                                                                                            "Opcode Unimplemented in x86isa!"))
                                                                                                                                                                                                                                      else
                                                                                                                                                                                                                                        (x86_fault
                                                                                                                                                                                                                                          "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                                                                                                                                                                                                  else
                                                                                                                                                                                                                                    (do
                                                                                                                                                                                                                                      if ((eq_bits_nat
                                                                                                                                                                                                                                           v_263
                                                                                                                                                                                                                                           221) : Bool)
                                                                                                                                                                                                                                      then
                                                                                                                                                                                                                                        (do
                                                                                                                                                                                                                                          if ((mandatory_prefix == 0x66#8) : Bool)
                                                                                                                                                                                                                                          then
                                                                                                                                                                                                                                            (do
                                                                                                                                                                                                                                              (chk_exc_fn
                                                                                                                                                                                                                                                ":LEGACY"
                                                                                                                                                                                                                                                ":TYPE-4"
                                                                                                                                                                                                                                                [":AES"]
                                                                                                                                                                                                                                                proc_mode
                                                                                                                                                                                                                                                prefixes
                                                                                                                                                                                                                                                rex_byte
                                                                                                                                                                                                                                                opcode
                                                                                                                                                                                                                                                modr_m
                                                                                                                                                                                                                                                sib)
                                                                                                                                                                                                                                              if (((feature_flags_fn
                                                                                                                                                                                                                                                     [":AES"]) == 0) : Bool)
                                                                                                                                                                                                                                              then
                                                                                                                                                                                                                                                (x86_fault
                                                                                                                                                                                                                                                  "(:UD)")
                                                                                                                                                                                                                                              else
                                                                                                                                                                                                                                                (pure ())
                                                                                                                                                                                                                                              (x86_model_error
                                                                                                                                                                                                                                                "Opcode Unimplemented in x86isa!"))
                                                                                                                                                                                                                                          else
                                                                                                                                                                                                                                            (x86_fault
                                                                                                                                                                                                                                              "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                                                                                                                                                                                                      else
                                                                                                                                                                                                                                        (do
                                                                                                                                                                                                                                          if ((eq_bits_nat
                                                                                                                                                                                                                                               v_263
                                                                                                                                                                                                                                               222) : Bool)
                                                                                                                                                                                                                                          then
                                                                                                                                                                                                                                            (do
                                                                                                                                                                                                                                              if ((mandatory_prefix == 0x66#8) : Bool)
                                                                                                                                                                                                                                              then
                                                                                                                                                                                                                                                (do
                                                                                                                                                                                                                                                  (chk_exc_fn
                                                                                                                                                                                                                                                    ":LEGACY"
                                                                                                                                                                                                                                                    ":TYPE-4"
                                                                                                                                                                                                                                                    [":AES"]
                                                                                                                                                                                                                                                    proc_mode
                                                                                                                                                                                                                                                    prefixes
                                                                                                                                                                                                                                                    rex_byte
                                                                                                                                                                                                                                                    opcode
                                                                                                                                                                                                                                                    modr_m
                                                                                                                                                                                                                                                    sib)
                                                                                                                                                                                                                                                  if (((feature_flags_fn
                                                                                                                                                                                                                                                         [":AES"]) == 0) : Bool)
                                                                                                                                                                                                                                                  then
                                                                                                                                                                                                                                                    (x86_fault
                                                                                                                                                                                                                                                      "(:UD)")
                                                                                                                                                                                                                                                  else
                                                                                                                                                                                                                                                    (pure ())
                                                                                                                                                                                                                                                  (x86_model_error
                                                                                                                                                                                                                                                    "Opcode Unimplemented in x86isa!"))
                                                                                                                                                                                                                                              else
                                                                                                                                                                                                                                                (x86_fault
                                                                                                                                                                                                                                                  "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                                                                                                                                                                                                          else
                                                                                                                                                                                                                                            (do
                                                                                                                                                                                                                                              if ((eq_bits_nat
                                                                                                                                                                                                                                                   v_263
                                                                                                                                                                                                                                                   223) : Bool)
                                                                                                                                                                                                                                              then
                                                                                                                                                                                                                                                (do
                                                                                                                                                                                                                                                  if ((mandatory_prefix == 0x66#8) : Bool)
                                                                                                                                                                                                                                                  then
                                                                                                                                                                                                                                                    (do
                                                                                                                                                                                                                                                      (chk_exc_fn
                                                                                                                                                                                                                                                        ":LEGACY"
                                                                                                                                                                                                                                                        ":TYPE-4"
                                                                                                                                                                                                                                                        [":AES"]
                                                                                                                                                                                                                                                        proc_mode
                                                                                                                                                                                                                                                        prefixes
                                                                                                                                                                                                                                                        rex_byte
                                                                                                                                                                                                                                                        opcode
                                                                                                                                                                                                                                                        modr_m
                                                                                                                                                                                                                                                        sib)
                                                                                                                                                                                                                                                      if (((feature_flags_fn
                                                                                                                                                                                                                                                             [":AES"]) == 0) : Bool)
                                                                                                                                                                                                                                                      then
                                                                                                                                                                                                                                                        (x86_fault
                                                                                                                                                                                                                                                          "(:UD)")
                                                                                                                                                                                                                                                      else
                                                                                                                                                                                                                                                        (pure ())
                                                                                                                                                                                                                                                      (x86_model_error
                                                                                                                                                                                                                                                        "Opcode Unimplemented in x86isa!"))
                                                                                                                                                                                                                                                  else
                                                                                                                                                                                                                                                    (x86_fault
                                                                                                                                                                                                                                                      "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                                                                                                                                                                                                              else
                                                                                                                                                                                                                                                (do
                                                                                                                                                                                                                                                  if ((eq_bits_nat
                                                                                                                                                                                                                                                       v_263
                                                                                                                                                                                                                                                       240) : Bool)
                                                                                                                                                                                                                                                  then
                                                                                                                                                                                                                                                    (do
                                                                                                                                                                                                                                                      if ((mandatory_prefix == 0x00#8) : Bool)
                                                                                                                                                                                                                                                      then
                                                                                                                                                                                                                                                        (do
                                                                                                                                                                                                                                                          if ((((feature_flags_fn
                                                                                                                                                                                                                                                                   [":MOVBE"]) == 0) || ((0xF0#8 == (_get_prefixes_lck
                                                                                                                                                                                                                                                                     prefixes)) || ((0xF3#8 == (_get_prefixes_rep
                                                                                                                                                                                                                                                                       prefixes)) || ((_get_modr_m_mod
                                                                                                                                                                                                                                                                       modr_m) == 0b11#2)))) : Bool)
                                                                                                                                                                                                                                                          then
                                                                                                                                                                                                                                                            (x86_fault
                                                                                                                                                                                                                                                              "(:UD)")
                                                                                                                                                                                                                                                          else
                                                                                                                                                                                                                                                            (pure ())
                                                                                                                                                                                                                                                          (x86_movbe_op_en_rm
                                                                                                                                                                                                                                                            proc_mode
                                                                                                                                                                                                                                                            start_rip
                                                                                                                                                                                                                                                            temp_rip
                                                                                                                                                                                                                                                            prefixes
                                                                                                                                                                                                                                                            rex_byte
                                                                                                                                                                                                                                                            opcode
                                                                                                                                                                                                                                                            modr_m
                                                                                                                                                                                                                                                            sib))
                                                                                                                                                                                                                                                      else
                                                                                                                                                                                                                                                        (do
                                                                                                                                                                                                                                                          if ((mandatory_prefix == 0x66#8) : Bool)
                                                                                                                                                                                                                                                          then
                                                                                                                                                                                                                                                            (do
                                                                                                                                                                                                                                                              if ((((feature_flags_fn
                                                                                                                                                                                                                                                                       [":MOVBE"]) == 0) || ((0xF0#8 == (_get_prefixes_lck
                                                                                                                                                                                                                                                                         prefixes)) || ((0xF3#8 == (_get_prefixes_rep
                                                                                                                                                                                                                                                                           prefixes)) || ((_get_modr_m_mod
                                                                                                                                                                                                                                                                           modr_m) == 0b11#2)))) : Bool)
                                                                                                                                                                                                                                                              then
                                                                                                                                                                                                                                                                (x86_fault
                                                                                                                                                                                                                                                                  "(:UD)")
                                                                                                                                                                                                                                                              else
                                                                                                                                                                                                                                                                (pure ())
                                                                                                                                                                                                                                                              (x86_movbe_op_en_rm
                                                                                                                                                                                                                                                                proc_mode
                                                                                                                                                                                                                                                                start_rip
                                                                                                                                                                                                                                                                temp_rip
                                                                                                                                                                                                                                                                prefixes
                                                                                                                                                                                                                                                                rex_byte
                                                                                                                                                                                                                                                                opcode
                                                                                                                                                                                                                                                                modr_m
                                                                                                                                                                                                                                                                sib))
                                                                                                                                                                                                                                                          else
                                                                                                                                                                                                                                                            (do
                                                                                                                                                                                                                                                              if ((mandatory_prefix == 0xF2#8) : Bool)
                                                                                                                                                                                                                                                              then
                                                                                                                                                                                                                                                                (do
                                                                                                                                                                                                                                                                  if ((((feature_flags_fn
                                                                                                                                                                                                                                                                           [":SSE4.2"]) == 0) || (0xF0#8 == (_get_prefixes_lck
                                                                                                                                                                                                                                                                           prefixes))) : Bool)
                                                                                                                                                                                                                                                                  then
                                                                                                                                                                                                                                                                    (x86_fault
                                                                                                                                                                                                                                                                      "(:UD)")
                                                                                                                                                                                                                                                                  else
                                                                                                                                                                                                                                                                    (pure ())
                                                                                                                                                                                                                                                                  (unimplemented_x86_crc32
                                                                                                                                                                                                                                                                    proc_mode
                                                                                                                                                                                                                                                                    start_rip
                                                                                                                                                                                                                                                                    temp_rip
                                                                                                                                                                                                                                                                    prefixes
                                                                                                                                                                                                                                                                    rex_byte
                                                                                                                                                                                                                                                                    opcode
                                                                                                                                                                                                                                                                    modr_m
                                                                                                                                                                                                                                                                    sib))
                                                                                                                                                                                                                                                              else
                                                                                                                                                                                                                                                                (x86_fault
                                                                                                                                                                                                                                                                  "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))))
                                                                                                                                                                                                                                                  else
                                                                                                                                                                                                                                                    (do
                                                                                                                                                                                                                                                      if ((eq_bits_nat
                                                                                                                                                                                                                                                           v_263
                                                                                                                                                                                                                                                           241) : Bool)
                                                                                                                                                                                                                                                      then
                                                                                                                                                                                                                                                        (do
                                                                                                                                                                                                                                                          if ((mandatory_prefix == 0x00#8) : Bool)
                                                                                                                                                                                                                                                          then
                                                                                                                                                                                                                                                            (do
                                                                                                                                                                                                                                                              if ((((feature_flags_fn
                                                                                                                                                                                                                                                                       [":MOVBE"]) == 0) || ((0xF0#8 == (_get_prefixes_lck
                                                                                                                                                                                                                                                                         prefixes)) || ((0xF3#8 == (_get_prefixes_rep
                                                                                                                                                                                                                                                                           prefixes)) || ((_get_modr_m_mod
                                                                                                                                                                                                                                                                           modr_m) == 0b11#2)))) : Bool)
                                                                                                                                                                                                                                                              then
                                                                                                                                                                                                                                                                (x86_fault
                                                                                                                                                                                                                                                                  "(:UD)")
                                                                                                                                                                                                                                                              else
                                                                                                                                                                                                                                                                (pure ())
                                                                                                                                                                                                                                                              (x86_movbe_op_en_mr
                                                                                                                                                                                                                                                                proc_mode
                                                                                                                                                                                                                                                                start_rip
                                                                                                                                                                                                                                                                temp_rip
                                                                                                                                                                                                                                                                prefixes
                                                                                                                                                                                                                                                                rex_byte
                                                                                                                                                                                                                                                                opcode
                                                                                                                                                                                                                                                                modr_m
                                                                                                                                                                                                                                                                sib))
                                                                                                                                                                                                                                                          else
                                                                                                                                                                                                                                                            (do
                                                                                                                                                                                                                                                              if ((mandatory_prefix == 0x66#8) : Bool)
                                                                                                                                                                                                                                                              then
                                                                                                                                                                                                                                                                (do
                                                                                                                                                                                                                                                                  if ((((feature_flags_fn
                                                                                                                                                                                                                                                                           [":MOVBE"]) == 0) || ((0xF0#8 == (_get_prefixes_lck
                                                                                                                                                                                                                                                                             prefixes)) || ((0xF3#8 == (_get_prefixes_rep
                                                                                                                                                                                                                                                                               prefixes)) || ((_get_modr_m_mod
                                                                                                                                                                                                                                                                               modr_m) == 0b11#2)))) : Bool)
                                                                                                                                                                                                                                                                  then
                                                                                                                                                                                                                                                                    (x86_fault
                                                                                                                                                                                                                                                                      "(:UD)")
                                                                                                                                                                                                                                                                  else
                                                                                                                                                                                                                                                                    (pure ())
                                                                                                                                                                                                                                                                  (x86_movbe_op_en_mr
                                                                                                                                                                                                                                                                    proc_mode
                                                                                                                                                                                                                                                                    start_rip
                                                                                                                                                                                                                                                                    temp_rip
                                                                                                                                                                                                                                                                    prefixes
                                                                                                                                                                                                                                                                    rex_byte
                                                                                                                                                                                                                                                                    opcode
                                                                                                                                                                                                                                                                    modr_m
                                                                                                                                                                                                                                                                    sib))
                                                                                                                                                                                                                                                              else
                                                                                                                                                                                                                                                                (do
                                                                                                                                                                                                                                                                  if ((mandatory_prefix == 0xF2#8) : Bool)
                                                                                                                                                                                                                                                                  then
                                                                                                                                                                                                                                                                    (do
                                                                                                                                                                                                                                                                      if ((((feature_flags_fn
                                                                                                                                                                                                                                                                               [":SSE4.2"]) == 0) || (0xF0#8 == (_get_prefixes_lck
                                                                                                                                                                                                                                                                               prefixes))) : Bool)
                                                                                                                                                                                                                                                                      then
                                                                                                                                                                                                                                                                        (x86_fault
                                                                                                                                                                                                                                                                          "(:UD)")
                                                                                                                                                                                                                                                                      else
                                                                                                                                                                                                                                                                        (pure ())
                                                                                                                                                                                                                                                                      (unimplemented_x86_crc32
                                                                                                                                                                                                                                                                        proc_mode
                                                                                                                                                                                                                                                                        start_rip
                                                                                                                                                                                                                                                                        temp_rip
                                                                                                                                                                                                                                                                        prefixes
                                                                                                                                                                                                                                                                        rex_byte
                                                                                                                                                                                                                                                                        opcode
                                                                                                                                                                                                                                                                        modr_m
                                                                                                                                                                                                                                                                        sib))
                                                                                                                                                                                                                                                                  else
                                                                                                                                                                                                                                                                    (x86_fault
                                                                                                                                                                                                                                                                      "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))))
                                                                                                                                                                                                                                                      else
                                                                                                                                                                                                                                                        (do
                                                                                                                                                                                                                                                          if ((eq_bits_nat
                                                                                                                                                                                                                                                               v_263
                                                                                                                                                                                                                                                               246) : Bool)
                                                                                                                                                                                                                                                          then
                                                                                                                                                                                                                                                            (do
                                                                                                                                                                                                                                                              if ((mandatory_prefix == 0x66#8) : Bool)
                                                                                                                                                                                                                                                              then
                                                                                                                                                                                                                                                                (do
                                                                                                                                                                                                                                                                  if ((((feature_flags_fn
                                                                                                                                                                                                                                                                           [":ADX"]) == 0) || (0xF0#8 == (_get_prefixes_lck
                                                                                                                                                                                                                                                                           prefixes))) : Bool)
                                                                                                                                                                                                                                                                  then
                                                                                                                                                                                                                                                                    (x86_fault
                                                                                                                                                                                                                                                                      "(:UD)")
                                                                                                                                                                                                                                                                  else
                                                                                                                                                                                                                                                                    (pure ())
                                                                                                                                                                                                                                                                  (x86_adcx_adox
                                                                                                                                                                                                                                                                    true
                                                                                                                                                                                                                                                                    proc_mode
                                                                                                                                                                                                                                                                    start_rip
                                                                                                                                                                                                                                                                    temp_rip
                                                                                                                                                                                                                                                                    prefixes
                                                                                                                                                                                                                                                                    rex_byte
                                                                                                                                                                                                                                                                    opcode
                                                                                                                                                                                                                                                                    modr_m
                                                                                                                                                                                                                                                                    sib))
                                                                                                                                                                                                                                                              else
                                                                                                                                                                                                                                                                (do
                                                                                                                                                                                                                                                                  if ((mandatory_prefix == 0xF3#8) : Bool)
                                                                                                                                                                                                                                                                  then
                                                                                                                                                                                                                                                                    (do
                                                                                                                                                                                                                                                                      if ((((feature_flags_fn
                                                                                                                                                                                                                                                                               [":ADX"]) == 0) || (0xF0#8 == (_get_prefixes_lck
                                                                                                                                                                                                                                                                               prefixes))) : Bool)
                                                                                                                                                                                                                                                                      then
                                                                                                                                                                                                                                                                        (x86_fault
                                                                                                                                                                                                                                                                          "(:UD)")
                                                                                                                                                                                                                                                                      else
                                                                                                                                                                                                                                                                        (pure ())
                                                                                                                                                                                                                                                                      (x86_adcx_adox
                                                                                                                                                                                                                                                                        false
                                                                                                                                                                                                                                                                        proc_mode
                                                                                                                                                                                                                                                                        start_rip
                                                                                                                                                                                                                                                                        temp_rip
                                                                                                                                                                                                                                                                        prefixes
                                                                                                                                                                                                                                                                        rex_byte
                                                                                                                                                                                                                                                                        opcode
                                                                                                                                                                                                                                                                        modr_m
                                                                                                                                                                                                                                                                        sib))
                                                                                                                                                                                                                                                                  else
                                                                                                                                                                                                                                                                    (x86_fault
                                                                                                                                                                                                                                                                      "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))
                                                                                                                                                                                                                                                          else
                                                                                                                                                                                                                                                            (x86_fault
                                                                                                                                                                                                                                                              "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def second_three_byte_opcode_execute (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (mandatory_prefix : (BitVec 8)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let v_326 := opcode
  if ((eq_bits_nat v_326 8) : Bool)
  then
    (do
      if ((mandatory_prefix == 0x66#8) : Bool)
      then
        (do
          (chk_exc_fn ":LEGACY" ":TYPE-2" [":SSE4.1"] proc_mode prefixes rex_byte opcode modr_m sib)
          if (((feature_flags_fn [":SSE4.1"]) == 0) : Bool)
          then (x86_fault "(:UD)")
          else (pure ())
          (x86_model_error "Opcode Unimplemented in x86isa!"))
      else (x86_fault "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
  else
    (do
      if ((eq_bits_nat v_326 9) : Bool)
      then
        (do
          if ((mandatory_prefix == 0x66#8) : Bool)
          then
            (do
              (chk_exc_fn ":LEGACY" ":TYPE-2" [":SSE4.1"] proc_mode prefixes rex_byte opcode modr_m
                sib)
              if (((feature_flags_fn [":SSE4.1"]) == 0) : Bool)
              then (x86_fault "(:UD)")
              else (pure ())
              (x86_model_error "Opcode Unimplemented in x86isa!"))
          else (x86_fault "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
      else
        (do
          if ((eq_bits_nat v_326 10) : Bool)
          then
            (do
              if ((mandatory_prefix == 0x66#8) : Bool)
              then
                (do
                  (chk_exc_fn ":LEGACY" ":TYPE-3" [":SSE4.1"] proc_mode prefixes rex_byte opcode
                    modr_m sib)
                  if (((feature_flags_fn [":SSE4.1"]) == 0) : Bool)
                  then (x86_fault "(:UD)")
                  else (pure ())
                  (x86_model_error "Opcode Unimplemented in x86isa!"))
              else
                (x86_fault "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
          else
            (do
              if ((eq_bits_nat v_326 11) : Bool)
              then
                (do
                  if ((mandatory_prefix == 0x66#8) : Bool)
                  then
                    (do
                      (chk_exc_fn ":LEGACY" ":TYPE-3" [":SSE4.1"] proc_mode prefixes rex_byte opcode
                        modr_m sib)
                      if (((feature_flags_fn [":SSE4.1"]) == 0) : Bool)
                      then (x86_fault "(:UD)")
                      else (pure ())
                      (x86_model_error "Opcode Unimplemented in x86isa!"))
                  else
                    (x86_fault
                      "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
              else
                (do
                  if ((eq_bits_nat v_326 12) : Bool)
                  then
                    (do
                      if ((mandatory_prefix == 0x66#8) : Bool)
                      then
                        (do
                          (chk_exc_fn ":LEGACY" ":TYPE-4" [":SSE4.1"] proc_mode prefixes rex_byte
                            opcode modr_m sib)
                          if (((feature_flags_fn [":SSE4.1"]) == 0) : Bool)
                          then (x86_fault "(:UD)")
                          else (pure ())
                          (x86_model_error "Opcode Unimplemented in x86isa!"))
                      else
                        (x86_fault
                          "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                  else
                    (do
                      if ((eq_bits_nat v_326 13) : Bool)
                      then
                        (do
                          if ((mandatory_prefix == 0x66#8) : Bool)
                          then
                            (do
                              (chk_exc_fn ":LEGACY" ":TYPE-4" [":SSE4.1"] proc_mode prefixes
                                rex_byte opcode modr_m sib)
                              if (((feature_flags_fn [":SSE4.1"]) == 0) : Bool)
                              then (x86_fault "(:UD)")
                              else (pure ())
                              (x86_model_error "Opcode Unimplemented in x86isa!"))
                          else
                            (x86_fault
                              "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                      else
                        (do
                          if ((eq_bits_nat v_326 14) : Bool)
                          then
                            (do
                              if ((mandatory_prefix == 0x66#8) : Bool)
                              then
                                (do
                                  (chk_exc_fn ":LEGACY" ":TYPE-4" [":SSE4.1"] proc_mode prefixes
                                    rex_byte opcode modr_m sib)
                                  if (((feature_flags_fn [":SSE4.1"]) == 0) : Bool)
                                  then (x86_fault "(:UD)")
                                  else (pure ())
                                  (x86_model_error "Opcode Unimplemented in x86isa!"))
                              else
                                (x86_fault
                                  "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                          else
                            (do
                              if ((eq_bits_nat v_326 15) : Bool)
                              then
                                (do
                                  if ((mandatory_prefix == 0x00#8) : Bool)
                                  then
                                    (do
                                      (chk_exc_fn ":LEGACY" ":TYPE-4" [":SSSE3"] proc_mode prefixes
                                        rex_byte opcode modr_m sib)
                                      if (((feature_flags_fn [":SSSE3"]) == 0) : Bool)
                                      then (x86_fault "(:UD)")
                                      else (pure ())
                                      (x86_model_error "Opcode Unimplemented in x86isa!"))
                                  else
                                    (do
                                      if ((mandatory_prefix == 0x66#8) : Bool)
                                      then
                                        (do
                                          (chk_exc_fn ":LEGACY" ":TYPE-4" [":SSSE3"] proc_mode
                                            prefixes rex_byte opcode modr_m sib)
                                          if (((feature_flags_fn [":SSSE3"]) == 0) : Bool)
                                          then (x86_fault "(:UD)")
                                          else (pure ())
                                          (x86_model_error "Opcode Unimplemented in x86isa!"))
                                      else
                                        (x86_fault
                                          "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))
                              else
                                (do
                                  if ((eq_bits_nat v_326 20) : Bool)
                                  then
                                    (do
                                      if (((! ((_get_modr_m_mod modr_m) == 0b11#2)) && (mandatory_prefix == 0x66#8)) : Bool)
                                      then
                                        (do
                                          (chk_exc_fn ":LEGACY" ":TYPE-5" [":AVX2"] proc_mode
                                            prefixes rex_byte opcode modr_m sib)
                                          if (((feature_flags_fn [":SSE4.1"]) == 0) : Bool)
                                          then (x86_fault "(:UD)")
                                          else (pure ())
                                          (x86_model_error "Opcode Unimplemented in x86isa!"))
                                      else
                                        (do
                                          if ((((_get_modr_m_mod modr_m) == 0b11#2) && (mandatory_prefix == 0x66#8)) : Bool)
                                          then
                                            (do
                                              (chk_exc_fn ":LEGACY" ":TYPE-5" [":AVX2"] proc_mode
                                                prefixes rex_byte opcode modr_m sib)
                                              if (((feature_flags_fn [":SSE4.1"]) == 0) : Bool)
                                              then (x86_fault "(:UD)")
                                              else (pure ())
                                              (x86_model_error "Opcode Unimplemented in x86isa!"))
                                          else
                                            (x86_fault
                                              "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))
                                  else
                                    (do
                                      if ((eq_bits_nat v_326 21) : Bool)
                                      then
                                        (do
                                          if (((! ((_get_modr_m_mod modr_m) == 0b11#2)) && (mandatory_prefix == 0x66#8)) : Bool)
                                          then
                                            (do
                                              (chk_exc_fn ":LEGACY" ":TYPE-5" [":AVX2"] proc_mode
                                                prefixes rex_byte opcode modr_m sib)
                                              if (((feature_flags_fn [":SSE4.1"]) == 0) : Bool)
                                              then (x86_fault "(:UD)")
                                              else (pure ())
                                              (x86_model_error "Opcode Unimplemented in x86isa!"))
                                          else
                                            (do
                                              if ((((_get_modr_m_mod modr_m) == 0b11#2) && (mandatory_prefix == 0x66#8)) : Bool)
                                              then
                                                (do
                                                  (chk_exc_fn ":LEGACY" ":TYPE-5" [":AVX2"]
                                                    proc_mode prefixes rex_byte opcode modr_m sib)
                                                  if (((feature_flags_fn [":SSE4.1"]) == 0) : Bool)
                                                  then (x86_fault "(:UD)")
                                                  else (pure ())
                                                  (x86_model_error "Opcode Unimplemented in x86isa!"))
                                              else
                                                (x86_fault
                                                  "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))
                                      else
                                        (do
                                          if ((eq_bits_nat v_326 22) : Bool)
                                          then
                                            (do
                                              if ((mandatory_prefix == 0x66#8) : Bool)
                                              then
                                                (do
                                                  (chk_exc_fn ":LEGACY" ":TYPE-5" [":SSE4.1"]
                                                    proc_mode prefixes rex_byte opcode modr_m sib)
                                                  if (((feature_flags_fn [":SSE4.1"]) == 0) : Bool)
                                                  then (x86_fault "(:UD)")
                                                  else (pure ())
                                                  (x86_model_error "Opcode Unimplemented in x86isa!"))
                                              else
                                                (x86_fault
                                                  "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                          else
                                            (do
                                              if ((eq_bits_nat v_326 23) : Bool)
                                              then
                                                (do
                                                  if ((mandatory_prefix == 0x66#8) : Bool)
                                                  then
                                                    (do
                                                      (chk_exc_fn ":LEGACY" ":TYPE-5" [":SSE4.1"]
                                                        proc_mode prefixes rex_byte opcode modr_m
                                                        sib)
                                                      if (((feature_flags_fn [":SSE4.1"]) == 0) : Bool)
                                                      then (x86_fault "(:UD)")
                                                      else (pure ())
                                                      (x86_model_error
                                                        "Opcode Unimplemented in x86isa!"))
                                                  else
                                                    (x86_fault
                                                      "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                              else
                                                (do
                                                  if ((eq_bits_nat v_326 32) : Bool)
                                                  then
                                                    (do
                                                      if ((((_get_modr_m_mod modr_m) == 0b11#2) && (mandatory_prefix == 0x66#8)) : Bool)
                                                      then
                                                        (do
                                                          (chk_exc_fn ":LEGACY" ":TYPE-5"
                                                            [":SSE4.1"] proc_mode prefixes rex_byte
                                                            opcode modr_m sib)
                                                          if (((feature_flags_fn [":SSE4.1"]) == 0) : Bool)
                                                          then (x86_fault "(:UD)")
                                                          else (pure ())
                                                          (x86_model_error
                                                            "Opcode Unimplemented in x86isa!"))
                                                      else
                                                        (do
                                                          if (((! ((_get_modr_m_mod modr_m) == 0b11#2)) && (mandatory_prefix == 0x66#8)) : Bool)
                                                          then
                                                            (do
                                                              (chk_exc_fn ":LEGACY" ":TYPE-5"
                                                                [":SSE4.1"] proc_mode prefixes
                                                                rex_byte opcode modr_m sib)
                                                              if (((feature_flags_fn [":SSE4.1"]) == 0) : Bool)
                                                              then (x86_fault "(:UD)")
                                                              else (pure ())
                                                              (x86_model_error
                                                                "Opcode Unimplemented in x86isa!"))
                                                          else
                                                            (x86_fault
                                                              "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))
                                                  else
                                                    (do
                                                      if ((eq_bits_nat v_326 33) : Bool)
                                                      then
                                                        (do
                                                          if (((! ((_get_modr_m_mod modr_m) == 0b11#2)) && (mandatory_prefix == 0x66#8)) : Bool)
                                                          then
                                                            (do
                                                              (chk_exc_fn ":LEGACY" ":TYPE-5"
                                                                [":SSE4.1"] proc_mode prefixes
                                                                rex_byte opcode modr_m sib)
                                                              if (((feature_flags_fn [":SSE4.1"]) == 0) : Bool)
                                                              then (x86_fault "(:UD)")
                                                              else (pure ())
                                                              (x86_model_error
                                                                "Opcode Unimplemented in x86isa!"))
                                                          else
                                                            (do
                                                              if ((((_get_modr_m_mod modr_m) == 0b11#2) && (mandatory_prefix == 0x66#8)) : Bool)
                                                              then
                                                                (do
                                                                  (chk_exc_fn ":LEGACY" ":TYPE-5"
                                                                    [":SSE4.1"] proc_mode prefixes
                                                                    rex_byte opcode modr_m sib)
                                                                  if (((feature_flags_fn [":SSE4.1"]) == 0) : Bool)
                                                                  then (x86_fault "(:UD)")
                                                                  else (pure ())
                                                                  (x86_model_error
                                                                    "Opcode Unimplemented in x86isa!"))
                                                              else
                                                                (x86_fault
                                                                  "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))
                                                      else
                                                        (do
                                                          if ((eq_bits_nat v_326 34) : Bool)
                                                          then
                                                            (do
                                                              if ((mandatory_prefix == 0x66#8) : Bool)
                                                              then
                                                                (do
                                                                  (chk_exc_fn ":LEGACY" ":TYPE-5"
                                                                    [":SSE4.1"] proc_mode prefixes
                                                                    rex_byte opcode modr_m sib)
                                                                  if (((feature_flags_fn [":SSE4.1"]) == 0) : Bool)
                                                                  then (x86_fault "(:UD)")
                                                                  else (pure ())
                                                                  (x86_model_error
                                                                    "Opcode Unimplemented in x86isa!"))
                                                              else
                                                                (x86_fault
                                                                  "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                          else
                                                            (do
                                                              if ((eq_bits_nat v_326 64) : Bool)
                                                              then
                                                                (do
                                                                  if ((mandatory_prefix == 0x66#8) : Bool)
                                                                  then
                                                                    (do
                                                                      (chk_exc_fn ":LEGACY"
                                                                        ":TYPE-2" [":SSE4.1"]
                                                                        proc_mode prefixes rex_byte
                                                                        opcode modr_m sib)
                                                                      if (((feature_flags_fn
                                                                             [":SSE4.1"]) == 0) : Bool)
                                                                      then (x86_fault "(:UD)")
                                                                      else (pure ())
                                                                      (x86_model_error
                                                                        "Opcode Unimplemented in x86isa!"))
                                                                  else
                                                                    (x86_fault
                                                                      "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                              else
                                                                (do
                                                                  if ((eq_bits_nat v_326 65) : Bool)
                                                                  then
                                                                    (do
                                                                      if ((mandatory_prefix == 0x66#8) : Bool)
                                                                      then
                                                                        (do
                                                                          (chk_exc_fn ":LEGACY"
                                                                            ":TYPE-2" [":SSE4.1"]
                                                                            proc_mode prefixes
                                                                            rex_byte opcode modr_m
                                                                            sib)
                                                                          if (((feature_flags_fn
                                                                                 [":SSE4.1"]) == 0) : Bool)
                                                                          then (x86_fault "(:UD)")
                                                                          else (pure ())
                                                                          (x86_model_error
                                                                            "Opcode Unimplemented in x86isa!"))
                                                                      else
                                                                        (x86_fault
                                                                          "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                                  else
                                                                    (do
                                                                      if ((eq_bits_nat v_326 66) : Bool)
                                                                      then
                                                                        (do
                                                                          if ((mandatory_prefix == 0x66#8) : Bool)
                                                                          then
                                                                            (do
                                                                              (chk_exc_fn ":LEGACY"
                                                                                ":TYPE-4"
                                                                                [":SSE4.1"]
                                                                                proc_mode prefixes
                                                                                rex_byte opcode
                                                                                modr_m sib)
                                                                              if (((feature_flags_fn
                                                                                     [":SSE4.1"]) == 0) : Bool)
                                                                              then
                                                                                (x86_fault "(:UD)")
                                                                              else (pure ())
                                                                              (x86_model_error
                                                                                "Opcode Unimplemented in x86isa!"))
                                                                          else
                                                                            (x86_fault
                                                                              "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                                      else
                                                                        (do
                                                                          if ((eq_bits_nat v_326 68) : Bool)
                                                                          then
                                                                            (do
                                                                              if ((mandatory_prefix == 0x66#8) : Bool)
                                                                              then
                                                                                (do
                                                                                  (chk_exc_fn
                                                                                    ":LEGACY"
                                                                                    ":TYPE-4"
                                                                                    [":PCLMULQDQ"]
                                                                                    proc_mode
                                                                                    prefixes
                                                                                    rex_byte opcode
                                                                                    modr_m sib)
                                                                                  if (((feature_flags_fn
                                                                                         [":PCLMULQDQ"]) == 0) : Bool)
                                                                                  then
                                                                                    (x86_fault
                                                                                      "(:UD)")
                                                                                  else (pure ())
                                                                                  (x86_model_error
                                                                                    "Opcode Unimplemented in x86isa!"))
                                                                              else
                                                                                (x86_fault
                                                                                  "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                                          else
                                                                            (do
                                                                              if ((eq_bits_nat v_326
                                                                                   96) : Bool)
                                                                              then
                                                                                (do
                                                                                  if ((mandatory_prefix == 0x66#8) : Bool)
                                                                                  then
                                                                                    (do
                                                                                      (chk_exc_fn
                                                                                        ":LEGACY"
                                                                                        ":TYPE-4"
                                                                                        [":SSE4.2"]
                                                                                        proc_mode
                                                                                        prefixes
                                                                                        rex_byte
                                                                                        opcode
                                                                                        modr_m sib)
                                                                                      if (((feature_flags_fn
                                                                                             [":SSE4.2"]) == 0) : Bool)
                                                                                      then
                                                                                        (x86_fault
                                                                                          "(:UD)")
                                                                                      else (pure ())
                                                                                      (x86_model_error
                                                                                        "Opcode Unimplemented in x86isa!"))
                                                                                  else
                                                                                    (x86_fault
                                                                                      "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                                              else
                                                                                (do
                                                                                  if ((eq_bits_nat
                                                                                       v_326 97) : Bool)
                                                                                  then
                                                                                    (do
                                                                                      if ((mandatory_prefix == 0x66#8) : Bool)
                                                                                      then
                                                                                        (do
                                                                                          (chk_exc_fn
                                                                                            ":LEGACY"
                                                                                            ":TYPE-4"
                                                                                            [":SSE4.2"]
                                                                                            proc_mode
                                                                                            prefixes
                                                                                            rex_byte
                                                                                            opcode
                                                                                            modr_m
                                                                                            sib)
                                                                                          if (((feature_flags_fn
                                                                                                 [":SSE4.2"]) == 0) : Bool)
                                                                                          then
                                                                                            (x86_fault
                                                                                              "(:UD)")
                                                                                          else
                                                                                            (pure ())
                                                                                          (x86_model_error
                                                                                            "Opcode Unimplemented in x86isa!"))
                                                                                      else
                                                                                        (x86_fault
                                                                                          "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                                                  else
                                                                                    (do
                                                                                      if ((eq_bits_nat
                                                                                           v_326 98) : Bool)
                                                                                      then
                                                                                        (do
                                                                                          if ((mandatory_prefix == 0x66#8) : Bool)
                                                                                          then
                                                                                            (do
                                                                                              (chk_exc_fn
                                                                                                ":LEGACY"
                                                                                                ":TYPE-4"
                                                                                                [":SSE4.2"]
                                                                                                proc_mode
                                                                                                prefixes
                                                                                                rex_byte
                                                                                                opcode
                                                                                                modr_m
                                                                                                sib)
                                                                                              if (((feature_flags_fn
                                                                                                     [":SSE4.2"]) == 0) : Bool)
                                                                                              then
                                                                                                (x86_fault
                                                                                                  "(:UD)")
                                                                                              else
                                                                                                (pure ())
                                                                                              (x86_model_error
                                                                                                "Opcode Unimplemented in x86isa!"))
                                                                                          else
                                                                                            (x86_fault
                                                                                              "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                                                      else
                                                                                        (do
                                                                                          if ((eq_bits_nat
                                                                                               v_326
                                                                                               99) : Bool)
                                                                                          then
                                                                                            (do
                                                                                              if ((mandatory_prefix == 0x66#8) : Bool)
                                                                                              then
                                                                                                (do
                                                                                                  (chk_exc_fn
                                                                                                    ":LEGACY"
                                                                                                    ":TYPE-4"
                                                                                                    [":SSE4.2"]
                                                                                                    proc_mode
                                                                                                    prefixes
                                                                                                    rex_byte
                                                                                                    opcode
                                                                                                    modr_m
                                                                                                    sib)
                                                                                                  if (((feature_flags_fn
                                                                                                         [":SSE4.2"]) == 0) : Bool)
                                                                                                  then
                                                                                                    (x86_fault
                                                                                                      "(:UD)")
                                                                                                  else
                                                                                                    (pure ())
                                                                                                  (x86_model_error
                                                                                                    "Opcode Unimplemented in x86isa!"))
                                                                                              else
                                                                                                (x86_fault
                                                                                                  "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                                                          else
                                                                                            (do
                                                                                              if ((eq_bits_nat
                                                                                                   v_326
                                                                                                   204) : Bool)
                                                                                              then
                                                                                                (do
                                                                                                  (chk_exc_fn
                                                                                                    ":LEGACY"
                                                                                                    ":TYPE-4"
                                                                                                    [":SHA"]
                                                                                                    proc_mode
                                                                                                    prefixes
                                                                                                    rex_byte
                                                                                                    opcode
                                                                                                    modr_m
                                                                                                    sib)
                                                                                                  if (((feature_flags_fn
                                                                                                         [":SHA"]) == 0) : Bool)
                                                                                                  then
                                                                                                    (x86_fault
                                                                                                      "(:UD)")
                                                                                                  else
                                                                                                    (pure ())
                                                                                                  (x86_model_error
                                                                                                    "Opcode Unimplemented in x86isa!"))
                                                                                              else
                                                                                                (do
                                                                                                  if ((eq_bits_nat
                                                                                                       v_326
                                                                                                       223) : Bool)
                                                                                                  then
                                                                                                    (do
                                                                                                      if ((mandatory_prefix == 0x66#8) : Bool)
                                                                                                      then
                                                                                                        (do
                                                                                                          (chk_exc_fn
                                                                                                            ":LEGACY"
                                                                                                            ":TYPE-4"
                                                                                                            [":AES"]
                                                                                                            proc_mode
                                                                                                            prefixes
                                                                                                            rex_byte
                                                                                                            opcode
                                                                                                            modr_m
                                                                                                            sib)
                                                                                                          if (((feature_flags_fn
                                                                                                                 [":AES"]) == 0) : Bool)
                                                                                                          then
                                                                                                            (x86_fault
                                                                                                              "(:UD)")
                                                                                                          else
                                                                                                            (pure ())
                                                                                                          (x86_model_error
                                                                                                            "Opcode Unimplemented in x86isa!"))
                                                                                                      else
                                                                                                        (x86_fault
                                                                                                          "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)"))
                                                                                                  else
                                                                                                    (x86_fault
                                                                                                      "(X86-ILLEGAL-INSTRUCTION \"#UD Encountered!\" START-RIP TEMP-RIP X86)")))))))))))))))))))))))))

def three_byte_opcode_decode_and_execute (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (second_escape_byte : (BitVec 8)) : SailM Unit := do
  let ctx : String := "three-byte-opcode-decode-and-execute"
  let opcode ← (( do (rme08 proc_mode (Sail.BitVec.signExtend temp_rip 64) 1 ":X") ) : SailM
    (BitVec 8) )
  let temp_rip ← (( do (add_to_iptr proc_mode temp_rip 0x000000000001#48) ) : SailM (sbits 48) )
  let mandatory_prefix : (BitVec 8) :=
    (compute_mandatory_prefix_for_three_byte_opcode proc_mode second_escape_byte opcode prefixes)
  let modr_m? : Bool :=
    (three_byte_opcode_modr_m_p proc_mode mandatory_prefix second_escape_byte opcode)
  let modr_m ← (( do
    if (modr_m? : Bool)
    then (pure (Mk_modr_m (← (rme08 proc_mode (Sail.BitVec.signExtend temp_rip 64) 1 ":X"))))
    else (pure (Mk_modr_m 0x00#8)) ) : SailM modr_m )
  let temp_rip ← (( do
    if (modr_m? : Bool)
    then (add_to_iptr proc_mode temp_rip 0x000000000001#48)
    else (pure temp_rip) ) : SailM (sbits 48) )
  let sib? ← (( do
    (pure (modr_m? && (← do
          let p4? : Bool := (0x67#8 == (_get_prefixes_adr prefixes))
          let n16_bit_addressp ← (( do
            (pure (2 == (← (select_address_size proc_mode (some prefixes))))) ) : SailM Bool )
          (pure (x86_decode_sib_p modr_m n16_bit_addressp))))) ) : SailM Bool )
  let sib ← (( do
    if (sib? : Bool)
    then (pure (Mk_sib (← (rme08 proc_mode (Sail.BitVec.signExtend temp_rip 64) 1 ":X"))))
    else (pure (Mk_sib 0x00#8)) ) : SailM sib )
  let temp_rip ← (( do
    if (sib? : Bool)
    then (add_to_iptr proc_mode temp_rip 0x000000000001#48)
    else (pure temp_rip) ) : SailM (sbits 48) )
  let v_351 := second_escape_byte
  if ((eq_bits_nat v_351 56) : Bool)
  then
    (first_three_byte_opcode_execute proc_mode start_rip temp_rip prefixes mandatory_prefix rex_byte
      opcode modr_m sib)
  else
    (do
      if ((eq_bits_nat v_351 58) : Bool)
      then
        (second_three_byte_opcode_execute proc_mode start_rip temp_rip prefixes mandatory_prefix
          rex_byte opcode modr_m sib)
      else (x86_model_error ":ILLEGAL-VALUE-OF-SECOND-ESCAPE-BYTE"))

