import Out.Flow
import Out.Prelude
import Out.Structures
import Out.RegisterReadersAndWriters
import Out.DecodingAndSpecUtils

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

def x86_cmc_clc_stc_cld_std (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-CMC/CLC/STC/CLD/STD"
  let v_95 := opcode
  if ((eq_bits_nat v_95 245) : Bool)
  then
    (do
      let cf ← (( do
        let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
        (pure (_get_rflagsbits_cf rflags_var)) ) : SailM (BitVec 1) )
      let not_cf : Int :=
        if ((cf == 1#1) : Bool)
        then 0
        else 1
      let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
      let new_rflags : rflagsbits := (_update_rflagsbits_cf rflags_var (bits_of_int not_cf 1))
      writeReg rflags new_rflags)
  else
    (do
      if ((eq_bits_nat v_95 248) : Bool)
      then
        (do
          let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
          let new_rflags : rflagsbits := (_update_rflagsbits_cf rflags_var 0#1)
          writeReg rflags new_rflags)
      else
        (do
          if ((eq_bits_nat v_95 249) : Bool)
          then
            (do
              let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
              let new_rflags : rflagsbits := (_update_rflagsbits_cf rflags_var 1#1)
              writeReg rflags new_rflags)
          else
            (do
              if ((eq_bits_nat v_95 252) : Bool)
              then
                (do
                  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
                  let new_rflags : rflagsbits := (_update_rflagsbits_df rflags_var 0#1)
                  writeReg rflags new_rflags)
              else
                (do
                  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
                  let new_rflags : rflagsbits := (_update_rflagsbits_df rflags_var 1#1)
                  writeReg rflags new_rflags))))
  (write_iptr proc_mode temp_rip)

def x86_sahf (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-SAHF"
  let ax ← (( do (rr16 0x0#4) ) : SailM (BitVec 16) )
  let ah : (BitVec 8) := (bits_of_int (ash_int (BitVec.toNatInt ax) (Neg.neg 8)) 8)
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let cf : (BitVec 1) := (_get_rflagsbits_cf (Mk_rflagsbits (Sail.BitVec.zeroExtend ah 32)))
  let pf : (BitVec 1) := (_get_rflagsbits_pf (Mk_rflagsbits (Sail.BitVec.zeroExtend ah 32)))
  let af : (BitVec 1) := (_get_rflagsbits_af (Mk_rflagsbits (Sail.BitVec.zeroExtend ah 32)))
  let zf : (BitVec 1) := (_get_rflagsbits_zf (Mk_rflagsbits (Sail.BitVec.zeroExtend ah 32)))
  let sf : (BitVec 1) := (_get_rflagsbits_sf (Mk_rflagsbits (Sail.BitVec.zeroExtend ah 32)))
  let new_rflags : rflagsbits :=
    (_update_rflagsbits_cf
      (_update_rflagsbits_pf
        (_update_rflagsbits_af (_update_rflagsbits_zf (_update_rflagsbits_sf rflags_var sf) zf) af)
        pf) cf)
  writeReg rflags new_rflags
  (write_iptr proc_mode temp_rip)

def x86_lahf (proc_mode : proc_mode) (start_rip : (BitVec 48)) (temp_rip : (BitVec 48)) (prefixes : (BitVec 52)) (rex_byte : (BitVec 8)) (opcode : (BitVec 8)) (modr_m : (BitVec 8)) (sib : (BitVec 8)) : SailM Unit := do
  let ctx : String := "X86-LAHF"
  let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
  let cf : (BitVec 1) := (_get_rflagsbits_cf rflags_var)
  let pf : (BitVec 1) := (_get_rflagsbits_pf rflags_var)
  let af : (BitVec 1) := (_get_rflagsbits_af rflags_var)
  let zf : (BitVec 1) := (_get_rflagsbits_zf rflags_var)
  let sf : (BitVec 1) := (_get_rflagsbits_sf rflags_var)
  let new_ah : rflagsbits :=
    (_update_rflagsbits_cf
      (_update_rflagsbits_res1
        (_update_rflagsbits_pf
          (_update_rflagsbits_res2
            (_update_rflagsbits_af
              (_update_rflagsbits_res3
                (_update_rflagsbits_zf (_update_rflagsbits_sf (Mk_rflagsbits 0x00000000#32) sf) zf)
                0#1) af) 0#1) pf) 1#1) cf)
  let ax ← (( do (rr16 0x0#4) ) : SailM (BitVec 16) )
  let new_ax : (BitVec 16) :=
    (bits_of_int
      (logior_int (BitVec.toNatInt (0x00FF#16 &&& ax)) (ash_left_int (BitVec.toNatInt new_ah) 8)) 16)
  (wr16 0x0#4 new_ax)
  (write_iptr proc_mode temp_rip)

