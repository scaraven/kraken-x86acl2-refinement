import Out.Flow
import Out.Prelude
import Out.Structures
import Out.Registers
import Out.RegisterAccessors
import Out.OpcodeExt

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

def reg_index (reg : (BitVec 3)) (rex_byte : (BitVec 8)) (index : (BitVec 2)) : (BitVec 4) :=
  if ((logbitp_bits (BitVec.toNatInt index) rex_byte) : Bool)
  then (0x8#4 ||| (Sail.BitVec.zeroExtend reg 4))
  else (Sail.BitVec.zeroExtend reg 4)

def vex_vvvv_reg_index (proc_mode : proc_mode) (vvvv : (BitVec 4)) : (BitVec 4) :=
  if ((in_64bit_mode proc_mode) : Bool)
  then (loghead_bits 4 (Complement.complement vvvv))
  else (Sail.BitVec.zeroExtend (loghead_bits 3 (Complement.complement vvvv)) 4)

def rr08 (reg : (BitVec 4)) (rex : (BitVec 8)) : SailM (BitVec 8) := do
  let reg : Nat := (BitVec.toNatInt reg)
  if (((! (rex == 0x00#8)) || (reg <b 4)) : Bool)
  then
    (do
      let qword ← (( do (rgfi reg) ) : SailM (sbits 64) )
      (pure (Sail.BitVec.truncate qword 8)))
  else
    (do
      let qword ← (( do (rgfi (BitVec.toNatInt (bits_of_int (reg -i 4) 4))) ) : SailM (sbits 64) )
      (pure (Sail.BitVec.extractLsb qword 15 8)))

def wr08 (reg : (BitVec 4)) (rex : (BitVec 8)) (byte : (BitVec 8)) : SailM Unit := do
  let reg : Nat := (BitVec.toNatInt reg)
  if (((! (rex == 0x00#8)) || (reg <b 4)) : Bool)
  then
    (do
      let qword ← (( do (rgfi reg) ) : SailM (sbits 64) )
      (write_rgfi reg (changeSlice_bits (Sail.BitVec.extractLsb qword 63 0) 0 8 byte)))
  else
    (do
      let index : (BitVec 4) := (bits_of_int ((BitVec.toNatInt (bits_of_int reg 4)) -i 4) 4)
      let qword ← (( do (rgfi (BitVec.toNatInt index)) ) : SailM (sbits 64) )
      (write_rgfi (BitVec.toNatInt index)
        (changeSlice_bits (Sail.BitVec.extractLsb qword 63 0) 8 8 byte)))

def rr16 (reg : (BitVec 4)) : SailM (BitVec 16) := do
  (pure (Sail.BitVec.truncate (← (rgfi (BitVec.toNatInt reg))) 16))

def wr16 (reg : (BitVec 4)) (sailval : (BitVec 16)) : SailM Unit := do
  let qword ← (( do (rgfi (BitVec.toNatInt reg)) ) : SailM (sbits 64) )
  (write_rgfi (BitVec.toNatInt reg)
    (changeSlice_bits (Sail.BitVec.extractLsb qword 63 0) 0 16 sailval))

def rr32 (reg : (BitVec 4)) : SailM (BitVec 32) := do
  (pure (Sail.BitVec.truncate (← (rgfi (BitVec.toNatInt reg))) 32))

def wr32 (reg : (BitVec 4)) (sailval : (BitVec 32)) : SailM Unit := do
  (write_rgfi (BitVec.toNatInt reg) (Sail.BitVec.zeroExtend sailval 64))

def rr64 (reg : (BitVec 4)) : SailM (BitVec 64) := do
  (rgfi (BitVec.toNatInt reg))

def wr64 (reg : (BitVec 4)) (sailval : (BitVec 64)) : SailM Unit := do
  (write_rgfi (BitVec.toNatInt reg) sailval)

def rgfi_size (nbytes : (BitVec 4)) (index : (BitVec 4)) (rex : (BitVec 8)) : SailM (BitVec 64) := do
  let v_12 := nbytes
  if ((eq_bits_nat v_12 1) : Bool)
  then (pure (Sail.BitVec.zeroExtend (← (rr08 index rex)) 64))
  else
    (do
      if ((eq_bits_nat v_12 2) : Bool)
      then (pure (Sail.BitVec.zeroExtend (← (rr16 index)) 64))
      else
        (do
          if ((eq_bits_nat v_12 4) : Bool)
          then (pure (Sail.BitVec.zeroExtend (← (rr32 index)) 64))
          else
            (do
              if ((eq_bits_nat v_12 8) : Bool)
              then (rr64 index)
              else (pure 0x0000000000000000#64))))

def write_rgfi_size (nbytes : (BitVec 4)) (index : (BitVec 4)) (sailval : (BitVec 64)) (rex : (BitVec 8)) : SailM Unit := do
  let v_16 := nbytes
  if ((eq_bits_nat v_16 1) : Bool)
  then (wr08 index rex (Sail.BitVec.truncate sailval 8))
  else
    (do
      if ((eq_bits_nat v_16 2) : Bool)
      then (wr16 index (Sail.BitVec.truncate sailval 16))
      else
        (do
          if ((eq_bits_nat v_16 4) : Bool)
          then (wr32 index (Sail.BitVec.truncate sailval 32))
          else
            (do
              if ((eq_bits_nat v_16 8) : Bool)
              then (wr64 index sailval)
              else (pure ()))))

def rz32 (reg : (BitVec 5)) : SailM (BitVec 32) := do
  (pure (Sail.BitVec.truncate (GetElem?.getElem! (← readReg zmms) (BitVec.toNatInt reg)) 32))

def rz64 (reg : (BitVec 5)) : SailM (BitVec 64) := do
  (pure (Sail.BitVec.truncate (GetElem?.getElem! (← readReg zmms) (BitVec.toNatInt reg)) 64))

def rz128 (reg : (BitVec 5)) : SailM (BitVec 128) := do
  (pure (Sail.BitVec.truncate (GetElem?.getElem! (← readReg zmms) (BitVec.toNatInt reg)) 128))

def rz256 (reg : (BitVec 5)) : SailM (BitVec 256) := do
  (pure (Sail.BitVec.truncate (GetElem?.getElem! (← readReg zmms) (BitVec.toNatInt reg)) 256))

def rz512 (reg : (BitVec 5)) : SailM (BitVec 512) := do
  (pure (GetElem?.getElem! (← readReg zmms) (BitVec.toNatInt reg)))

def undefined_struct_wz32 (_ : Unit) : SailM struct_wz32 := do
  (pure { regtype := ← (undefined_int ()) })

def wz32 (reg : (BitVec 5)) (sailval : (BitVec 32)) (keywords : struct_wz32) : SailM Unit := do
  let data ← (( do (pure (GetElem?.getElem! (← readReg zmms) (BitVec.toNatInt reg))) ) : SailM
    (BitVec 512) )
  let regtype : (BitVec 3) := (bits_of_int keywords.regtype 3)
  let data : (BitVec 512) :=
    let v_20 := regtype
    if ((eq_bits_nat v_20 2) : Bool)
    then (Sail.BitVec.zeroExtend (loghead_bits 128 data) 512)
    else
      (if ((eq_bits_nat v_20 3) : Bool)
      then (Sail.BitVec.zeroExtend (loghead_bits 256 data) 512)
      else data)
  writeReg zmms (vectorUpdate (← readReg zmms) (BitVec.toNatInt reg)
    (changeSlice_bits data 0 32 sailval))

def undefined_struct_wz64 (_ : Unit) : SailM struct_wz64 := do
  (pure { regtype := ← (undefined_int ()) })

def wz64 (reg : (BitVec 5)) (sailval : (BitVec 64)) (keywords : struct_wz64) : SailM Unit := do
  let data ← (( do (pure (GetElem?.getElem! (← readReg zmms) (BitVec.toNatInt reg))) ) : SailM
    (BitVec 512) )
  let regtype : (BitVec 3) := (bits_of_int keywords.regtype 3)
  let data : (BitVec 512) :=
    let v_22 := regtype
    if ((eq_bits_nat v_22 2) : Bool)
    then (Sail.BitVec.zeroExtend (loghead_bits 128 data) 512)
    else
      (if ((eq_bits_nat v_22 3) : Bool)
      then (Sail.BitVec.zeroExtend (loghead_bits 256 data) 512)
      else data)
  writeReg zmms (vectorUpdate (← readReg zmms) (BitVec.toNatInt reg)
    (changeSlice_bits data 0 64 sailval))

def undefined_struct_wz128 (_ : Unit) : SailM struct_wz128 := do
  (pure { regtype := ← (undefined_int ()) })

def wz128 (reg : (BitVec 5)) (sailval : (BitVec 128)) (keywords : struct_wz128) : SailM Unit := do
  let data ← (( do (pure (GetElem?.getElem! (← readReg zmms) (BitVec.toNatInt reg))) ) : SailM
    (BitVec 512) )
  let regtype : (BitVec 3) := (bits_of_int keywords.regtype 3)
  let data : (BitVec 512) :=
    let v_24 := regtype
    if ((eq_bits_nat v_24 2) : Bool)
    then (Sail.BitVec.zeroExtend (loghead_bits 128 data) 512)
    else
      (if ((eq_bits_nat v_24 3) : Bool)
      then (Sail.BitVec.zeroExtend (loghead_bits 256 data) 512)
      else data)
  writeReg zmms (vectorUpdate (← readReg zmms) (BitVec.toNatInt reg)
    (changeSlice_bits data 0 128 sailval))

def undefined_struct_wz256 (_ : Unit) : SailM struct_wz256 := do
  (pure { regtype := ← (undefined_int ()) })

def wz256 (reg : (BitVec 5)) (sailval : (BitVec 256)) (keywords : struct_wz256) : SailM Unit := do
  let data ← (( do (pure (GetElem?.getElem! (← readReg zmms) (BitVec.toNatInt reg))) ) : SailM
    (BitVec 512) )
  let regtype : (BitVec 3) := (bits_of_int keywords.regtype 3)
  let data : (BitVec 512) :=
    let v_26 := regtype
    if ((eq_bits_nat v_26 3) : Bool)
    then (Sail.BitVec.zeroExtend (loghead_bits 256 data) 512)
    else data
  writeReg zmms (vectorUpdate (← readReg zmms) (BitVec.toNatInt reg)
    (changeSlice_bits data 0 256 sailval))

def wz512 (reg : (BitVec 5)) (sailval : (BitVec 512)) : SailM Unit := do
  writeReg zmms (vectorUpdate (← readReg zmms) (BitVec.toNatInt reg) sailval)

def zmmi_size (nbytes : (BitVec 7)) (index : (BitVec 5)) : SailM (BitVec 512) := do
  let v_27 := nbytes
  if ((eq_bits_nat v_27 4) : Bool)
  then (pure (Sail.BitVec.zeroExtend (← (rz32 index)) 512))
  else
    (do
      if ((eq_bits_nat v_27 8) : Bool)
      then (pure (Sail.BitVec.zeroExtend (← (rz64 index)) 512))
      else
        (do
          if ((eq_bits_nat v_27 16) : Bool)
          then (pure (Sail.BitVec.zeroExtend (← (rz128 index)) 512))
          else
            (do
              if ((eq_bits_nat v_27 32) : Bool)
              then (pure (Sail.BitVec.zeroExtend (← (rz256 index)) 512))
              else
                (do
                  if ((eq_bits_nat v_27 64) : Bool)
                  then (rz512 index)
                  else
                    (pure 0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#512)))))

def undefined_struct_write_zmmi_size (_ : Unit) : SailM struct_write_zmmi_size := do
  (pure { regtype := ← (undefined_int ()) })

/-- Type quantifiers: sailval : Nat, 0 ≤ sailval -/
def write_zmmi_size (nbytes : (BitVec 7)) (index : (BitVec 5)) (sailval : Nat) (keywords : struct_write_zmmi_size) : SailM Unit := do
  let v_32 := nbytes
  if ((eq_bits_nat v_32 4) : Bool)
  then (wz32 index (bits_of_int sailval 32) { regtype := keywords.regtype })
  else
    (do
      if ((eq_bits_nat v_32 8) : Bool)
      then (wz64 index (bits_of_int sailval 64) { regtype := keywords.regtype })
      else
        (do
          if ((eq_bits_nat v_32 16) : Bool)
          then (wz128 index (bits_of_int sailval 128) { regtype := keywords.regtype })
          else
            (do
              if ((eq_bits_nat v_32 32) : Bool)
              then (wz256 index (bits_of_int sailval 256) { regtype := keywords.regtype })
              else
                (do
                  if ((eq_bits_nat v_32 64) : Bool)
                  then (wz512 index (bits_of_int sailval 512))
                  else (pure ())))))

/-- Type quantifiers: ctr_index : Nat, 0 ≤ ctr_index -/
def write_ctri_write (ctr_index : Nat) (sailval : (BitVec 64)) : SailM Unit := do
  let val_write ← (( do
    match ctr_index with
    | 0 => (pure (BitVec.toNatInt (loghead_bits 32 sailval)))
    | 4 =>
      (pure (logapp 21 (BitVec.toNatInt sailval)
          (BitVec.toNatInt (GetElem?.getElem! (← readReg ctrs) 4))))
    | _ => (pure (BitVec.toNatInt sailval)) ) : SailM Int )
  writeReg ctrs (vectorUpdate (← readReg ctrs) (← (check_range 0 16 ctr_index))
    (bits_of_int val_write 64))

/-- Type quantifiers: msr_addr : Int -/
def valid_msr_addr_p (msr_addr : Int) : Bool :=
  ((msr_addr == 372) || ((msr_addr == 373) || ((msr_addr == 374) || ((msr_addr == 3221225600) || ((msr_addr == 3221225728) || ((msr_addr == 3221225729) || ((msr_addr == 3221225730) || ((msr_addr == 3221225601) || ((msr_addr == 3221225602) || ((msr_addr == 3221225604) || (msr_addr == 416)))))))))))

/-- Type quantifiers: msr_addr : Int -/
def msr_addr_to_index (msr_addr : Int) : Int :=
  (match msr_addr with
  | 372 => 8
  | 373 => 9
  | 374 => 10
  | 3221225600 => 0
  | 3221225728 => 1
  | 3221225729 => 2
  | 3221225730 => 3
  | 3221225601 => 4
  | 3221225602 => 5
  | 3221225604 => 6
  | 416 => 7
  | _ => (Neg.neg 1) : Int)

/-- Type quantifiers: msr_addr : Int -/
def msra (msr_addr : Int) : SailM (BitVec 64) := do
  let msr_index : Int := (msr_addr_to_index msr_addr)
  (read_msr (← (check_range 0 6 msr_index)))

/-- Type quantifiers: msr_addr : Int -/
def write_msra (msr_addr : Int) (sailval : (BitVec 64)) : SailM Unit := do
  let msr_index : Int := (msr_addr_to_index msr_addr)
  (write_msr (← (check_range 0 6 msr_index)) sailval)

def rx32 (reg : (BitVec 4)) : SailM (BitVec 32) := do
  (rz32 (Sail.BitVec.zeroExtend reg 5))

def rx64 (reg : (BitVec 4)) : SailM (BitVec 64) := do
  (rz64 (Sail.BitVec.zeroExtend reg 5))

def rx128 (reg : (BitVec 4)) : SailM (BitVec 128) := do
  (rz128 (Sail.BitVec.zeroExtend reg 5))

def wx32 (reg : (BitVec 4)) (sailval : (BitVec 32)) : SailM Unit := do
  (wz32 (Sail.BitVec.zeroExtend reg 5) sailval { regtype := 1 })

def wx64 (reg : (BitVec 4)) (sailval : (BitVec 64)) : SailM Unit := do
  (wz64 (Sail.BitVec.zeroExtend reg 5) sailval { regtype := 1 })

def wx128 (reg : (BitVec 4)) (sailval : (BitVec 128)) : SailM Unit := do
  (wz128 (Sail.BitVec.zeroExtend reg 5) sailval { regtype := 1 })

def xmmi_size (nbytes : (BitVec 5)) (index : (BitVec 4)) : SailM (BitVec 128) := do
  let v_37 := nbytes
  if ((eq_bits_nat v_37 4) : Bool)
  then (pure (Sail.BitVec.zeroExtend (← (rx32 index)) 128))
  else
    (do
      if ((eq_bits_nat v_37 8) : Bool)
      then (pure (Sail.BitVec.zeroExtend (← (rx64 index)) 128))
      else
        (do
          if ((eq_bits_nat v_37 16) : Bool)
          then (rx128 index)
          else (pure 0x00000000000000000000000000000000#128)))

/-- Type quantifiers: sailval : Nat, 0 ≤ sailval -/
def write_xmmi_size (nbytes : (BitVec 5)) (index : (BitVec 4)) (sailval : Nat) : SailM Unit := do
  let v_40 := nbytes
  if ((eq_bits_nat v_40 4) : Bool)
  then (wx32 index (bits_of_int sailval 32))
  else
    (do
      if ((eq_bits_nat v_40 8) : Bool)
      then (wx64 index (bits_of_int sailval 64))
      else
        (do
          if ((eq_bits_nat v_40 16) : Bool)
          then (wx128 index (bits_of_int sailval 128))
          else (pure ())))

def undef_read (_ : Unit) : SailM Nat := do
  (undef_read_logic ())

def undef_flg_logic (_ : Unit) : SailM Nat := do
  (undef_read ())

def undef_flg (_ : Unit) : SailM (BitVec 1) := do
  let sailval ← (( do (undef_flg_logic ()) ) : SailM Nat )
  (pure (bits_of_int sailval 1))

def write_user_rflags (user_flags_vector : (BitVec 32)) (undefined_mask : (BitVec 32)) : SailM Unit := do
  let input_rflags ← (( do readReg rflags ) : SailM rflagsbits )
  if (((_get_rflagsbits_cf undefined_mask) == 1#1) : Bool)
  then
    (do
      let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
      let sailval ← (( do (undef_flg ()) ) : SailM (BitVec 1) )
      let new_rflags : rflagsbits := (_update_rflagsbits_cf rflags_var sailval)
      writeReg rflags new_rflags)
  else
    (do
      let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
      let new_rflags : rflagsbits :=
        (_update_rflagsbits_cf rflags_var (_get_rflagsbits_cf user_flags_vector))
      writeReg rflags new_rflags)
  if (((_get_rflagsbits_pf undefined_mask) == 1#1) : Bool)
  then
    (do
      let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
      let sailval ← (( do (undef_flg ()) ) : SailM (BitVec 1) )
      let new_rflags : rflagsbits := (_update_rflagsbits_pf rflags_var sailval)
      writeReg rflags new_rflags)
  else
    (do
      let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
      let new_rflags : rflagsbits :=
        (_update_rflagsbits_pf rflags_var (_get_rflagsbits_pf user_flags_vector))
      writeReg rflags new_rflags)
  if (((_get_rflagsbits_af undefined_mask) == 1#1) : Bool)
  then
    (do
      let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
      let sailval ← (( do (undef_flg ()) ) : SailM (BitVec 1) )
      let new_rflags : rflagsbits := (_update_rflagsbits_af rflags_var sailval)
      writeReg rflags new_rflags)
  else
    (do
      let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
      let new_rflags : rflagsbits :=
        (_update_rflagsbits_af rflags_var (_get_rflagsbits_af user_flags_vector))
      writeReg rflags new_rflags)
  if (((_get_rflagsbits_zf undefined_mask) == 1#1) : Bool)
  then
    (do
      let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
      let sailval ← (( do (undef_flg ()) ) : SailM (BitVec 1) )
      let new_rflags : rflagsbits := (_update_rflagsbits_zf rflags_var sailval)
      writeReg rflags new_rflags)
  else
    (do
      let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
      let new_rflags : rflagsbits :=
        (_update_rflagsbits_zf rflags_var (_get_rflagsbits_zf user_flags_vector))
      writeReg rflags new_rflags)
  if (((_get_rflagsbits_sf undefined_mask) == 1#1) : Bool)
  then
    (do
      let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
      let sailval ← (( do (undef_flg ()) ) : SailM (BitVec 1) )
      let new_rflags : rflagsbits := (_update_rflagsbits_sf rflags_var sailval)
      writeReg rflags new_rflags)
  else
    (do
      let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
      let new_rflags : rflagsbits :=
        (_update_rflagsbits_sf rflags_var (_get_rflagsbits_sf user_flags_vector))
      writeReg rflags new_rflags)
  if (((_get_rflagsbits_of undefined_mask) == 1#1) : Bool)
  then
    (do
      let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
      let sailval ← (( do (undef_flg ()) ) : SailM (BitVec 1) )
      let new_rflags : rflagsbits := (_update_rflagsbits_of rflags_var sailval)
      writeReg rflags new_rflags)
  else
    (do
      let rflags_var ← (( do readReg rflags ) : SailM rflagsbits )
      let new_rflags : rflagsbits :=
        (_update_rflagsbits_of rflags_var (_get_rflagsbits_of user_flags_vector))
      writeReg rflags new_rflags)

