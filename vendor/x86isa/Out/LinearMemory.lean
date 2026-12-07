import Out.Vector
import Out.Prelude
import Out.Paging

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

def rml08 (lin_addr : (BitVec 48)) (r_x : String) : SailM (BitVec 8) := do
  (rb 1 lin_addr r_x)

def riml08 (lin_addr : (BitVec 48)) (r_x : String) : SailM (BitVec 8) := do
  (rml08 lin_addr r_x)

def wml08 (lin_addr : (BitVec 48)) (sailval : (BitVec 8)) : SailM Unit := do
  (wb 1 lin_addr ":W" sailval)

def wiml08 (lin_addr : (BitVec 48)) (sailval : (BitVec 8)) : SailM Unit := do
  (wml08 lin_addr sailval)

def rml16 (lin_addr : (BitVec 48)) (r_x : String) : SailM (BitVec 16) := do
  let one__plus_lin_addr : (sbits 49) := (bits_of_int (1 +i (BitVec.toInt lin_addr)) 49)
  if ((← (canonical_address_p (BitVec.toInt one__plus_lin_addr))) : Bool)
  then (rb 2 lin_addr r_x)
  else (x86_model_error "rml16")

def riml16 (lin_addr : (BitVec 48)) (r_x : String) : SailM (BitVec 16) := do
  (rml16 lin_addr r_x)

def wml16 (lin_addr : (BitVec 48)) (sailval : (BitVec 16)) : SailM Unit := do
  (assert (← (canonical_address_p (BitVec.toInt lin_addr))) "./linear_memory.sail:43.46-43.47")
  let one__plus_lin_addr : (sbits 49) := (bits_of_int (1 +i (BitVec.toInt lin_addr)) 49)
  if ((← (canonical_address_p (BitVec.toInt one__plus_lin_addr))) : Bool)
  then (wb 2 lin_addr ":W" sailval)
  else (x86_model_error "wml16")

def wiml16 (lin_addr : (BitVec 48)) (sailval : (BitVec 16)) : SailM Unit := do
  (wml16 lin_addr sailval)

def rml32 (lin_addr : (BitVec 48)) (r_x : String) : SailM (BitVec 32) := do
  (assert (← (canonical_address_p (BitVec.toInt lin_addr))) "./linear_memory.sail:58.46-58.47")
  let three__plus_lin_addr : (sbits 49) := (bits_of_int (3 +i (BitVec.toInt lin_addr)) 49)
  if ((← (canonical_address_p (BitVec.toInt three__plus_lin_addr))) : Bool)
  then (rb 4 lin_addr r_x)
  else (x86_model_error "rml32")

def riml32 (lin_addr : (BitVec 48)) (r_x : String) : SailM (BitVec 32) := do
  (rml32 lin_addr r_x)

def wml32 (lin_addr : (BitVec 48)) (sailval : (BitVec 32)) : SailM Unit := do
  (assert (← (canonical_address_p (BitVec.toInt lin_addr))) "./linear_memory.sail:72.46-72.47")
  let three__plus_lin_addr : (sbits 49) := (bits_of_int (3 +i (BitVec.toInt lin_addr)) 49)
  if ((← (canonical_address_p (BitVec.toInt three__plus_lin_addr))) : Bool)
  then (wb 4 lin_addr ":W" sailval)
  else (x86_model_error "wml32")

def wiml32 (lin_addr : (BitVec 48)) (sailval : (BitVec 32)) : SailM Unit := do
  (wml32 lin_addr sailval)

def rml48 (lin_addr : (BitVec 48)) (r_x : String) : SailM (BitVec 48) := do
  (assert (← (canonical_address_p (BitVec.toInt lin_addr))) "./linear_memory.sail:87.46-87.47")
  let five__plus_lin_addr : (sbits 49) := (bits_of_int (5 +i (BitVec.toInt lin_addr)) 49)
  if ((← (canonical_address_p (BitVec.toInt five__plus_lin_addr))) : Bool)
  then (rb 6 lin_addr r_x)
  else (x86_model_error "rml48")

def wml48 (lin_addr : (BitVec 48)) (sailval : (BitVec 48)) : SailM Unit := do
  (assert (← (canonical_address_p (BitVec.toInt lin_addr))) "./linear_memory.sail:96.46-96.47")
  let five__plus_lin_addr : (sbits 49) := (bits_of_int (5 +i (BitVec.toInt lin_addr)) 49)
  if ((← (canonical_address_p (BitVec.toInt five__plus_lin_addr))) : Bool)
  then (wb 6 lin_addr ":W" sailval)
  else (x86_model_error "wml48")

def rml64 (lin_addr : (BitVec 48)) (r_x : String) : SailM (BitVec 64) := do
  (assert (← (canonical_address_p (BitVec.toInt lin_addr))) "./linear_memory.sail:107.46-107.47")
  let seven__plus_lin_addr : (sbits 49) := (bits_of_int (7 +i (BitVec.toInt lin_addr)) 49)
  if ((← (canonical_address_p (BitVec.toInt seven__plus_lin_addr))) : Bool)
  then (rb 8 lin_addr r_x)
  else (x86_model_error "rml64")

def riml64 (lin_addr : (BitVec 48)) (r_x : String) : SailM (BitVec 64) := do
  (rml64 lin_addr r_x)

def wml64 (lin_addr : (BitVec 48)) (sailval : (BitVec 64)) : SailM Unit := do
  (assert (← (canonical_address_p (BitVec.toInt lin_addr))) "./linear_memory.sail:121.46-121.47")
  let seven__plus_lin_addr : (sbits 50) := (bits_of_int (7 +i (BitVec.toInt lin_addr)) 50)
  if ((← (canonical_address_p (BitVec.toInt seven__plus_lin_addr))) : Bool)
  then (wb 8 lin_addr ":W" sailval)
  else (x86_model_error "wml64")

def wiml64 (lin_addr : (BitVec 48)) (sailval : (BitVec 64)) : SailM Unit := do
  (wml64 lin_addr sailval)

def rml80 (lin_addr : (BitVec 48)) (r_x : String) : SailM (BitVec 80) := do
  (assert (← (canonical_address_p (BitVec.toInt lin_addr))) "./linear_memory.sail:136.46-136.47")
  let nine__plus_lin_addr : (sbits 49) := (bits_of_int (9 +i (BitVec.toInt lin_addr)) 49)
  if ((← (canonical_address_p (BitVec.toInt nine__plus_lin_addr))) : Bool)
  then (rb 10 lin_addr r_x)
  else (x86_model_error "rml80")

def wml80 (lin_addr : (BitVec 48)) (sailval : (BitVec 80)) : SailM Unit := do
  (assert (← (canonical_address_p (BitVec.toInt lin_addr))) "./linear_memory.sail:145.46-145.47")
  let nine__plus_lin_addr : (sbits 49) := (bits_of_int (9 +i (BitVec.toInt lin_addr)) 49)
  if ((← (canonical_address_p (BitVec.toInt nine__plus_lin_addr))) : Bool)
  then (wb 10 lin_addr ":W" sailval)
  else (x86_model_error "wml80")

def rml128 (lin_addr : (BitVec 48)) (r_x : String) : SailM (BitVec 128) := do
  (assert (← (canonical_address_p (BitVec.toInt lin_addr))) "./linear_memory.sail:156.46-156.47")
  let one_5_plus_lin_addr : (sbits 49) := (bits_of_int (15 +i (BitVec.toInt lin_addr)) 49)
  if ((← (canonical_address_p (BitVec.toInt one_5_plus_lin_addr))) : Bool)
  then (rb 16 lin_addr r_x)
  else (x86_model_error "rml128")

def wml128 (lin_addr : (BitVec 48)) (sailval : (BitVec 128)) : SailM Unit := do
  (assert (← (canonical_address_p (BitVec.toInt lin_addr))) "./linear_memory.sail:165.46-165.47")
  let one_5_plus_lin_addr : (sbits 49) := (bits_of_int (15 +i (BitVec.toInt lin_addr)) 49)
  if ((← (canonical_address_p (BitVec.toInt one_5_plus_lin_addr))) : Bool)
  then
    (do
      if ((← readReg app_view) : Bool)
      then (wb 16 lin_addr ":W" sailval)
      else
        (do
          let p_addr0 ← (( do (la_to_pa lin_addr ":W") ) : SailM (BitVec 52) )
          let one__plus_lin_addr : (sbits 49) := (bits_of_int (1 +i (BitVec.toInt lin_addr)) 49)
          let p_addr1 ← (( do (la_to_pa (Sail.BitVec.truncate one__plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _2_plus_lin_addr : (sbits 50) := (bits_of_int (2 +i (BitVec.toInt lin_addr)) 50)
          let p_addr2 ← (( do (la_to_pa (Sail.BitVec.truncate _2_plus_lin_addr 48) ":W") ) : SailM
            (BitVec 52) )
          let three__plus_lin_addr : (sbits 51) := (bits_of_int (3 +i (BitVec.toInt lin_addr)) 51)
          let p_addr3 ← (( do (la_to_pa (Sail.BitVec.truncate three__plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _4_plus_lin_addr : (sbits 52) := (bits_of_int (4 +i (BitVec.toInt lin_addr)) 52)
          let p_addr4 ← (( do (la_to_pa (Sail.BitVec.truncate _4_plus_lin_addr 48) ":W") ) : SailM
            (BitVec 52) )
          let five__plus_lin_addr : (sbits 53) := (bits_of_int (5 +i (BitVec.toInt lin_addr)) 53)
          let p_addr5 ← (( do (la_to_pa (Sail.BitVec.truncate five__plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _6_plus_lin_addr : (sbits 54) := (bits_of_int (6 +i (BitVec.toInt lin_addr)) 54)
          let p_addr6 ← (( do (la_to_pa (Sail.BitVec.truncate _6_plus_lin_addr 48) ":W") ) : SailM
            (BitVec 52) )
          let seven__plus_lin_addr : (sbits 55) := (bits_of_int (7 +i (BitVec.toInt lin_addr)) 55)
          let p_addr7 ← (( do (la_to_pa (Sail.BitVec.truncate seven__plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _8_plus_lin_addr : (sbits 56) := (bits_of_int (8 +i (BitVec.toInt lin_addr)) 56)
          let p_addr8 ← (( do (la_to_pa (Sail.BitVec.truncate _8_plus_lin_addr 48) ":W") ) : SailM
            (BitVec 52) )
          let nine__plus_lin_addr : (sbits 57) := (bits_of_int (9 +i (BitVec.toInt lin_addr)) 57)
          let p_addr9 ← (( do (la_to_pa (Sail.BitVec.truncate nine__plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let one_0_plus_lin_addr : (sbits 58) := (bits_of_int (10 +i (BitVec.toInt lin_addr)) 58)
          let p_addr10 ← (( do (la_to_pa (Sail.BitVec.truncate one_0_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let one_1_plus_lin_addr : (sbits 59) := (bits_of_int (11 +i (BitVec.toInt lin_addr)) 59)
          let p_addr11 ← (( do (la_to_pa (Sail.BitVec.truncate one_1_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let one_2_plus_lin_addr : (sbits 60) := (bits_of_int (12 +i (BitVec.toInt lin_addr)) 60)
          let p_addr12 ← (( do (la_to_pa (Sail.BitVec.truncate one_2_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let one_3_plus_lin_addr : (sbits 61) := (bits_of_int (13 +i (BitVec.toInt lin_addr)) 61)
          let p_addr13 ← (( do (la_to_pa (Sail.BitVec.truncate one_3_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let one_4_plus_lin_addr : (sbits 62) := (bits_of_int (14 +i (BitVec.toInt lin_addr)) 62)
          let p_addr14 ← (( do (la_to_pa (Sail.BitVec.truncate one_4_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let one_5_plus_lin_addr : (sbits 63) := (bits_of_int (15 +i (BitVec.toInt lin_addr)) 63)
          let p_addr15 ← (( do (la_to_pa (Sail.BitVec.truncate one_5_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let byte0 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 7 0)
          let byte1 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 15 8)
          let byte2 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 23 16)
          let byte3 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 31 24)
          let byte4 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 39 32)
          let byte5 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 47 40)
          let byte6 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 55 48)
          let byte7 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 63 56)
          let byte8 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 71 64)
          let byte9 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 79 72)
          let byte10 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 87 80)
          let byte11 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 95 88)
          let byte12 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 103 96)
          let byte13 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 111 104)
          let byte14 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 119 112)
          let byte15 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 127 120)
          (bang_memi (Sail.BitVec.zeroExtend p_addr0 64) byte0)
          (bang_memi (Sail.BitVec.zeroExtend p_addr1 64) byte1)
          (bang_memi (Sail.BitVec.zeroExtend p_addr2 64) byte2)
          (bang_memi (Sail.BitVec.zeroExtend p_addr3 64) byte3)
          (bang_memi (Sail.BitVec.zeroExtend p_addr4 64) byte4)
          (bang_memi (Sail.BitVec.zeroExtend p_addr5 64) byte5)
          (bang_memi (Sail.BitVec.zeroExtend p_addr6 64) byte6)
          (bang_memi (Sail.BitVec.zeroExtend p_addr7 64) byte7)
          (bang_memi (Sail.BitVec.zeroExtend p_addr8 64) byte8)
          (bang_memi (Sail.BitVec.zeroExtend p_addr9 64) byte9)
          (bang_memi (Sail.BitVec.zeroExtend p_addr10 64) byte10)
          (bang_memi (Sail.BitVec.zeroExtend p_addr11 64) byte11)
          (bang_memi (Sail.BitVec.zeroExtend p_addr12 64) byte12)
          (bang_memi (Sail.BitVec.zeroExtend p_addr13 64) byte13)
          (bang_memi (Sail.BitVec.zeroExtend p_addr14 64) byte14)
          (bang_memi (Sail.BitVec.zeroExtend p_addr15 64) byte15)))
  else (x86_model_error "wml128")

def rml256 (lin_addr : (BitVec 48)) (r_x : String) : SailM (BitVec 256) := do
  (assert (← (canonical_address_p (BitVec.toInt lin_addr))) "./linear_memory.sail:242.46-242.47")
  let three_1_plus_lin_addr : (sbits 49) := (bits_of_int (31 +i (BitVec.toInt lin_addr)) 49)
  if ((← (canonical_address_p (BitVec.toInt three_1_plus_lin_addr))) : Bool)
  then
    (do
      if ((← readReg app_view) : Bool)
      then (rb 32 lin_addr r_x)
      else
        (do
          let p_addr0 ← (( do (la_to_pa lin_addr r_x) ) : SailM (BitVec 52) )
          let one__plus_lin_addr : (sbits 49) := (bits_of_int (1 +i (BitVec.toInt lin_addr)) 49)
          let p_addr1 ← (( do (la_to_pa (Sail.BitVec.truncate one__plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _2_plus_lin_addr : (sbits 50) := (bits_of_int (2 +i (BitVec.toInt lin_addr)) 50)
          let p_addr2 ← (( do (la_to_pa (Sail.BitVec.truncate _2_plus_lin_addr 48) r_x) ) : SailM
            (BitVec 52) )
          let three__plus_lin_addr : (sbits 51) := (bits_of_int (3 +i (BitVec.toInt lin_addr)) 51)
          let p_addr3 ← (( do (la_to_pa (Sail.BitVec.truncate three__plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _4_plus_lin_addr : (sbits 52) := (bits_of_int (4 +i (BitVec.toInt lin_addr)) 52)
          let p_addr4 ← (( do (la_to_pa (Sail.BitVec.truncate _4_plus_lin_addr 48) r_x) ) : SailM
            (BitVec 52) )
          let five__plus_lin_addr : (sbits 53) := (bits_of_int (5 +i (BitVec.toInt lin_addr)) 53)
          let p_addr5 ← (( do (la_to_pa (Sail.BitVec.truncate five__plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _6_plus_lin_addr : (sbits 54) := (bits_of_int (6 +i (BitVec.toInt lin_addr)) 54)
          let p_addr6 ← (( do (la_to_pa (Sail.BitVec.truncate _6_plus_lin_addr 48) r_x) ) : SailM
            (BitVec 52) )
          let seven__plus_lin_addr : (sbits 55) := (bits_of_int (7 +i (BitVec.toInt lin_addr)) 55)
          let p_addr7 ← (( do (la_to_pa (Sail.BitVec.truncate seven__plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _8_plus_lin_addr : (sbits 56) := (bits_of_int (8 +i (BitVec.toInt lin_addr)) 56)
          let p_addr8 ← (( do (la_to_pa (Sail.BitVec.truncate _8_plus_lin_addr 48) r_x) ) : SailM
            (BitVec 52) )
          let nine__plus_lin_addr : (sbits 57) := (bits_of_int (9 +i (BitVec.toInt lin_addr)) 57)
          let p_addr9 ← (( do (la_to_pa (Sail.BitVec.truncate nine__plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let one_0_plus_lin_addr : (sbits 58) := (bits_of_int (10 +i (BitVec.toInt lin_addr)) 58)
          let p_addr10 ← (( do (la_to_pa (Sail.BitVec.truncate one_0_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let one_1_plus_lin_addr : (sbits 59) := (bits_of_int (11 +i (BitVec.toInt lin_addr)) 59)
          let p_addr11 ← (( do (la_to_pa (Sail.BitVec.truncate one_1_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let one_2_plus_lin_addr : (sbits 60) := (bits_of_int (12 +i (BitVec.toInt lin_addr)) 60)
          let p_addr12 ← (( do (la_to_pa (Sail.BitVec.truncate one_2_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let one_3_plus_lin_addr : (sbits 61) := (bits_of_int (13 +i (BitVec.toInt lin_addr)) 61)
          let p_addr13 ← (( do (la_to_pa (Sail.BitVec.truncate one_3_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let one_4_plus_lin_addr : (sbits 62) := (bits_of_int (14 +i (BitVec.toInt lin_addr)) 62)
          let p_addr14 ← (( do (la_to_pa (Sail.BitVec.truncate one_4_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let one_5_plus_lin_addr : (sbits 63) := (bits_of_int (15 +i (BitVec.toInt lin_addr)) 63)
          let p_addr15 ← (( do (la_to_pa (Sail.BitVec.truncate one_5_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let n16_plus_lin_addr : (sbits 63) := (bits_of_int (16 +i (BitVec.toInt lin_addr)) 63)
          let p_addr16 ← (( do (la_to_pa (Sail.BitVec.truncate n16_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let one_7_plus_lin_addr : (sbits 65) := (bits_of_int (17 +i (BitVec.toInt lin_addr)) 65)
          let p_addr17 ← (( do (la_to_pa (Sail.BitVec.truncate one_7_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let one_8_plus_lin_addr : (sbits 66) := (bits_of_int (18 +i (BitVec.toInt lin_addr)) 66)
          let p_addr18 ← (( do (la_to_pa (Sail.BitVec.truncate one_8_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let one_9_plus_lin_addr : (sbits 67) := (bits_of_int (19 +i (BitVec.toInt lin_addr)) 67)
          let p_addr19 ← (( do (la_to_pa (Sail.BitVec.truncate one_9_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _20_plus_lin_addr : (sbits 68) := (bits_of_int (20 +i (BitVec.toInt lin_addr)) 68)
          let p_addr20 ← (( do (la_to_pa (Sail.BitVec.truncate _20_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _21_plus_lin_addr : (sbits 69) := (bits_of_int (21 +i (BitVec.toInt lin_addr)) 69)
          let p_addr21 ← (( do (la_to_pa (Sail.BitVec.truncate _21_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _22_plus_lin_addr : (sbits 70) := (bits_of_int (22 +i (BitVec.toInt lin_addr)) 70)
          let p_addr22 ← (( do (la_to_pa (Sail.BitVec.truncate _22_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _23_plus_lin_addr : (sbits 71) := (bits_of_int (23 +i (BitVec.toInt lin_addr)) 71)
          let p_addr23 ← (( do (la_to_pa (Sail.BitVec.truncate _23_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _24_plus_lin_addr : (sbits 72) := (bits_of_int (24 +i (BitVec.toInt lin_addr)) 72)
          let p_addr24 ← (( do (la_to_pa (Sail.BitVec.truncate _24_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _25_plus_lin_addr : (sbits 73) := (bits_of_int (25 +i (BitVec.toInt lin_addr)) 73)
          let p_addr25 ← (( do (la_to_pa (Sail.BitVec.truncate _25_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _26_plus_lin_addr : (sbits 74) := (bits_of_int (26 +i (BitVec.toInt lin_addr)) 74)
          let p_addr26 ← (( do (la_to_pa (Sail.BitVec.truncate _26_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _27_plus_lin_addr : (sbits 75) := (bits_of_int (27 +i (BitVec.toInt lin_addr)) 75)
          let p_addr27 ← (( do (la_to_pa (Sail.BitVec.truncate _27_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _28_plus_lin_addr : (sbits 76) := (bits_of_int (28 +i (BitVec.toInt lin_addr)) 76)
          let p_addr28 ← (( do (la_to_pa (Sail.BitVec.truncate _28_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _29_plus_lin_addr : (sbits 77) := (bits_of_int (29 +i (BitVec.toInt lin_addr)) 77)
          let p_addr29 ← (( do (la_to_pa (Sail.BitVec.truncate _29_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let three_0_plus_lin_addr : (sbits 78) := (bits_of_int (30 +i (BitVec.toInt lin_addr)) 78)
          let p_addr30 ← (( do (la_to_pa (Sail.BitVec.truncate three_0_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let three_1_plus_lin_addr : (sbits 79) := (bits_of_int (31 +i (BitVec.toInt lin_addr)) 79)
          let p_addr31 ← (( do (la_to_pa (Sail.BitVec.truncate three_1_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let byte0 ← (( do (memi (Sail.BitVec.zeroExtend p_addr0 64)) ) : SailM (BitVec 8) )
          let byte1 ← (( do (memi (Sail.BitVec.zeroExtend p_addr1 64)) ) : SailM (BitVec 8) )
          let byte2 ← (( do (memi (Sail.BitVec.zeroExtend p_addr2 64)) ) : SailM (BitVec 8) )
          let byte3 ← (( do (memi (Sail.BitVec.zeroExtend p_addr3 64)) ) : SailM (BitVec 8) )
          let byte4 ← (( do (memi (Sail.BitVec.zeroExtend p_addr4 64)) ) : SailM (BitVec 8) )
          let byte5 ← (( do (memi (Sail.BitVec.zeroExtend p_addr5 64)) ) : SailM (BitVec 8) )
          let byte6 ← (( do (memi (Sail.BitVec.zeroExtend p_addr6 64)) ) : SailM (BitVec 8) )
          let byte7 ← (( do (memi (Sail.BitVec.zeroExtend p_addr7 64)) ) : SailM (BitVec 8) )
          let byte8 ← (( do (memi (Sail.BitVec.zeroExtend p_addr8 64)) ) : SailM (BitVec 8) )
          let byte9 ← (( do (memi (Sail.BitVec.zeroExtend p_addr9 64)) ) : SailM (BitVec 8) )
          let byte10 ← (( do (memi (Sail.BitVec.zeroExtend p_addr10 64)) ) : SailM (BitVec 8) )
          let byte11 ← (( do (memi (Sail.BitVec.zeroExtend p_addr11 64)) ) : SailM (BitVec 8) )
          let byte12 ← (( do (memi (Sail.BitVec.zeroExtend p_addr12 64)) ) : SailM (BitVec 8) )
          let byte13 ← (( do (memi (Sail.BitVec.zeroExtend p_addr13 64)) ) : SailM (BitVec 8) )
          let byte14 ← (( do (memi (Sail.BitVec.zeroExtend p_addr14 64)) ) : SailM (BitVec 8) )
          let byte15 ← (( do (memi (Sail.BitVec.zeroExtend p_addr15 64)) ) : SailM (BitVec 8) )
          let byte16 ← (( do (memi (Sail.BitVec.zeroExtend p_addr16 64)) ) : SailM (BitVec 8) )
          let byte17 ← (( do (memi (Sail.BitVec.zeroExtend p_addr17 64)) ) : SailM (BitVec 8) )
          let byte18 ← (( do (memi (Sail.BitVec.zeroExtend p_addr18 64)) ) : SailM (BitVec 8) )
          let byte19 ← (( do (memi (Sail.BitVec.zeroExtend p_addr19 64)) ) : SailM (BitVec 8) )
          let byte20 ← (( do (memi (Sail.BitVec.zeroExtend p_addr20 64)) ) : SailM (BitVec 8) )
          let byte21 ← (( do (memi (Sail.BitVec.zeroExtend p_addr21 64)) ) : SailM (BitVec 8) )
          let byte22 ← (( do (memi (Sail.BitVec.zeroExtend p_addr22 64)) ) : SailM (BitVec 8) )
          let byte23 ← (( do (memi (Sail.BitVec.zeroExtend p_addr23 64)) ) : SailM (BitVec 8) )
          let byte24 ← (( do (memi (Sail.BitVec.zeroExtend p_addr24 64)) ) : SailM (BitVec 8) )
          let byte25 ← (( do (memi (Sail.BitVec.zeroExtend p_addr25 64)) ) : SailM (BitVec 8) )
          let byte26 ← (( do (memi (Sail.BitVec.zeroExtend p_addr26 64)) ) : SailM (BitVec 8) )
          let byte27 ← (( do (memi (Sail.BitVec.zeroExtend p_addr27 64)) ) : SailM (BitVec 8) )
          let byte28 ← (( do (memi (Sail.BitVec.zeroExtend p_addr28 64)) ) : SailM (BitVec 8) )
          let byte29 ← (( do (memi (Sail.BitVec.zeroExtend p_addr29 64)) ) : SailM (BitVec 8) )
          let byte30 ← (( do (memi (Sail.BitVec.zeroExtend p_addr30 64)) ) : SailM (BitVec 8) )
          let byte31 ← (( do (memi (Sail.BitVec.zeroExtend p_addr31 64)) ) : SailM (BitVec 8) )
          (pure (byte31 +++ (byte30 +++ (byte29 +++ (byte28 +++ (byte27 +++ (byte26 +++ (byte25 +++ (byte24 +++ (byte23 +++ (byte22 +++ (byte21 +++ (byte20 +++ (byte19 +++ (byte18 +++ (byte17 +++ (byte16 +++ (byte15 +++ (byte14 +++ (byte13 +++ (byte12 +++ (byte11 +++ (byte10 +++ (byte9 +++ (byte8 +++ (byte7 +++ (byte6 +++ (byte5 +++ (byte4 +++ (byte3 +++ (byte2 +++ (byte1 +++ byte0))))))))))))))))))))))))))))))))))
  else (x86_model_error "rml256")

def wml256 (lin_addr : (BitVec 48)) (sailval : (BitVec 256)) : SailM Unit := do
  (assert (← (canonical_address_p (BitVec.toInt lin_addr))) "./linear_memory.sail:349.46-349.47")
  let three_1_plus_lin_addr : (sbits 49) := (bits_of_int (31 +i (BitVec.toInt lin_addr)) 49)
  if ((← (canonical_address_p (BitVec.toInt three_1_plus_lin_addr))) : Bool)
  then
    (do
      if ((← readReg app_view) : Bool)
      then (wb 32 lin_addr ":W" sailval)
      else
        (do
          let p_addr0 ← (( do (la_to_pa lin_addr ":W") ) : SailM (BitVec 52) )
          let one__plus_lin_addr : (sbits 49) := (bits_of_int (1 +i (BitVec.toInt lin_addr)) 49)
          let p_addr1 ← (( do (la_to_pa (Sail.BitVec.truncate one__plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _2_plus_lin_addr : (sbits 50) := (bits_of_int (2 +i (BitVec.toInt lin_addr)) 50)
          let p_addr2 ← (( do (la_to_pa (Sail.BitVec.truncate _2_plus_lin_addr 48) ":W") ) : SailM
            (BitVec 52) )
          let three__plus_lin_addr : (sbits 51) := (bits_of_int (3 +i (BitVec.toInt lin_addr)) 51)
          let p_addr3 ← (( do (la_to_pa (Sail.BitVec.truncate three__plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _4_plus_lin_addr : (sbits 52) := (bits_of_int (4 +i (BitVec.toInt lin_addr)) 52)
          let p_addr4 ← (( do (la_to_pa (Sail.BitVec.truncate _4_plus_lin_addr 48) ":W") ) : SailM
            (BitVec 52) )
          let five__plus_lin_addr : (sbits 53) := (bits_of_int (5 +i (BitVec.toInt lin_addr)) 53)
          let p_addr5 ← (( do (la_to_pa (Sail.BitVec.truncate five__plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _6_plus_lin_addr : (sbits 54) := (bits_of_int (6 +i (BitVec.toInt lin_addr)) 54)
          let p_addr6 ← (( do (la_to_pa (Sail.BitVec.truncate _6_plus_lin_addr 48) ":W") ) : SailM
            (BitVec 52) )
          let seven__plus_lin_addr : (sbits 55) := (bits_of_int (7 +i (BitVec.toInt lin_addr)) 55)
          let p_addr7 ← (( do (la_to_pa (Sail.BitVec.truncate seven__plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _8_plus_lin_addr : (sbits 56) := (bits_of_int (8 +i (BitVec.toInt lin_addr)) 56)
          let p_addr8 ← (( do (la_to_pa (Sail.BitVec.truncate _8_plus_lin_addr 48) ":W") ) : SailM
            (BitVec 52) )
          let nine__plus_lin_addr : (sbits 57) := (bits_of_int (9 +i (BitVec.toInt lin_addr)) 57)
          let p_addr9 ← (( do (la_to_pa (Sail.BitVec.truncate nine__plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let one_0_plus_lin_addr : (sbits 58) := (bits_of_int (10 +i (BitVec.toInt lin_addr)) 58)
          let p_addr10 ← (( do (la_to_pa (Sail.BitVec.truncate one_0_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let one_1_plus_lin_addr : (sbits 59) := (bits_of_int (11 +i (BitVec.toInt lin_addr)) 59)
          let p_addr11 ← (( do (la_to_pa (Sail.BitVec.truncate one_1_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let one_2_plus_lin_addr : (sbits 60) := (bits_of_int (12 +i (BitVec.toInt lin_addr)) 60)
          let p_addr12 ← (( do (la_to_pa (Sail.BitVec.truncate one_2_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let one_3_plus_lin_addr : (sbits 61) := (bits_of_int (13 +i (BitVec.toInt lin_addr)) 61)
          let p_addr13 ← (( do (la_to_pa (Sail.BitVec.truncate one_3_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let one_4_plus_lin_addr : (sbits 62) := (bits_of_int (14 +i (BitVec.toInt lin_addr)) 62)
          let p_addr14 ← (( do (la_to_pa (Sail.BitVec.truncate one_4_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let one_5_plus_lin_addr : (sbits 63) := (bits_of_int (15 +i (BitVec.toInt lin_addr)) 63)
          let p_addr15 ← (( do (la_to_pa (Sail.BitVec.truncate one_5_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let n16_plus_lin_addr : (sbits 64) := (bits_of_int (16 +i (BitVec.toInt lin_addr)) 64)
          let p_addr16 ← (( do (la_to_pa (Sail.BitVec.truncate n16_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let one_7_plus_lin_addr : (sbits 65) := (bits_of_int (17 +i (BitVec.toInt lin_addr)) 65)
          let p_addr17 ← (( do (la_to_pa (Sail.BitVec.truncate one_7_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let one_8_plus_lin_addr : (sbits 66) := (bits_of_int (18 +i (BitVec.toInt lin_addr)) 66)
          let p_addr18 ← (( do (la_to_pa (Sail.BitVec.truncate one_8_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let one_9_plus_lin_addr : (sbits 67) := (bits_of_int (19 +i (BitVec.toInt lin_addr)) 67)
          let p_addr19 ← (( do (la_to_pa (Sail.BitVec.truncate one_9_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _20_plus_lin_addr : (sbits 68) := (bits_of_int (20 +i (BitVec.toInt lin_addr)) 68)
          let p_addr20 ← (( do (la_to_pa (Sail.BitVec.truncate _20_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _21_plus_lin_addr : (sbits 69) := (bits_of_int (21 +i (BitVec.toInt lin_addr)) 69)
          let p_addr21 ← (( do (la_to_pa (Sail.BitVec.truncate _21_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _22_plus_lin_addr : (sbits 70) := (bits_of_int (22 +i (BitVec.toInt lin_addr)) 70)
          let p_addr22 ← (( do (la_to_pa (Sail.BitVec.truncate _22_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _23_plus_lin_addr : (sbits 71) := (bits_of_int (23 +i (BitVec.toInt lin_addr)) 71)
          let p_addr23 ← (( do (la_to_pa (Sail.BitVec.truncate _23_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _24_plus_lin_addr : (sbits 72) := (bits_of_int (24 +i (BitVec.toInt lin_addr)) 72)
          let p_addr24 ← (( do (la_to_pa (Sail.BitVec.truncate _24_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _25_plus_lin_addr : (sbits 73) := (bits_of_int (25 +i (BitVec.toInt lin_addr)) 73)
          let p_addr25 ← (( do (la_to_pa (Sail.BitVec.truncate _25_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _26_plus_lin_addr : (sbits 74) := (bits_of_int (26 +i (BitVec.toInt lin_addr)) 74)
          let p_addr26 ← (( do (la_to_pa (Sail.BitVec.truncate _26_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _27_plus_lin_addr : (sbits 75) := (bits_of_int (27 +i (BitVec.toInt lin_addr)) 75)
          let p_addr27 ← (( do (la_to_pa (Sail.BitVec.truncate _27_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _28_plus_lin_addr : (sbits 76) := (bits_of_int (28 +i (BitVec.toInt lin_addr)) 76)
          let p_addr28 ← (( do (la_to_pa (Sail.BitVec.truncate _28_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _29_plus_lin_addr : (sbits 77) := (bits_of_int (29 +i (BitVec.toInt lin_addr)) 77)
          let p_addr29 ← (( do (la_to_pa (Sail.BitVec.truncate _29_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let three_0_plus_lin_addr : (sbits 78) := (bits_of_int (30 +i (BitVec.toInt lin_addr)) 78)
          let p_addr30 ← (( do (la_to_pa (Sail.BitVec.truncate three_0_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let three_1_plus_lin_addr : (sbits 79) := (bits_of_int (31 +i (BitVec.toInt lin_addr)) 79)
          let p_addr31 ← (( do (la_to_pa (Sail.BitVec.truncate three_1_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let byte0 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 7 0)
          let byte1 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 15 8)
          let byte2 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 23 16)
          let byte3 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 31 24)
          let byte4 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 39 32)
          let byte5 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 47 40)
          let byte6 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 55 48)
          let byte7 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 63 56)
          let byte8 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 71 64)
          let byte9 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 79 72)
          let byte10 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 87 80)
          let byte11 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 95 88)
          let byte12 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 103 96)
          let byte13 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 111 104)
          let byte14 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 119 112)
          let byte15 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 127 120)
          let byte16 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 135 128)
          let byte17 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 143 136)
          let byte18 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 151 144)
          let byte19 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 159 152)
          let byte20 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 167 160)
          let byte21 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 175 168)
          let byte22 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 183 176)
          let byte23 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 191 184)
          let byte24 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 199 192)
          let byte25 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 207 200)
          let byte26 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 215 208)
          let byte27 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 223 216)
          let byte28 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 231 224)
          let byte29 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 239 232)
          let byte30 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 247 240)
          let byte31 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 255 248)
          (bang_memi (Sail.BitVec.zeroExtend p_addr0 64) byte0)
          (bang_memi (Sail.BitVec.zeroExtend p_addr1 64) byte1)
          (bang_memi (Sail.BitVec.zeroExtend p_addr2 64) byte2)
          (bang_memi (Sail.BitVec.zeroExtend p_addr3 64) byte3)
          (bang_memi (Sail.BitVec.zeroExtend p_addr4 64) byte4)
          (bang_memi (Sail.BitVec.zeroExtend p_addr5 64) byte5)
          (bang_memi (Sail.BitVec.zeroExtend p_addr6 64) byte6)
          (bang_memi (Sail.BitVec.zeroExtend p_addr7 64) byte7)
          (bang_memi (Sail.BitVec.zeroExtend p_addr8 64) byte8)
          (bang_memi (Sail.BitVec.zeroExtend p_addr9 64) byte9)
          (bang_memi (Sail.BitVec.zeroExtend p_addr10 64) byte10)
          (bang_memi (Sail.BitVec.zeroExtend p_addr11 64) byte11)
          (bang_memi (Sail.BitVec.zeroExtend p_addr12 64) byte12)
          (bang_memi (Sail.BitVec.zeroExtend p_addr13 64) byte13)
          (bang_memi (Sail.BitVec.zeroExtend p_addr14 64) byte14)
          (bang_memi (Sail.BitVec.zeroExtend p_addr15 64) byte15)
          (bang_memi (Sail.BitVec.zeroExtend p_addr16 64) byte16)
          (bang_memi (Sail.BitVec.zeroExtend p_addr17 64) byte17)
          (bang_memi (Sail.BitVec.zeroExtend p_addr18 64) byte18)
          (bang_memi (Sail.BitVec.zeroExtend p_addr19 64) byte19)
          (bang_memi (Sail.BitVec.zeroExtend p_addr20 64) byte20)
          (bang_memi (Sail.BitVec.zeroExtend p_addr21 64) byte21)
          (bang_memi (Sail.BitVec.zeroExtend p_addr22 64) byte22)
          (bang_memi (Sail.BitVec.zeroExtend p_addr23 64) byte23)
          (bang_memi (Sail.BitVec.zeroExtend p_addr24 64) byte24)
          (bang_memi (Sail.BitVec.zeroExtend p_addr25 64) byte25)
          (bang_memi (Sail.BitVec.zeroExtend p_addr26 64) byte26)
          (bang_memi (Sail.BitVec.zeroExtend p_addr27 64) byte27)
          (bang_memi (Sail.BitVec.zeroExtend p_addr28 64) byte28)
          (bang_memi (Sail.BitVec.zeroExtend p_addr29 64) byte29)
          (bang_memi (Sail.BitVec.zeroExtend p_addr30 64) byte30)
          (bang_memi (Sail.BitVec.zeroExtend p_addr31 64) byte31)))
  else (x86_model_error "wml256")

def rml512 (lin_addr : (BitVec 48)) (r_x : String) : SailM (BitVec 512) := do
  (assert (← (canonical_address_p (BitVec.toInt lin_addr))) "./linear_memory.sail:490.46-490.47")
  let _63_plus_lin_addr : (sbits 49) := (bits_of_int (63 +i (BitVec.toInt lin_addr)) 49)
  if ((← (canonical_address_p (BitVec.toInt _63_plus_lin_addr))) : Bool)
  then
    (do
      if ((← readReg app_view) : Bool)
      then (rb 64 lin_addr r_x)
      else
        (do
          let p_addr0 ← (( do (la_to_pa lin_addr r_x) ) : SailM (BitVec 52) )
          let one__plus_lin_addr : (sbits 49) := (bits_of_int (1 +i (BitVec.toInt lin_addr)) 49)
          let p_addr1 ← (( do (la_to_pa (Sail.BitVec.truncate one__plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _2_plus_lin_addr : (sbits 50) := (bits_of_int (2 +i (BitVec.toInt lin_addr)) 50)
          let p_addr2 ← (( do (la_to_pa (Sail.BitVec.truncate _2_plus_lin_addr 48) r_x) ) : SailM
            (BitVec 52) )
          let three__plus_lin_addr : (sbits 51) := (bits_of_int (3 +i (BitVec.toInt lin_addr)) 51)
          let p_addr3 ← (( do (la_to_pa (Sail.BitVec.truncate three__plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _4_plus_lin_addr : (sbits 52) := (bits_of_int (4 +i (BitVec.toInt lin_addr)) 52)
          let p_addr4 ← (( do (la_to_pa (Sail.BitVec.truncate _4_plus_lin_addr 48) r_x) ) : SailM
            (BitVec 52) )
          let five__plus_lin_addr : (sbits 53) := (bits_of_int (5 +i (BitVec.toInt lin_addr)) 53)
          let p_addr5 ← (( do (la_to_pa (Sail.BitVec.truncate five__plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _6_plus_lin_addr : (sbits 54) := (bits_of_int (6 +i (BitVec.toInt lin_addr)) 54)
          let p_addr6 ← (( do (la_to_pa (Sail.BitVec.truncate _6_plus_lin_addr 48) r_x) ) : SailM
            (BitVec 52) )
          let seven__plus_lin_addr : (sbits 55) := (bits_of_int (7 +i (BitVec.toInt lin_addr)) 55)
          let p_addr7 ← (( do (la_to_pa (Sail.BitVec.truncate seven__plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _8_plus_lin_addr : (sbits 56) := (bits_of_int (8 +i (BitVec.toInt lin_addr)) 56)
          let p_addr8 ← (( do (la_to_pa (Sail.BitVec.truncate _8_plus_lin_addr 48) r_x) ) : SailM
            (BitVec 52) )
          let nine__plus_lin_addr : (sbits 57) := (bits_of_int (9 +i (BitVec.toInt lin_addr)) 57)
          let p_addr9 ← (( do (la_to_pa (Sail.BitVec.truncate nine__plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let one_0_plus_lin_addr : (sbits 58) := (bits_of_int (10 +i (BitVec.toInt lin_addr)) 58)
          let p_addr10 ← (( do (la_to_pa (Sail.BitVec.truncate one_0_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let one_1_plus_lin_addr : (sbits 59) := (bits_of_int (11 +i (BitVec.toInt lin_addr)) 59)
          let p_addr11 ← (( do (la_to_pa (Sail.BitVec.truncate one_1_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let one_2_plus_lin_addr : (sbits 60) := (bits_of_int (12 +i (BitVec.toInt lin_addr)) 60)
          let p_addr12 ← (( do (la_to_pa (Sail.BitVec.truncate one_2_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let one_3_plus_lin_addr : (sbits 61) := (bits_of_int (13 +i (BitVec.toInt lin_addr)) 61)
          let p_addr13 ← (( do (la_to_pa (Sail.BitVec.truncate one_3_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let one_4_plus_lin_addr : (sbits 62) := (bits_of_int (14 +i (BitVec.toInt lin_addr)) 62)
          let p_addr14 ← (( do (la_to_pa (Sail.BitVec.truncate one_4_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let one_5_plus_lin_addr : (sbits 63) := (bits_of_int (15 +i (BitVec.toInt lin_addr)) 63)
          let p_addr15 ← (( do (la_to_pa (Sail.BitVec.truncate one_5_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let n16_plus_lin_addr : (sbits 63) := (bits_of_int (16 +i (BitVec.toInt lin_addr)) 63)
          let p_addr16 ← (( do (la_to_pa (Sail.BitVec.truncate n16_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let one_7_plus_lin_addr : (sbits 65) := (bits_of_int (17 +i (BitVec.toInt lin_addr)) 65)
          let p_addr17 ← (( do (la_to_pa (Sail.BitVec.truncate one_7_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let one_8_plus_lin_addr : (sbits 66) := (bits_of_int (18 +i (BitVec.toInt lin_addr)) 66)
          let p_addr18 ← (( do (la_to_pa (Sail.BitVec.truncate one_8_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let one_9_plus_lin_addr : (sbits 67) := (bits_of_int (19 +i (BitVec.toInt lin_addr)) 67)
          let p_addr19 ← (( do (la_to_pa (Sail.BitVec.truncate one_9_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _20_plus_lin_addr : (sbits 68) := (bits_of_int (20 +i (BitVec.toInt lin_addr)) 68)
          let p_addr20 ← (( do (la_to_pa (Sail.BitVec.truncate _20_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _21_plus_lin_addr : (sbits 69) := (bits_of_int (21 +i (BitVec.toInt lin_addr)) 69)
          let p_addr21 ← (( do (la_to_pa (Sail.BitVec.truncate _21_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _22_plus_lin_addr : (sbits 70) := (bits_of_int (22 +i (BitVec.toInt lin_addr)) 70)
          let p_addr22 ← (( do (la_to_pa (Sail.BitVec.truncate _22_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _23_plus_lin_addr : (sbits 71) := (bits_of_int (23 +i (BitVec.toInt lin_addr)) 71)
          let p_addr23 ← (( do (la_to_pa (Sail.BitVec.truncate _23_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _24_plus_lin_addr : (sbits 72) := (bits_of_int (24 +i (BitVec.toInt lin_addr)) 72)
          let p_addr24 ← (( do (la_to_pa (Sail.BitVec.truncate _24_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _25_plus_lin_addr : (sbits 73) := (bits_of_int (25 +i (BitVec.toInt lin_addr)) 73)
          let p_addr25 ← (( do (la_to_pa (Sail.BitVec.truncate _25_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _26_plus_lin_addr : (sbits 74) := (bits_of_int (26 +i (BitVec.toInt lin_addr)) 74)
          let p_addr26 ← (( do (la_to_pa (Sail.BitVec.truncate _26_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _27_plus_lin_addr : (sbits 75) := (bits_of_int (27 +i (BitVec.toInt lin_addr)) 75)
          let p_addr27 ← (( do (la_to_pa (Sail.BitVec.truncate _27_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _28_plus_lin_addr : (sbits 76) := (bits_of_int (28 +i (BitVec.toInt lin_addr)) 76)
          let p_addr28 ← (( do (la_to_pa (Sail.BitVec.truncate _28_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _29_plus_lin_addr : (sbits 77) := (bits_of_int (29 +i (BitVec.toInt lin_addr)) 77)
          let p_addr29 ← (( do (la_to_pa (Sail.BitVec.truncate _29_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let three_0_plus_lin_addr : (sbits 78) := (bits_of_int (30 +i (BitVec.toInt lin_addr)) 78)
          let p_addr30 ← (( do (la_to_pa (Sail.BitVec.truncate three_0_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let three_1_plus_lin_addr : (sbits 79) := (bits_of_int (31 +i (BitVec.toInt lin_addr)) 79)
          let p_addr31 ← (( do (la_to_pa (Sail.BitVec.truncate three_1_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let n32_plus_lin_addr : (sbits 80) := (bits_of_int (32 +i (BitVec.toInt lin_addr)) 80)
          let p_addr32 ← (( do (la_to_pa (Sail.BitVec.truncate n32_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let three_3_plus_lin_addr : (sbits 81) := (bits_of_int (33 +i (BitVec.toInt lin_addr)) 81)
          let p_addr33 ← (( do (la_to_pa (Sail.BitVec.truncate three_3_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let three_4_plus_lin_addr : (sbits 82) := (bits_of_int (34 +i (BitVec.toInt lin_addr)) 82)
          let p_addr34 ← (( do (la_to_pa (Sail.BitVec.truncate three_4_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let three_5_plus_lin_addr : (sbits 83) := (bits_of_int (35 +i (BitVec.toInt lin_addr)) 83)
          let p_addr35 ← (( do (la_to_pa (Sail.BitVec.truncate three_5_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let three_6_plus_lin_addr : (sbits 84) := (bits_of_int (36 +i (BitVec.toInt lin_addr)) 84)
          let p_addr36 ← (( do (la_to_pa (Sail.BitVec.truncate three_6_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let three_7_plus_lin_addr : (sbits 85) := (bits_of_int (37 +i (BitVec.toInt lin_addr)) 85)
          let p_addr37 ← (( do (la_to_pa (Sail.BitVec.truncate three_7_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let three_8_plus_lin_addr : (sbits 86) := (bits_of_int (38 +i (BitVec.toInt lin_addr)) 86)
          let p_addr38 ← (( do (la_to_pa (Sail.BitVec.truncate three_8_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let three_9_plus_lin_addr : (sbits 87) := (bits_of_int (39 +i (BitVec.toInt lin_addr)) 87)
          let p_addr39 ← (( do (la_to_pa (Sail.BitVec.truncate three_9_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _40_plus_lin_addr : (sbits 88) := (bits_of_int (40 +i (BitVec.toInt lin_addr)) 88)
          let p_addr40 ← (( do (la_to_pa (Sail.BitVec.truncate _40_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _41_plus_lin_addr : (sbits 89) := (bits_of_int (41 +i (BitVec.toInt lin_addr)) 89)
          let p_addr41 ← (( do (la_to_pa (Sail.BitVec.truncate _41_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _42_plus_lin_addr : (sbits 90) := (bits_of_int (42 +i (BitVec.toInt lin_addr)) 90)
          let p_addr42 ← (( do (la_to_pa (Sail.BitVec.truncate _42_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _43_plus_lin_addr : (sbits 91) := (bits_of_int (43 +i (BitVec.toInt lin_addr)) 91)
          let p_addr43 ← (( do (la_to_pa (Sail.BitVec.truncate _43_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _44_plus_lin_addr : (sbits 92) := (bits_of_int (44 +i (BitVec.toInt lin_addr)) 92)
          let p_addr44 ← (( do (la_to_pa (Sail.BitVec.truncate _44_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _45_plus_lin_addr : (sbits 93) := (bits_of_int (45 +i (BitVec.toInt lin_addr)) 93)
          let p_addr45 ← (( do (la_to_pa (Sail.BitVec.truncate _45_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _46_plus_lin_addr : (sbits 94) := (bits_of_int (46 +i (BitVec.toInt lin_addr)) 94)
          let p_addr46 ← (( do (la_to_pa (Sail.BitVec.truncate _46_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _47_plus_lin_addr : (sbits 95) := (bits_of_int (47 +i (BitVec.toInt lin_addr)) 95)
          let p_addr47 ← (( do (la_to_pa (Sail.BitVec.truncate _47_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _48_plus_lin_addr : (sbits 96) := (bits_of_int (48 +i (BitVec.toInt lin_addr)) 96)
          let p_addr48 ← (( do (la_to_pa (Sail.BitVec.truncate _48_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _49_plus_lin_addr : (sbits 97) := (bits_of_int (49 +i (BitVec.toInt lin_addr)) 97)
          let p_addr49 ← (( do (la_to_pa (Sail.BitVec.truncate _49_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let five_0_plus_lin_addr : (sbits 98) := (bits_of_int (50 +i (BitVec.toInt lin_addr)) 98)
          let p_addr50 ← (( do (la_to_pa (Sail.BitVec.truncate five_0_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let five_1_plus_lin_addr : (sbits 99) := (bits_of_int (51 +i (BitVec.toInt lin_addr)) 99)
          let p_addr51 ← (( do (la_to_pa (Sail.BitVec.truncate five_1_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let five_2_plus_lin_addr : (sbits 100) :=
            (bits_of_int (52 +i (BitVec.toInt lin_addr)) 100)
          let p_addr52 ← (( do (la_to_pa (Sail.BitVec.truncate five_2_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let five_3_plus_lin_addr : (sbits 101) :=
            (bits_of_int (53 +i (BitVec.toInt lin_addr)) 101)
          let p_addr53 ← (( do (la_to_pa (Sail.BitVec.truncate five_3_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let five_4_plus_lin_addr : (sbits 102) :=
            (bits_of_int (54 +i (BitVec.toInt lin_addr)) 102)
          let p_addr54 ← (( do (la_to_pa (Sail.BitVec.truncate five_4_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let five_5_plus_lin_addr : (sbits 103) :=
            (bits_of_int (55 +i (BitVec.toInt lin_addr)) 103)
          let p_addr55 ← (( do (la_to_pa (Sail.BitVec.truncate five_5_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let five_6_plus_lin_addr : (sbits 104) :=
            (bits_of_int (56 +i (BitVec.toInt lin_addr)) 104)
          let p_addr56 ← (( do (la_to_pa (Sail.BitVec.truncate five_6_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let five_7_plus_lin_addr : (sbits 105) :=
            (bits_of_int (57 +i (BitVec.toInt lin_addr)) 105)
          let p_addr57 ← (( do (la_to_pa (Sail.BitVec.truncate five_7_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let five_8_plus_lin_addr : (sbits 106) :=
            (bits_of_int (58 +i (BitVec.toInt lin_addr)) 106)
          let p_addr58 ← (( do (la_to_pa (Sail.BitVec.truncate five_8_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let five_9_plus_lin_addr : (sbits 107) :=
            (bits_of_int (59 +i (BitVec.toInt lin_addr)) 107)
          let p_addr59 ← (( do (la_to_pa (Sail.BitVec.truncate five_9_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _60_plus_lin_addr : (sbits 108) := (bits_of_int (60 +i (BitVec.toInt lin_addr)) 108)
          let p_addr60 ← (( do (la_to_pa (Sail.BitVec.truncate _60_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _61_plus_lin_addr : (sbits 109) := (bits_of_int (61 +i (BitVec.toInt lin_addr)) 109)
          let p_addr61 ← (( do (la_to_pa (Sail.BitVec.truncate _61_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _62_plus_lin_addr : (sbits 110) := (bits_of_int (62 +i (BitVec.toInt lin_addr)) 110)
          let p_addr62 ← (( do (la_to_pa (Sail.BitVec.truncate _62_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let _63_plus_lin_addr : (sbits 111) := (bits_of_int (63 +i (BitVec.toInt lin_addr)) 111)
          let p_addr63 ← (( do (la_to_pa (Sail.BitVec.truncate _63_plus_lin_addr 48) r_x) ) :
            SailM (BitVec 52) )
          let byte0 ← (( do (memi (Sail.BitVec.zeroExtend p_addr0 64)) ) : SailM (BitVec 8) )
          let byte1 ← (( do (memi (Sail.BitVec.zeroExtend p_addr1 64)) ) : SailM (BitVec 8) )
          let byte2 ← (( do (memi (Sail.BitVec.zeroExtend p_addr2 64)) ) : SailM (BitVec 8) )
          let byte3 ← (( do (memi (Sail.BitVec.zeroExtend p_addr3 64)) ) : SailM (BitVec 8) )
          let byte4 ← (( do (memi (Sail.BitVec.zeroExtend p_addr4 64)) ) : SailM (BitVec 8) )
          let byte5 ← (( do (memi (Sail.BitVec.zeroExtend p_addr5 64)) ) : SailM (BitVec 8) )
          let byte6 ← (( do (memi (Sail.BitVec.zeroExtend p_addr6 64)) ) : SailM (BitVec 8) )
          let byte7 ← (( do (memi (Sail.BitVec.zeroExtend p_addr7 64)) ) : SailM (BitVec 8) )
          let byte8 ← (( do (memi (Sail.BitVec.zeroExtend p_addr8 64)) ) : SailM (BitVec 8) )
          let byte9 ← (( do (memi (Sail.BitVec.zeroExtend p_addr9 64)) ) : SailM (BitVec 8) )
          let byte10 ← (( do (memi (Sail.BitVec.zeroExtend p_addr10 64)) ) : SailM (BitVec 8) )
          let byte11 ← (( do (memi (Sail.BitVec.zeroExtend p_addr11 64)) ) : SailM (BitVec 8) )
          let byte12 ← (( do (memi (Sail.BitVec.zeroExtend p_addr12 64)) ) : SailM (BitVec 8) )
          let byte13 ← (( do (memi (Sail.BitVec.zeroExtend p_addr13 64)) ) : SailM (BitVec 8) )
          let byte14 ← (( do (memi (Sail.BitVec.zeroExtend p_addr14 64)) ) : SailM (BitVec 8) )
          let byte15 ← (( do (memi (Sail.BitVec.zeroExtend p_addr15 64)) ) : SailM (BitVec 8) )
          let byte16 ← (( do (memi (Sail.BitVec.zeroExtend p_addr16 64)) ) : SailM (BitVec 8) )
          let byte17 ← (( do (memi (Sail.BitVec.zeroExtend p_addr17 64)) ) : SailM (BitVec 8) )
          let byte18 ← (( do (memi (Sail.BitVec.zeroExtend p_addr18 64)) ) : SailM (BitVec 8) )
          let byte19 ← (( do (memi (Sail.BitVec.zeroExtend p_addr19 64)) ) : SailM (BitVec 8) )
          let byte20 ← (( do (memi (Sail.BitVec.zeroExtend p_addr20 64)) ) : SailM (BitVec 8) )
          let byte21 ← (( do (memi (Sail.BitVec.zeroExtend p_addr21 64)) ) : SailM (BitVec 8) )
          let byte22 ← (( do (memi (Sail.BitVec.zeroExtend p_addr22 64)) ) : SailM (BitVec 8) )
          let byte23 ← (( do (memi (Sail.BitVec.zeroExtend p_addr23 64)) ) : SailM (BitVec 8) )
          let byte24 ← (( do (memi (Sail.BitVec.zeroExtend p_addr24 64)) ) : SailM (BitVec 8) )
          let byte25 ← (( do (memi (Sail.BitVec.zeroExtend p_addr25 64)) ) : SailM (BitVec 8) )
          let byte26 ← (( do (memi (Sail.BitVec.zeroExtend p_addr26 64)) ) : SailM (BitVec 8) )
          let byte27 ← (( do (memi (Sail.BitVec.zeroExtend p_addr27 64)) ) : SailM (BitVec 8) )
          let byte28 ← (( do (memi (Sail.BitVec.zeroExtend p_addr28 64)) ) : SailM (BitVec 8) )
          let byte29 ← (( do (memi (Sail.BitVec.zeroExtend p_addr29 64)) ) : SailM (BitVec 8) )
          let byte30 ← (( do (memi (Sail.BitVec.zeroExtend p_addr30 64)) ) : SailM (BitVec 8) )
          let byte31 ← (( do (memi (Sail.BitVec.zeroExtend p_addr31 64)) ) : SailM (BitVec 8) )
          let byte32 ← (( do (memi (Sail.BitVec.zeroExtend p_addr32 64)) ) : SailM (BitVec 8) )
          let byte33 ← (( do (memi (Sail.BitVec.zeroExtend p_addr33 64)) ) : SailM (BitVec 8) )
          let byte34 ← (( do (memi (Sail.BitVec.zeroExtend p_addr34 64)) ) : SailM (BitVec 8) )
          let byte35 ← (( do (memi (Sail.BitVec.zeroExtend p_addr35 64)) ) : SailM (BitVec 8) )
          let byte36 ← (( do (memi (Sail.BitVec.zeroExtend p_addr36 64)) ) : SailM (BitVec 8) )
          let byte37 ← (( do (memi (Sail.BitVec.zeroExtend p_addr37 64)) ) : SailM (BitVec 8) )
          let byte38 ← (( do (memi (Sail.BitVec.zeroExtend p_addr38 64)) ) : SailM (BitVec 8) )
          let byte39 ← (( do (memi (Sail.BitVec.zeroExtend p_addr39 64)) ) : SailM (BitVec 8) )
          let byte40 ← (( do (memi (Sail.BitVec.zeroExtend p_addr40 64)) ) : SailM (BitVec 8) )
          let byte41 ← (( do (memi (Sail.BitVec.zeroExtend p_addr41 64)) ) : SailM (BitVec 8) )
          let byte42 ← (( do (memi (Sail.BitVec.zeroExtend p_addr42 64)) ) : SailM (BitVec 8) )
          let byte43 ← (( do (memi (Sail.BitVec.zeroExtend p_addr43 64)) ) : SailM (BitVec 8) )
          let byte44 ← (( do (memi (Sail.BitVec.zeroExtend p_addr44 64)) ) : SailM (BitVec 8) )
          let byte45 ← (( do (memi (Sail.BitVec.zeroExtend p_addr45 64)) ) : SailM (BitVec 8) )
          let byte46 ← (( do (memi (Sail.BitVec.zeroExtend p_addr46 64)) ) : SailM (BitVec 8) )
          let byte47 ← (( do (memi (Sail.BitVec.zeroExtend p_addr47 64)) ) : SailM (BitVec 8) )
          let byte48 ← (( do (memi (Sail.BitVec.zeroExtend p_addr48 64)) ) : SailM (BitVec 8) )
          let byte49 ← (( do (memi (Sail.BitVec.zeroExtend p_addr49 64)) ) : SailM (BitVec 8) )
          let byte50 ← (( do (memi (Sail.BitVec.zeroExtend p_addr50 64)) ) : SailM (BitVec 8) )
          let byte51 ← (( do (memi (Sail.BitVec.zeroExtend p_addr51 64)) ) : SailM (BitVec 8) )
          let byte52 ← (( do (memi (Sail.BitVec.zeroExtend p_addr52 64)) ) : SailM (BitVec 8) )
          let byte53 ← (( do (memi (Sail.BitVec.zeroExtend p_addr53 64)) ) : SailM (BitVec 8) )
          let byte54 ← (( do (memi (Sail.BitVec.zeroExtend p_addr54 64)) ) : SailM (BitVec 8) )
          let byte55 ← (( do (memi (Sail.BitVec.zeroExtend p_addr55 64)) ) : SailM (BitVec 8) )
          let byte56 ← (( do (memi (Sail.BitVec.zeroExtend p_addr56 64)) ) : SailM (BitVec 8) )
          let byte57 ← (( do (memi (Sail.BitVec.zeroExtend p_addr57 64)) ) : SailM (BitVec 8) )
          let byte58 ← (( do (memi (Sail.BitVec.zeroExtend p_addr58 64)) ) : SailM (BitVec 8) )
          let byte59 ← (( do (memi (Sail.BitVec.zeroExtend p_addr59 64)) ) : SailM (BitVec 8) )
          let byte60 ← (( do (memi (Sail.BitVec.zeroExtend p_addr60 64)) ) : SailM (BitVec 8) )
          let byte61 ← (( do (memi (Sail.BitVec.zeroExtend p_addr61 64)) ) : SailM (BitVec 8) )
          let byte62 ← (( do (memi (Sail.BitVec.zeroExtend p_addr62 64)) ) : SailM (BitVec 8) )
          let byte63 ← (( do (memi (Sail.BitVec.zeroExtend p_addr63 64)) ) : SailM (BitVec 8) )
          (pure (byte63 +++ (byte62 +++ (byte61 +++ (byte60 +++ (byte59 +++ (byte58 +++ (byte57 +++ (byte56 +++ (byte55 +++ (byte54 +++ (byte53 +++ (byte52 +++ (byte51 +++ (byte50 +++ (byte49 +++ (byte48 +++ (byte47 +++ (byte46 +++ (byte45 +++ (byte44 +++ (byte43 +++ (byte42 +++ (byte41 +++ (byte40 +++ (byte39 +++ (byte38 +++ (byte37 +++ (byte36 +++ (byte35 +++ (byte34 +++ (byte33 +++ (byte32 +++ (byte31 +++ (byte30 +++ (byte29 +++ (byte28 +++ (byte27 +++ (byte26 +++ (byte25 +++ (byte24 +++ (byte23 +++ (byte22 +++ (byte21 +++ (byte20 +++ (byte19 +++ (byte18 +++ (byte17 +++ (byte16 +++ (byte15 +++ (byte14 +++ (byte13 +++ (byte12 +++ (byte11 +++ (byte10 +++ (byte9 +++ (byte8 +++ (byte7 +++ (byte6 +++ (byte5 +++ (byte4 +++ (byte3 +++ (byte2 +++ (byte1 +++ byte0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  else (x86_model_error "rml512")

def wml512 (lin_addr : (BitVec 48)) (sailval : (BitVec 512)) : SailM Unit := do
  (assert (← (canonical_address_p (BitVec.toInt lin_addr))) "./linear_memory.sail:693.46-693.47")
  let _63_plus_lin_addr : (sbits 49) := (bits_of_int (63 +i (BitVec.toInt lin_addr)) 49)
  if ((← (canonical_address_p (BitVec.toInt _63_plus_lin_addr))) : Bool)
  then
    (do
      if ((← readReg app_view) : Bool)
      then (wb 64 lin_addr ":W" sailval)
      else
        (do
          let p_addr0 ← (( do (la_to_pa lin_addr ":W") ) : SailM (BitVec 52) )
          let one__plus_lin_addr : (sbits 49) := (bits_of_int (1 +i (BitVec.toInt lin_addr)) 49)
          let p_addr1 ← (( do (la_to_pa (Sail.BitVec.truncate one__plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _2_plus_lin_addr : (sbits 50) := (bits_of_int (2 +i (BitVec.toInt lin_addr)) 50)
          let p_addr2 ← (( do (la_to_pa (Sail.BitVec.truncate _2_plus_lin_addr 48) ":W") ) : SailM
            (BitVec 52) )
          let three__plus_lin_addr : (sbits 51) := (bits_of_int (3 +i (BitVec.toInt lin_addr)) 51)
          let p_addr3 ← (( do (la_to_pa (Sail.BitVec.truncate three__plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _4_plus_lin_addr : (sbits 52) := (bits_of_int (4 +i (BitVec.toInt lin_addr)) 52)
          let p_addr4 ← (( do (la_to_pa (Sail.BitVec.truncate _4_plus_lin_addr 48) ":W") ) : SailM
            (BitVec 52) )
          let five__plus_lin_addr : (sbits 53) := (bits_of_int (5 +i (BitVec.toInt lin_addr)) 53)
          let p_addr5 ← (( do (la_to_pa (Sail.BitVec.truncate five__plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _6_plus_lin_addr : (sbits 54) := (bits_of_int (6 +i (BitVec.toInt lin_addr)) 54)
          let p_addr6 ← (( do (la_to_pa (Sail.BitVec.truncate _6_plus_lin_addr 48) ":W") ) : SailM
            (BitVec 52) )
          let seven__plus_lin_addr : (sbits 55) := (bits_of_int (7 +i (BitVec.toInt lin_addr)) 55)
          let p_addr7 ← (( do (la_to_pa (Sail.BitVec.truncate seven__plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _8_plus_lin_addr : (sbits 56) := (bits_of_int (8 +i (BitVec.toInt lin_addr)) 56)
          let p_addr8 ← (( do (la_to_pa (Sail.BitVec.truncate _8_plus_lin_addr 48) ":W") ) : SailM
            (BitVec 52) )
          let nine__plus_lin_addr : (sbits 57) := (bits_of_int (9 +i (BitVec.toInt lin_addr)) 57)
          let p_addr9 ← (( do (la_to_pa (Sail.BitVec.truncate nine__plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let one_0_plus_lin_addr : (sbits 58) := (bits_of_int (10 +i (BitVec.toInt lin_addr)) 58)
          let p_addr10 ← (( do (la_to_pa (Sail.BitVec.truncate one_0_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let one_1_plus_lin_addr : (sbits 59) := (bits_of_int (11 +i (BitVec.toInt lin_addr)) 59)
          let p_addr11 ← (( do (la_to_pa (Sail.BitVec.truncate one_1_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let one_2_plus_lin_addr : (sbits 60) := (bits_of_int (12 +i (BitVec.toInt lin_addr)) 60)
          let p_addr12 ← (( do (la_to_pa (Sail.BitVec.truncate one_2_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let one_3_plus_lin_addr : (sbits 61) := (bits_of_int (13 +i (BitVec.toInt lin_addr)) 61)
          let p_addr13 ← (( do (la_to_pa (Sail.BitVec.truncate one_3_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let one_4_plus_lin_addr : (sbits 62) := (bits_of_int (14 +i (BitVec.toInt lin_addr)) 62)
          let p_addr14 ← (( do (la_to_pa (Sail.BitVec.truncate one_4_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let one_5_plus_lin_addr : (sbits 63) := (bits_of_int (15 +i (BitVec.toInt lin_addr)) 63)
          let p_addr15 ← (( do (la_to_pa (Sail.BitVec.truncate one_5_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let n16_plus_lin_addr : (sbits 64) := (bits_of_int (16 +i (BitVec.toInt lin_addr)) 64)
          let p_addr16 ← (( do (la_to_pa (Sail.BitVec.truncate n16_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let one_7_plus_lin_addr : (sbits 65) := (bits_of_int (17 +i (BitVec.toInt lin_addr)) 65)
          let p_addr17 ← (( do (la_to_pa (Sail.BitVec.truncate one_7_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let one_8_plus_lin_addr : (sbits 66) := (bits_of_int (18 +i (BitVec.toInt lin_addr)) 66)
          let p_addr18 ← (( do (la_to_pa (Sail.BitVec.truncate one_8_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let one_9_plus_lin_addr : (sbits 67) := (bits_of_int (19 +i (BitVec.toInt lin_addr)) 67)
          let p_addr19 ← (( do (la_to_pa (Sail.BitVec.truncate one_9_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _20_plus_lin_addr : (sbits 68) := (bits_of_int (20 +i (BitVec.toInt lin_addr)) 68)
          let p_addr20 ← (( do (la_to_pa (Sail.BitVec.truncate _20_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _21_plus_lin_addr : (sbits 69) := (bits_of_int (21 +i (BitVec.toInt lin_addr)) 69)
          let p_addr21 ← (( do (la_to_pa (Sail.BitVec.truncate _21_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _22_plus_lin_addr : (sbits 70) := (bits_of_int (22 +i (BitVec.toInt lin_addr)) 70)
          let p_addr22 ← (( do (la_to_pa (Sail.BitVec.truncate _22_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _23_plus_lin_addr : (sbits 71) := (bits_of_int (23 +i (BitVec.toInt lin_addr)) 71)
          let p_addr23 ← (( do (la_to_pa (Sail.BitVec.truncate _23_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _24_plus_lin_addr : (sbits 72) := (bits_of_int (24 +i (BitVec.toInt lin_addr)) 72)
          let p_addr24 ← (( do (la_to_pa (Sail.BitVec.truncate _24_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _25_plus_lin_addr : (sbits 73) := (bits_of_int (25 +i (BitVec.toInt lin_addr)) 73)
          let p_addr25 ← (( do (la_to_pa (Sail.BitVec.truncate _25_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _26_plus_lin_addr : (sbits 74) := (bits_of_int (26 +i (BitVec.toInt lin_addr)) 74)
          let p_addr26 ← (( do (la_to_pa (Sail.BitVec.truncate _26_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _27_plus_lin_addr : (sbits 75) := (bits_of_int (27 +i (BitVec.toInt lin_addr)) 75)
          let p_addr27 ← (( do (la_to_pa (Sail.BitVec.truncate _27_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _28_plus_lin_addr : (sbits 76) := (bits_of_int (28 +i (BitVec.toInt lin_addr)) 76)
          let p_addr28 ← (( do (la_to_pa (Sail.BitVec.truncate _28_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _29_plus_lin_addr : (sbits 77) := (bits_of_int (29 +i (BitVec.toInt lin_addr)) 77)
          let p_addr29 ← (( do (la_to_pa (Sail.BitVec.truncate _29_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let three_0_plus_lin_addr : (sbits 78) := (bits_of_int (30 +i (BitVec.toInt lin_addr)) 78)
          let p_addr30 ← (( do (la_to_pa (Sail.BitVec.truncate three_0_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let three_1_plus_lin_addr : (sbits 79) := (bits_of_int (31 +i (BitVec.toInt lin_addr)) 79)
          let p_addr31 ← (( do (la_to_pa (Sail.BitVec.truncate three_1_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let n32_plus_lin_addr : (sbits 80) := (bits_of_int (32 +i (BitVec.toInt lin_addr)) 80)
          let p_addr32 ← (( do (la_to_pa (Sail.BitVec.truncate n32_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let three_3_plus_lin_addr : (sbits 81) := (bits_of_int (33 +i (BitVec.toInt lin_addr)) 81)
          let p_addr33 ← (( do (la_to_pa (Sail.BitVec.truncate three_3_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let three_4_plus_lin_addr : (sbits 82) := (bits_of_int (34 +i (BitVec.toInt lin_addr)) 82)
          let p_addr34 ← (( do (la_to_pa (Sail.BitVec.truncate three_4_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let three_5_plus_lin_addr : (sbits 83) := (bits_of_int (35 +i (BitVec.toInt lin_addr)) 83)
          let p_addr35 ← (( do (la_to_pa (Sail.BitVec.truncate three_5_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let three_6_plus_lin_addr : (sbits 84) := (bits_of_int (36 +i (BitVec.toInt lin_addr)) 84)
          let p_addr36 ← (( do (la_to_pa (Sail.BitVec.truncate three_6_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let three_7_plus_lin_addr : (sbits 85) := (bits_of_int (37 +i (BitVec.toInt lin_addr)) 85)
          let p_addr37 ← (( do (la_to_pa (Sail.BitVec.truncate three_7_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let three_8_plus_lin_addr : (sbits 86) := (bits_of_int (38 +i (BitVec.toInt lin_addr)) 86)
          let p_addr38 ← (( do (la_to_pa (Sail.BitVec.truncate three_8_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let three_9_plus_lin_addr : (sbits 87) := (bits_of_int (39 +i (BitVec.toInt lin_addr)) 87)
          let p_addr39 ← (( do (la_to_pa (Sail.BitVec.truncate three_9_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _40_plus_lin_addr : (sbits 88) := (bits_of_int (40 +i (BitVec.toInt lin_addr)) 88)
          let p_addr40 ← (( do (la_to_pa (Sail.BitVec.truncate _40_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _41_plus_lin_addr : (sbits 89) := (bits_of_int (41 +i (BitVec.toInt lin_addr)) 89)
          let p_addr41 ← (( do (la_to_pa (Sail.BitVec.truncate _41_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _42_plus_lin_addr : (sbits 90) := (bits_of_int (42 +i (BitVec.toInt lin_addr)) 90)
          let p_addr42 ← (( do (la_to_pa (Sail.BitVec.truncate _42_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _43_plus_lin_addr : (sbits 91) := (bits_of_int (43 +i (BitVec.toInt lin_addr)) 91)
          let p_addr43 ← (( do (la_to_pa (Sail.BitVec.truncate _43_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _44_plus_lin_addr : (sbits 92) := (bits_of_int (44 +i (BitVec.toInt lin_addr)) 92)
          let p_addr44 ← (( do (la_to_pa (Sail.BitVec.truncate _44_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _45_plus_lin_addr : (sbits 93) := (bits_of_int (45 +i (BitVec.toInt lin_addr)) 93)
          let p_addr45 ← (( do (la_to_pa (Sail.BitVec.truncate _45_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _46_plus_lin_addr : (sbits 94) := (bits_of_int (46 +i (BitVec.toInt lin_addr)) 94)
          let p_addr46 ← (( do (la_to_pa (Sail.BitVec.truncate _46_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _47_plus_lin_addr : (sbits 95) := (bits_of_int (47 +i (BitVec.toInt lin_addr)) 95)
          let p_addr47 ← (( do (la_to_pa (Sail.BitVec.truncate _47_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _48_plus_lin_addr : (sbits 96) := (bits_of_int (48 +i (BitVec.toInt lin_addr)) 96)
          let p_addr48 ← (( do (la_to_pa (Sail.BitVec.truncate _48_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _49_plus_lin_addr : (sbits 97) := (bits_of_int (49 +i (BitVec.toInt lin_addr)) 97)
          let p_addr49 ← (( do (la_to_pa (Sail.BitVec.truncate _49_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let five_0_plus_lin_addr : (sbits 98) := (bits_of_int (50 +i (BitVec.toInt lin_addr)) 98)
          let p_addr50 ← (( do (la_to_pa (Sail.BitVec.truncate five_0_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let five_1_plus_lin_addr : (sbits 99) := (bits_of_int (51 +i (BitVec.toInt lin_addr)) 99)
          let p_addr51 ← (( do (la_to_pa (Sail.BitVec.truncate five_1_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let five_2_plus_lin_addr : (sbits 100) :=
            (bits_of_int (52 +i (BitVec.toInt lin_addr)) 100)
          let p_addr52 ← (( do (la_to_pa (Sail.BitVec.truncate five_2_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let five_3_plus_lin_addr : (sbits 101) :=
            (bits_of_int (53 +i (BitVec.toInt lin_addr)) 101)
          let p_addr53 ← (( do (la_to_pa (Sail.BitVec.truncate five_3_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let five_4_plus_lin_addr : (sbits 102) :=
            (bits_of_int (54 +i (BitVec.toInt lin_addr)) 102)
          let p_addr54 ← (( do (la_to_pa (Sail.BitVec.truncate five_4_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let five_5_plus_lin_addr : (sbits 103) :=
            (bits_of_int (55 +i (BitVec.toInt lin_addr)) 103)
          let p_addr55 ← (( do (la_to_pa (Sail.BitVec.truncate five_5_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let five_6_plus_lin_addr : (sbits 104) :=
            (bits_of_int (56 +i (BitVec.toInt lin_addr)) 104)
          let p_addr56 ← (( do (la_to_pa (Sail.BitVec.truncate five_6_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let five_7_plus_lin_addr : (sbits 105) :=
            (bits_of_int (57 +i (BitVec.toInt lin_addr)) 105)
          let p_addr57 ← (( do (la_to_pa (Sail.BitVec.truncate five_7_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let five_8_plus_lin_addr : (sbits 106) :=
            (bits_of_int (58 +i (BitVec.toInt lin_addr)) 106)
          let p_addr58 ← (( do (la_to_pa (Sail.BitVec.truncate five_8_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let five_9_plus_lin_addr : (sbits 107) :=
            (bits_of_int (59 +i (BitVec.toInt lin_addr)) 107)
          let p_addr59 ← (( do (la_to_pa (Sail.BitVec.truncate five_9_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _60_plus_lin_addr : (sbits 108) := (bits_of_int (60 +i (BitVec.toInt lin_addr)) 108)
          let p_addr60 ← (( do (la_to_pa (Sail.BitVec.truncate _60_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _61_plus_lin_addr : (sbits 109) := (bits_of_int (61 +i (BitVec.toInt lin_addr)) 109)
          let p_addr61 ← (( do (la_to_pa (Sail.BitVec.truncate _61_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _62_plus_lin_addr : (sbits 110) := (bits_of_int (62 +i (BitVec.toInt lin_addr)) 110)
          let p_addr62 ← (( do (la_to_pa (Sail.BitVec.truncate _62_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let _63_plus_lin_addr : (sbits 111) := (bits_of_int (63 +i (BitVec.toInt lin_addr)) 111)
          let p_addr63 ← (( do (la_to_pa (Sail.BitVec.truncate _63_plus_lin_addr 48) ":W") ) :
            SailM (BitVec 52) )
          let byte0 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 7 0)
          let byte1 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 15 8)
          let byte2 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 23 16)
          let byte3 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 31 24)
          let byte4 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 39 32)
          let byte5 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 47 40)
          let byte6 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 55 48)
          let byte7 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 63 56)
          let byte8 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 71 64)
          let byte9 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 79 72)
          let byte10 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 87 80)
          let byte11 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 95 88)
          let byte12 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 103 96)
          let byte13 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 111 104)
          let byte14 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 119 112)
          let byte15 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 127 120)
          let byte16 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 135 128)
          let byte17 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 143 136)
          let byte18 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 151 144)
          let byte19 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 159 152)
          let byte20 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 167 160)
          let byte21 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 175 168)
          let byte22 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 183 176)
          let byte23 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 191 184)
          let byte24 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 199 192)
          let byte25 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 207 200)
          let byte26 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 215 208)
          let byte27 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 223 216)
          let byte28 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 231 224)
          let byte29 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 239 232)
          let byte30 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 247 240)
          let byte31 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 255 248)
          let byte32 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 263 256)
          let byte33 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 271 264)
          let byte34 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 279 272)
          let byte35 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 287 280)
          let byte36 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 295 288)
          let byte37 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 303 296)
          let byte38 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 311 304)
          let byte39 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 319 312)
          let byte40 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 327 320)
          let byte41 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 335 328)
          let byte42 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 343 336)
          let byte43 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 351 344)
          let byte44 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 359 352)
          let byte45 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 367 360)
          let byte46 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 375 368)
          let byte47 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 383 376)
          let byte48 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 391 384)
          let byte49 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 399 392)
          let byte50 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 407 400)
          let byte51 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 415 408)
          let byte52 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 423 416)
          let byte53 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 431 424)
          let byte54 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 439 432)
          let byte55 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 447 440)
          let byte56 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 455 448)
          let byte57 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 463 456)
          let byte58 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 471 464)
          let byte59 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 479 472)
          let byte60 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 487 480)
          let byte61 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 495 488)
          let byte62 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 503 496)
          let byte63 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 511 504)
          (bang_memi (Sail.BitVec.zeroExtend p_addr0 64) byte0)
          (bang_memi (Sail.BitVec.zeroExtend p_addr1 64) byte1)
          (bang_memi (Sail.BitVec.zeroExtend p_addr2 64) byte2)
          (bang_memi (Sail.BitVec.zeroExtend p_addr3 64) byte3)
          (bang_memi (Sail.BitVec.zeroExtend p_addr4 64) byte4)
          (bang_memi (Sail.BitVec.zeroExtend p_addr5 64) byte5)
          (bang_memi (Sail.BitVec.zeroExtend p_addr6 64) byte6)
          (bang_memi (Sail.BitVec.zeroExtend p_addr7 64) byte7)
          (bang_memi (Sail.BitVec.zeroExtend p_addr8 64) byte8)
          (bang_memi (Sail.BitVec.zeroExtend p_addr9 64) byte9)
          (bang_memi (Sail.BitVec.zeroExtend p_addr10 64) byte10)
          (bang_memi (Sail.BitVec.zeroExtend p_addr11 64) byte11)
          (bang_memi (Sail.BitVec.zeroExtend p_addr12 64) byte12)
          (bang_memi (Sail.BitVec.zeroExtend p_addr13 64) byte13)
          (bang_memi (Sail.BitVec.zeroExtend p_addr14 64) byte14)
          (bang_memi (Sail.BitVec.zeroExtend p_addr15 64) byte15)
          (bang_memi (Sail.BitVec.zeroExtend p_addr16 64) byte16)
          (bang_memi (Sail.BitVec.zeroExtend p_addr17 64) byte17)
          (bang_memi (Sail.BitVec.zeroExtend p_addr18 64) byte18)
          (bang_memi (Sail.BitVec.zeroExtend p_addr19 64) byte19)
          (bang_memi (Sail.BitVec.zeroExtend p_addr20 64) byte20)
          (bang_memi (Sail.BitVec.zeroExtend p_addr21 64) byte21)
          (bang_memi (Sail.BitVec.zeroExtend p_addr22 64) byte22)
          (bang_memi (Sail.BitVec.zeroExtend p_addr23 64) byte23)
          (bang_memi (Sail.BitVec.zeroExtend p_addr24 64) byte24)
          (bang_memi (Sail.BitVec.zeroExtend p_addr25 64) byte25)
          (bang_memi (Sail.BitVec.zeroExtend p_addr26 64) byte26)
          (bang_memi (Sail.BitVec.zeroExtend p_addr27 64) byte27)
          (bang_memi (Sail.BitVec.zeroExtend p_addr28 64) byte28)
          (bang_memi (Sail.BitVec.zeroExtend p_addr29 64) byte29)
          (bang_memi (Sail.BitVec.zeroExtend p_addr30 64) byte30)
          (bang_memi (Sail.BitVec.zeroExtend p_addr31 64) byte31)
          (bang_memi (Sail.BitVec.zeroExtend p_addr32 64) byte32)
          (bang_memi (Sail.BitVec.zeroExtend p_addr33 64) byte33)
          (bang_memi (Sail.BitVec.zeroExtend p_addr34 64) byte34)
          (bang_memi (Sail.BitVec.zeroExtend p_addr35 64) byte35)
          (bang_memi (Sail.BitVec.zeroExtend p_addr36 64) byte36)
          (bang_memi (Sail.BitVec.zeroExtend p_addr37 64) byte37)
          (bang_memi (Sail.BitVec.zeroExtend p_addr38 64) byte38)
          (bang_memi (Sail.BitVec.zeroExtend p_addr39 64) byte39)
          (bang_memi (Sail.BitVec.zeroExtend p_addr40 64) byte40)
          (bang_memi (Sail.BitVec.zeroExtend p_addr41 64) byte41)
          (bang_memi (Sail.BitVec.zeroExtend p_addr42 64) byte42)
          (bang_memi (Sail.BitVec.zeroExtend p_addr43 64) byte43)
          (bang_memi (Sail.BitVec.zeroExtend p_addr44 64) byte44)
          (bang_memi (Sail.BitVec.zeroExtend p_addr45 64) byte45)
          (bang_memi (Sail.BitVec.zeroExtend p_addr46 64) byte46)
          (bang_memi (Sail.BitVec.zeroExtend p_addr47 64) byte47)
          (bang_memi (Sail.BitVec.zeroExtend p_addr48 64) byte48)
          (bang_memi (Sail.BitVec.zeroExtend p_addr49 64) byte49)
          (bang_memi (Sail.BitVec.zeroExtend p_addr50 64) byte50)
          (bang_memi (Sail.BitVec.zeroExtend p_addr51 64) byte51)
          (bang_memi (Sail.BitVec.zeroExtend p_addr52 64) byte52)
          (bang_memi (Sail.BitVec.zeroExtend p_addr53 64) byte53)
          (bang_memi (Sail.BitVec.zeroExtend p_addr54 64) byte54)
          (bang_memi (Sail.BitVec.zeroExtend p_addr55 64) byte55)
          (bang_memi (Sail.BitVec.zeroExtend p_addr56 64) byte56)
          (bang_memi (Sail.BitVec.zeroExtend p_addr57 64) byte57)
          (bang_memi (Sail.BitVec.zeroExtend p_addr58 64) byte58)
          (bang_memi (Sail.BitVec.zeroExtend p_addr59 64) byte59)
          (bang_memi (Sail.BitVec.zeroExtend p_addr60 64) byte60)
          (bang_memi (Sail.BitVec.zeroExtend p_addr61 64) byte61)
          (bang_memi (Sail.BitVec.zeroExtend p_addr62 64) byte62)
          (bang_memi (Sail.BitVec.zeroExtend p_addr63 64) byte63)))
  else (x86_model_error "wml512")

/-- Type quantifiers: nbytes : Nat, List.elem nbytes [1, 2, 4, 6, 8, 10, 16, 32] -/
def rml_size (nbytes : Nat) (addr : (BitVec 48)) (r_x : String) : SailM (BitVec 256) := do
  match nbytes with
  | 1 => (pure (Sail.BitVec.zeroExtend (← (rml08 addr r_x)) 256))
  | 2 => (pure (Sail.BitVec.zeroExtend (← (rml16 addr r_x)) 256))
  | 4 => (pure (Sail.BitVec.zeroExtend (← (rml32 addr r_x)) 256))
  | 6 => (pure (Sail.BitVec.zeroExtend (← (rml48 addr r_x)) 256))
  | 8 => (pure (Sail.BitVec.zeroExtend (← (rml64 addr r_x)) 256))
  | 10 => (pure (Sail.BitVec.zeroExtend (← (rml80 addr r_x)) 256))
  | 16 => (pure (Sail.BitVec.zeroExtend (← (rml128 addr r_x)) 256))
  | 32 => (rml256 addr r_x)
  | _ =>
    (do
      if ((← (canonical_address_p ((Neg.neg 1) +i (nbytes +i (BitVec.toInt addr))))) : Bool)
      then (pure (sail_mask 256 (← (rb nbytes addr r_x))))
      else (x86_model_error "rml-size"))

/-- Type quantifiers: nbytes : Nat, List.elem nbytes [1, 2, 4, 8] -/
def riml_size (nbytes : Nat) (addr : (BitVec 48)) (r_x : String) : SailM (BitVec 64) := do
  match nbytes with
  | 1 => (pure (Sail.BitVec.signExtend (← (riml08 addr r_x)) 64))
  | 2 => (pure (Sail.BitVec.signExtend (← (riml16 addr r_x)) 64))
  | 4 => (pure (Sail.BitVec.signExtend (← (riml32 addr r_x)) 64))
  | 8 => (riml64 addr r_x)
  | _ => (x86_model_error "riml-size")

/-- Type quantifiers: sailval : Nat, nbytes : Nat, List.elem nbytes [1, 2, 4, 6, 8, 10, 16, 32], 0
  ≤ sailval -/
def wml_size (nbytes : Nat) (addr : (BitVec 48)) (sailval : Nat) : SailM Unit := do
  match nbytes with
  | 1 => (wml08 addr (bits_of_int sailval 8))
  | 2 => (wml16 addr (bits_of_int sailval 16))
  | 4 => (wml32 addr (bits_of_int sailval 32))
  | 6 => (wml48 addr (bits_of_int sailval 48))
  | 8 => (wml64 addr (bits_of_int sailval 64))
  | 10 => (wml80 addr (bits_of_int sailval 80))
  | 16 => (wml128 addr (bits_of_int sailval 128))
  | 32 => (wml256 addr (bits_of_int sailval 256))
  | _ =>
    (do
      if ((← (canonical_address_p ((Neg.neg 1) +i (nbytes +i (BitVec.toInt addr))))) : Bool)
      then (wb nbytes addr ":W" (bits_of_int sailval (8 *i nbytes)))
      else (x86_model_error "wml-size"))

/-- Type quantifiers: sailval : Int, nbytes : Nat, List.elem nbytes [1, 2, 4, 8] -/
def wiml_size (nbytes : Nat) (addr : (BitVec 48)) (sailval : Int) : SailM Unit := do
  match nbytes with
  | 1 => (wiml08 addr (bits_of_int sailval 8))
  | 2 => (wiml16 addr (bits_of_int sailval 16))
  | 4 => (wiml32 addr (bits_of_int sailval 32))
  | 8 => (wiml64 addr (bits_of_int sailval 64))
  | _ => (x86_model_error "wiml-size")

def write_canonical_address_to_memory_user_exec (lin_addr : (BitVec 48)) (canonical_address : (BitVec 48)) : SailM (Option String) := do
  (assert ((← readReg app_view) && (← (canonical_address_p (7 +i (BitVec.toInt lin_addr))))) "./linear_memory.sail:1017.69-1017.70")
  let canonical_address_low_nat : (BitVec 32) := (Sail.BitVec.truncate canonical_address 32)
  let canonical_address_high_int : (sbits 32) :=
    (Sail.BitVec.signExtend
      (Sail.BitVec.zeroExtend (Sail.BitVec.extractLsb canonical_address 47 32) 16) 32)
  (wml32 lin_addr canonical_address_low_nat)
  let next_addr : (sbits 49) := (bits_of_int (4 +i (BitVec.toInt lin_addr)) 49)
  if ((! (← (canonical_address_p (BitVec.toInt next_addr)))) : Bool)
  then (x86_model_error "wml64-canonical-address-user-view")
  else (pure ())
  (wiml32 (Sail.BitVec.truncate next_addr 48) canonical_address_high_int)
  (pure (none : (Option String)))

def write_canonical_address_to_memory (lin_addr : (BitVec 48)) (canonical_address : (BitVec 48)) : SailM Unit := do
  let seven__plus_lin_addr : (sbits 50) := (bits_of_int (7 +i (BitVec.toInt lin_addr)) 50)
  if ((← (canonical_address_p (BitVec.toInt seven__plus_lin_addr))) : Bool)
  then
    (do
      if ((← readReg app_view) : Bool)
      then (wb 8 lin_addr ":W" (loghead_bits 64 canonical_address))
      else
        (do
          let canonical_address_unsigned_val : (BitVec 64) := (loghead_bits 64 canonical_address)
          (wml64 lin_addr canonical_address_unsigned_val)))
  else (x86_model_error "write-canonical-address-to-memory-error")

