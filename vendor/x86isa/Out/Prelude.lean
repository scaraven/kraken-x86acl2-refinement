import Out.Out
import Out.Flow
import Out.Arith
import Out.Vector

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

def feature_flag_fn (feature : String) : Int :=
  1

/-- Type quantifiers: width : Int, bit_idx : Int, reg : Int, ecx : Int, eax : Int -/
def cpuid_flag_fn (eax : Int) (ecx : Int) (reg : Int) (bit_idx : Int) (width : Int) : Int :=
  if ((eax == 2147483656) : Bool)
  then
    (if ((reg == 0) : Bool)
    then
      (if ((width == 8) : Bool)
      then
        (if ((bit_idx == 0) : Bool)
        then 52
        else
          (if ((bit_idx == 8) : Bool)
          then 48
          else 0))
      else 0)
    else 1)
  else 1

def feature_flags_fn (features : (List String)) : Int :=
  match features with
  | [] => 1
  | (x :: xs) =>
    (if (((feature_flag_fn x) == 0) : Bool)
    then 0
    else (feature_flags_fn xs))

/-- Type quantifiers: k_a : Type -/
def x86_model_error (msg : String) : SailM k_a := do
  sailThrow ((Emsg (HAppend.hAppend "Model error: " msg)))

def x86_model_error_unit (msg : String) : SailM Unit := do
  sailThrow ((Emsg (HAppend.hAppend "Model error: " msg)))

/-- Type quantifiers: k_a : Type -/
def x86_fault (msg : String) : SailM k_a := do
  sailThrow ((Emsg (HAppend.hAppend "Fault: " msg)))

def undef_read_logic (_ : Unit) : SailM Nat := do
  (undefined_nat ())

/-- Type quantifiers: k_ex1110280_ : Bool -/
def bool_to_bits (b : Bool) : (BitVec 1) :=
  match b with
  | true => 1#1
  | false => 0#1

def bits_to_bool (b : (BitVec 1)) : Bool :=
  match b with
  | 1 => true
  | _ => false

/-- Type quantifiers: len : Nat, k_v : Nat, len ≥ 0 ∧ k_v ≥ 0 -/
def sail_mask_signed (len : Nat) (v : (BitVec k_v)) : (BitVec len) :=
  if ((len ≤b (Sail.BitVec.length v)) : Bool)
  then (Sail.BitVec.truncate v len)
  else (Sail.BitVec.signExtend v len)

/-- Type quantifiers: n : Nat, k_m : Nat, List.elem n [1, 2, 4, 8, 16] ∧ k_m > 0 -/
def trunc (n : Nat) (x : (BitVec k_m)) : (BitVec (8 * n)) :=
  (sail_mask (8 *i n) x)

/-- Type quantifiers: n : Nat, k_m : Nat, List.elem n [1, 2, 4, 8, 16] ∧ k_m > 0 -/
def trunc_signed (n : Nat) (x : (BitVec k_m)) : (BitVec (8 * n)) :=
  (sail_mask_signed (8 *i n) x)

/-- Type quantifiers: k_n : Int, low : Int, width : Int -/
def bitslice (x : (BitVec k_n)) (low : Int) (width : Int) : SailM (BitVec width) := do
  (assert (((Sail.BitVec.length x) ≥b 0) && ((low ≥b 0) && (width >b 0))) "prelude.sail:153.38-153.39")
  if (((low +i width) ≤b (Sail.BitVec.length x)) : Bool)
  then (pure (Sail.BitVec.extractLsb x ((low +i width) -i 1) low))
  else
    (if ((low <b ((Sail.BitVec.length x) -i 1)) : Bool)
    then
      (pure ((BitVec.zero ((low +i width) -i (Sail.BitVec.length x))) +++ (Sail.BitVec.extractLsb x
            ((Sail.BitVec.length x) -i 1) low)))
    else (pure (BitVec.zero width)))

/-- Type quantifiers: k_n : Int, low : Int, width : Int -/
def signed_bitslice (x : (BitVec k_n)) (low : Int) (width : Int) : SailM (BitVec width) := do
  (assert (((Sail.BitVec.length x) ≥b 0) && ((low ≥b 0) && (width >b 0))) "prelude.sail:167.38-167.39")
  if (((low +i width) ≤b (Sail.BitVec.length x)) : Bool)
  then (pure (Sail.BitVec.extractLsb x ((low +i width) -i 1) low))
  else
    (if ((low <b ((Sail.BitVec.length x) -i 1)) : Bool)
    then
      (pure ((BitVec.replicateBits (BitVec.join1 [(BitVec.access x ((Sail.BitVec.length x) -i 1))])
            ((low +i width) -i (Sail.BitVec.length x))) +++ (Sail.BitVec.extractLsb x
            ((Sail.BitVec.length x) -i 1) low)))
    else (pure (BitVec.zero width)))

/-- Type quantifiers: i : Int -/
def nat_of_int (i : Int) : SailM Nat := do
  (assert (i ≥b 0) "prelude.sail:180.15-180.16")
  (pure i)

/-- Type quantifiers: i : Int -/
def nfix (i : Int) : Nat :=
  if ((i ≥b 0) : Bool)
  then i
  else 0

/-- Type quantifiers: n : Int, m : Int, i : Int, n ≤ m -/
def check_range (n : Int) (m : Int) (i : Int) : SailM Int := do
  (assert ((n ≤b i) && (i ≤b m)) "prelude.sail:189.23-189.24")
  (pure i)

/-- Type quantifiers: x : Int, n : Nat, n ≥ 0 -/
def bits_of_int (x : Int) (n : Nat) : (BitVec n) :=
  (get_slice_int n x 0)

/-- Type quantifiers: x : Int, n : Int -/
def fits_in_bitvector (n : Int) (x : Int) : Bool :=
  ((0 ≤b x) && (x <b (2 ^i n)))

/-- Type quantifiers: x : Int, n : Int -/
def fits_in_signed_bitvector (n : Int) (x : Int) : Bool :=
  (((Neg.neg (2 ^i (n -i 1))) ≤b x) && (x <b (2 ^i (n -i 1))))

/-- Type quantifiers: x : Int -/
def isEven (x : Int) : Bool :=
  if (((get_slice_int 1 x 0) == 0#1) : Bool)
  then true
  else false

/-- Type quantifiers: j : Int, i : Int -/
def b_xor (i : Int) (j : Int) : SailM Int := do
  (assert ((0 ≤b i) && ((i ≤b 1) && ((0 ≤b j) && (j ≤b 1)))) "prelude.sail:209.41-209.42")
  if ((i == 0) : Bool)
  then
    (if ((j == 0) : Bool)
    then (pure 0)
    else (pure 1))
  else
    (if ((j == 0) : Bool)
    then (pure 1)
    else (pure 0))

/-- Type quantifiers: i : Int -/
def b_not (i : Int) : Int :=
  if ((i == 1) : Bool)
  then 0
  else 1

/-- Type quantifiers: x : Int -/
def pos_fix (x : Int) : Int :=
  if ((x >b 0) : Bool)
  then x
  else 1

def in_list (x : String) (xs : (List String)) : Bool :=
  match xs with
  | (y :: ys) =>
    (if ((x == y) : Bool)
    then true
    else (in_list x ys))
  | [] => false

/-- Type quantifiers: x : Int, bits : Int -/
def unsigned_byte_p_int (bits : Int) (x : Int) : SailM Bool := do
  (assert (bits ≥b 0) "prelude.sail:238.17-238.18")
  (pure ((0 ≤b x) && (x <b (2 ^i bits))))

/-- Type quantifiers: bits : Int, k_n : Nat, k_n ≥ 0 -/
def unsigned_byte_p_bits (bits : Int) (x : (BitVec k_n)) : SailM Bool := do
  (unsigned_byte_p_int bits (BitVec.toNatInt x))

/-- Type quantifiers: x : Int, bits : Int -/
def signed_byte_p_int (bits : Int) (x : Int) : SailM Bool := do
  (assert (bits ≥b 0) "prelude.sail:252.17-252.18")
  (pure (((Neg.neg (2 ^i (bits -i 1))) ≤b x) && (x <b (2 ^i (bits -i 1)))))

/-- Type quantifiers: bits : Int, k_n : Nat, k_n > 0 -/
def signed_byte_p_bits (bits : Int) (x : (BitVec k_n)) : SailM Bool := do
  (signed_byte_p_int bits (BitVec.toInt x))

/-- Type quantifiers: i : Int, size : Int -/
def loghead_int (size : Int) (i : Int) : Int :=
  if ((size == 0) : Bool)
  then 0
  else (BitVec.toNatInt (get_slice_int size i 0))

/-- Type quantifiers: size : Nat, k_m : Nat, size ≥ 0 ∧ k_m ≥ 0 -/
def loghead_bits (size : Nat) (x : (BitVec k_m)) : (BitVec size) :=
  (sail_mask size x)

/-- Type quantifiers: x : Int, pos : Int -/
def logtail_int (pos : Int) (x : Int) : Int :=
  (_shr_int_general x pos)

/-- Type quantifiers: pos : Nat, k_n : Nat, pos ≥ 0 ∧ pos < k_n -/
def logtail_bits (pos : Nat) (x : (BitVec k_n)) : (BitVec (k_n - pos)) :=
  (Sail.BitVec.extractLsb x ((Sail.BitVec.length x) -i 1) pos)

/-- Type quantifiers: j : Int, i : Int, size : Nat, size ≥ 0 -/
def logapp (size : Nat) (i : Int) (j : Int) : Int :=
  ((loghead_int size i) +i (j *i (2 ^i size)))

/-- Type quantifiers: i : Int, b : Int -/
def logcons_int (b : Int) (i : Int) : Int :=
  ((if ((b == 1) : Bool)
    then 1
    else 0) +i (2 *i i))

/-- Type quantifiers: i : Int -/
def logcons_bits (b : (BitVec 1)) (i : Int) : Int :=
  ((BitVec.toNatInt b) +i (2 *i i))

/-- Type quantifiers: j : Int, i : Int -/
def logbitp_int (i : Int) (j : Int) : SailM Bool := do
  (assert (i ≥b 0) "prelude.sail:331.14-331.15")
  (pure (bits_to_bool (get_slice_int 1 j i)))

/-- Type quantifiers: k_n : Nat, pos : Int, k_n ≥ 0 -/
def logbitp_bits (pos : Int) (x : (BitVec k_n)) : Bool :=
  if (((0 ≤b pos) && (pos <b (Sail.BitVec.length x))) : Bool)
  then ((BitVec.access x pos) == 1#1)
  else false

/-- Type quantifiers: j : Int, pos : Int -/
def logbit_int (pos : Int) (j : Int) : SailM (BitVec 1) := do
  (assert (pos ≥b 0) "prelude.sail:351.16-351.17")
  (pure (get_slice_int 1 j pos))

/-- Type quantifiers: k_n : Nat, pos : Int, k_n ≥ 0 -/
def logbit_bits (pos : Int) (x : (BitVec k_n)) : (BitVec 1) :=
  if (((0 ≤b pos) && (pos <b (Sail.BitVec.length x))) : Bool)
  then (BitVec.join1 [(BitVec.access x pos)])
  else (0#1 : (BitVec 1))

/-- Type quantifiers: x : Int -/
def lognot_int (x : Int) : Int :=
  ((Neg.neg x) -i 1)

/-- Type quantifiers: j : Int, i : Int -/
def floor2 (i : Int) (j : Int) : Int :=
  let tdiv := (Int.tdiv i j)
  let tmod := (Int.tmod i j)
  if ((((j >b 0) && (tmod ≥b 0)) || ((j <b 0) && (tmod ≤b 0))) : Bool)
  then tdiv
  else (tdiv -i 1)

/-- Type quantifiers: x : Int -/
def logcount_int (x : Int) : Int := Id.run do
  let y : Int :=
    if ((x <b 0) : Bool)
    then (lognot_int x)
    else x
  let c : Int := 0
  let (c, y) ← (( do
    let mut loop_vars := (c, y)
    while (λ (c, y) => (y >b 0)) loop_vars do
      let (c, y) := loop_vars
      loop_vars :=
        (let c : Int :=
          if ((! (isEven y)) : Bool)
          then (c +i 1)
          else c
        let y : Int := (floor2 y 2)
        (c, y) : (Int × Int))
    (pure loop_vars) ) : Id (Int × Int) )
  (pure c)

/-- Type quantifiers: k_n : Nat, k_n ≥ 0 -/
def logcount_bits (x : (BitVec k_n)) : Int := Id.run do
  let c : Int := 0
  let loop_i_lower := 0
  let loop_i_upper := ((Sail.BitVec.length x) -i 1)
  let mut loop_vars := c
  for i in [loop_i_lower:loop_i_upper:1]i do
    let c := loop_vars
    loop_vars :=
      if (((BitVec.access x i) == 1#1) : Bool)
      then (c +i 1)
      else c
  (pure loop_vars)

/-- Type quantifiers: j : Int, i : Int -/
def logand_int (i : Int) (j : Int) : Int := Id.run do
  let a : Int := i
  let b : Int := j
  let r : Int := 0
  let p : Int := 1
  let (a, b, p, r) ← (( do
    let mut loop_vars := (a, b, p, r)
    while (λ (a, b, p, r) =>
      (! (((a == 0) || (a == (Neg.neg 1))) && ((b == 0) || (b == (Neg.neg 1))))))
      loop_vars
      do
      let (a, b, p, r) := loop_vars
      loop_vars :=
        (let r : Int :=
          if (((! (isEven a)) && (! (isEven b))) : Bool)
          then (r +i p)
          else r
        let a : Int := (floor2 a 2)
        let b : Int := (floor2 b 2)
        let p : Int := (2 *i p)
        (a, b, p, r) : (Int × Int × Int × Int))
    (pure loop_vars) ) : Id (Int × Int × Int × Int) )
  if (((a == (Neg.neg 1)) && (b == (Neg.neg 1))) : Bool)
  then (pure (r -i p))
  else (pure r)

/-- Type quantifiers: j : Int, i : Int -/
def logior_int (i : Int) (j : Int) : Int :=
  (lognot_int (logand_int (lognot_int i) (lognot_int j)))

/-- Type quantifiers: k_n : Nat, k_n ≥ 0 -/
def logxor (x : (BitVec k_n)) (y : (BitVec k_n)) : (BitVec k_n) :=
  (x ^^^ y)

/-- Type quantifiers: j : Int, i : Int, size : Int -/
def binary_logapp (size : Int) (i : Int) (j : Int) : Int :=
  ((loghead_int size i) +i (j *i (2 ^i size)))

/-- Type quantifiers: i : Int, size : Int -/
def binary_logext (size : Int) (i : Int) : SailM Int := do
  (assert (0 <b size) "prelude.sail:500.16-500.17")
  (pure (binary_logapp (size -i 1) i
      (← do
        if ((← (logbitp_int (size -i 1) i)) : Bool)
        then (pure (Neg.neg 1))
        else (pure 0))))

/-- Type quantifiers: x : Int, n : Nat, n ≥ 0 -/
def ash_left_int (x : Int) (n : Nat) : Int :=
  (x *i (2 ^i n))

/-- Type quantifiers: c : Int, i : Int -/
def ash_int (i : Int) (c : Int) : Int :=
  if ((c == 0) : Bool)
  then i
  else
    (if ((c >b 0) : Bool)
    then (Int.shiftl i c)
    else (Int.shiftr i (Neg.neg c)))

/-- Type quantifiers: x : Int -/
def abs (x : Int) : Int :=
  if ((x <b 0) : Bool)
  then (Neg.neg x)
  else x

/-- Type quantifiers: y : Int, x : Int -/
def mod (x : Int) (y : Int) : Int :=
  (x -i ((floor2 x y) *i y))

/-- Type quantifiers: places : Int, width : Int, k_n : Int -/
def rotate_left_bits (x : (BitVec k_n)) (width : Int) (places : Int) : (BitVec k_n) :=
  let placesMod := (mod places width)
  let high := (x <<< placesMod)
  let low := (x >>> (width -i placesMod))
  (high ||| low)

/-- Type quantifiers: places : Int, width : Int, x : Int -/
def rotate_left_int (x : Int) (width : Int) (places : Int) : SailM Int := do
  (assert (0 ≤b places) "prelude.sail:576.19-576.20")
  let placesMod := (mod places width)
  let low_num := (width -i placesMod)
  let xl := (get_slice_int low_num x 0)
  let xh := (get_slice_int placesMod x low_num)
  (pure (BitVec.toNatInt (xl +++ xh)))

/-- Type quantifiers: places : Int, width : Int, k_n : Int -/
def rotate_right_bits (x : (BitVec k_n)) (width : Int) (places : Int) : (BitVec k_n) :=
  let placesMod := (mod places width)
  let low := (x >>> placesMod)
  let high := (x <<< (width -i placesMod))
  (high ||| low)

/-- Type quantifiers: places : Int, width : Int, x : Int -/
def rotate_right_int (x : Int) (width : Int) (places : Int) : SailM Int := do
  (assert (0 ≤b places) "prelude.sail:595.19-595.20")
  let placesMod := (mod places width)
  let xl := (get_slice_int placesMod x 0)
  let xh := (get_slice_int (width -i placesMod) x placesMod)
  (pure (BitVec.toNatInt (xl +++ xh)))

def merge_2_u64s (a1 : (BitVec 64)) (a0 : (BitVec 64)) : (BitVec 128) :=
  (a1 +++ a0)

def merge_2_u32s (a1 : (BitVec 32)) (a0 : (BitVec 32)) : (BitVec 64) :=
  (a1 +++ a0)

def merge_4_u32s (a3 : (BitVec 32)) (a2 : (BitVec 32)) (a1 : (BitVec 32)) (a0 : (BitVec 32)) : (BitVec 128) :=
  (a3 +++ (a2 +++ (a1 +++ a0)))

/-- Type quantifiers: v : Int, width : Int, low : Int, x : Int -/
def changeSlice_int (x : Int) (low : Int) (width : Int) (v : Int) : Int :=
  (set_slice_int width x low (get_slice_int width v 0))

/-- Type quantifiers: k_n : Nat, low : Nat, width : Nat, low ≥ 0 ∧
  width > 0 ∧ (low + width) ≤ k_n -/
def changeSlice_bits (x : (BitVec k_n)) (low : Nat) (width : Nat) (v : (BitVec width)) : (BitVec k_n) :=
  (Sail.BitVec.updateSubrange x ((low +i width) -i 1) low v)

/-- Type quantifiers: width : Nat, k_n : Nat, low : Nat, width > 0 ∧
  low ≥ 0 ∧ (low + width) ≤ k_n -/
def genericBitstructAccessor (width : Nat) (inputBits : (BitVec k_n)) (low : Nat) : (BitVec width) :=
  (Sail.BitVec.extractLsb inputBits ((low +i width) -i 1) low)

/-- Type quantifiers: width : Nat, k_n : Nat, low : Nat, width > 0 ∧
  low ≥ 0 ∧ (low + width) ≤ k_n -/
def genericBitstructUpdater (width : Nat) (spliceBits : (BitVec width)) (low : Nat) (inputBits : (BitVec k_n)) : (BitVec k_n) :=
  (Sail.BitVec.updateSubrange inputBits ((low +i width) -i 1) low spliceBits)

def regval_from_reg (r : (BitVec 64)) : (BitVec 64) :=
  r

def read_rip (_ : Unit) : SailM (BitVec 48) := do
  (pure (Sail.BitVec.truncate (regval_from_reg (← readReg rip)) 48))

/-- Type quantifiers: k_addr_width : Nat, len : Nat, k_addr_width > 0 ∧ len > 0 -/
def log_memory_read (addr : (BitVec k_addr_width)) (len : Nat) (value : (BitVec (8 * len))) : SailM Unit := do
  (pure (print_endline
      (HAppend.hAppend
        (HAppend.hAppend
          (HAppend.hAppend
            (HAppend.hAppend
              (HAppend.hAppend (HAppend.hAppend (BitVec.toFormatted (← (read_rip ()))) ": R ")
                (BitVec.toFormatted addr)) " ") (Int.repr len)) " ") (BitVec.toFormatted value))))

/-- Type quantifiers: k_addr_width : Nat, k_addr_width > 0 -/
def memi (addr : (BitVec k_addr_width)) : SailM (BitVec 8) := do
  let result ← (( do (read_ram 64 1 (BitVec.zero 64) (sail_mask 64 addr)) ) : SailM (BitVec 8) )
  (log_memory_read addr 1 result)
  (pure result)

/-- Type quantifiers: k_addr_width : Nat, len : Nat, k_addr_width > 0 ∧ len > 0 -/
def log_memory_write (addr : (BitVec k_addr_width)) (len : Nat) (value : (BitVec (8 * len))) : SailM Unit := do
  (pure (print_endline
      (HAppend.hAppend
        (HAppend.hAppend
          (HAppend.hAppend
            (HAppend.hAppend
              (HAppend.hAppend (HAppend.hAppend (BitVec.toFormatted (← (read_rip ()))) ": W ")
                (BitVec.toFormatted addr)) " ") (Int.repr len)) " ") (BitVec.toFormatted value))))

/-- Type quantifiers: k_addr_width : Nat, k_addr_width > 0 -/
def bang_memi (addr : (BitVec k_addr_width)) (valToWrite : (BitVec 8)) : SailM Unit := do
  (write_ram 64 1 (BitVec.zero 64) (sail_mask 64 addr) valToWrite)
  (log_memory_write addr 1 valToWrite)

def ms (_ : Unit) : SailM Bool := do
  readReg ms_reg

def fault (_ : Unit) : SailM Bool := do
  readReg fault_reg

/-- Type quantifiers: lin_addr : Int -/
def canonical_address_p (lin_addr : Int) : SailM Bool := do
  (signed_byte_p_int 48 lin_addr)

def Mk_cr0bits (v : (BitVec 32)) : (BitVec 32) :=
  v

def Mk_cr4bits (v : (BitVec 33)) : (BitVec 33) :=
  v

def Mk_ia32_eferbits (v : (BitVec 12)) : (BitVec 12) :=
  v

def Mk_segment_selectorbits (v : (BitVec 16)) : (BitVec 16) :=
  v

def _get_cr0bits_wp (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 16 16)

def _get_cr4bits_smap (v : (BitVec 33)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 21 21)

def _get_cr4bits_smep (v : (BitVec 33)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 20 20)

def _get_ia32_eferbits_nxe (v : (BitVec 12)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 11 11)

def _get_rflagsbits_ac (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 18 18)

def _get_segment_selectorbits_rpl (v : (BitVec 16)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 1 0)

def Mk_cr3bits (v : (BitVec 64)) : (BitVec 64) :=
  v

def _get_cr3bits_pdb (v : (BitVec 64)) : (BitVec 40) :=
  (Sail.BitVec.extractLsb v 51 12)

def Mk_ia32e_pml4ebits (v : (BitVec 64)) : (BitVec 64) :=
  v

def _get_ia32e_pml4ebits_pdpt (v : (BitVec 64)) : (BitVec 40) :=
  (Sail.BitVec.extractLsb v 51 12)

def Mk_ia32e_page_tablesbits (v : (BitVec 64)) : (BitVec 64) :=
  v

def _get_ia32e_page_tablesbits_a (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)

def accessed_bit (entry : (BitVec 64)) : (BitVec 1) :=
  (_get_ia32e_page_tablesbits_a (Mk_ia32e_page_tablesbits entry))

def Mk_ia32e_pdpte_1gb_pagebits (v : (BitVec 64)) : (BitVec 64) :=
  v

def Mk_ia32e_pdpte_pg_dirbits (v : (BitVec 64)) : (BitVec 64) :=
  v

def _get_ia32e_pdpte_1gb_pagebits_page (v : (BitVec 64)) : (BitVec 22) :=
  (Sail.BitVec.extractLsb v 51 30)

def _get_ia32e_pdpte_pg_dirbits_pd (v : (BitVec 64)) : (BitVec 40) :=
  (Sail.BitVec.extractLsb v 51 12)

def _get_ia32e_page_tablesbits_d (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)

def dirty_bit (entry : (BitVec 64)) : (BitVec 1) :=
  (_get_ia32e_page_tablesbits_d (Mk_ia32e_page_tablesbits entry))

def Mk_ia32e_pde_2mb_pagebits (v : (BitVec 64)) : (BitVec 64) :=
  v

def Mk_ia32e_pde_pg_tablebits (v : (BitVec 64)) : (BitVec 64) :=
  v

def _get_ia32e_pde_2mb_pagebits_page (v : (BitVec 64)) : (BitVec 31) :=
  (Sail.BitVec.extractLsb v 51 21)

def _get_ia32e_pde_pg_tablebits_pt (v : (BitVec 64)) : (BitVec 40) :=
  (Sail.BitVec.extractLsb v 51 12)

def Mk_ia32e_pte_4k_pagebits (v : (BitVec 64)) : (BitVec 64) :=
  v

def _get_ia32e_pte_4k_pagebits_page (v : (BitVec 64)) : (BitVec 40) :=
  (Sail.BitVec.extractLsb v 51 12)

def _get_ia32e_page_tablesbits_p (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def page_present (entry : (BitVec 64)) : (BitVec 1) :=
  (_get_ia32e_page_tablesbits_p (Mk_ia32e_page_tablesbits entry))

def page_table_entry_addr (lin_addr : (BitVec 48)) (base_addr : (BitVec 52)) : SailM (BitVec 52) := do
  (assert ((← (unsigned_byte_p_int 52 (BitVec.toNatInt base_addr))) && ((loghead_bits 12 base_addr) == 0x000#12)) "./paging.sail:70.91-70.92")
  (pure (changeSlice_bits base_addr 3 9 (Sail.BitVec.extractLsb lin_addr 20 12)))

def _get_ia32e_page_tablesbits_xd (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 63 63)

def page_execute_disable (entry : (BitVec 64)) : (BitVec 1) :=
  (_get_ia32e_page_tablesbits_xd (Mk_ia32e_page_tablesbits entry))

def page_fault_err_no (p_flag : (BitVec 1)) (r_w_x : String) (cpl : (BitVec 2)) (rsvd : (BitVec 1)) (smep : (BitVec 1)) (pae : (BitVec 1)) (nxe : (BitVec 1)) : Int :=
  (logior_int
    (if ((p_flag == 1#1) : Bool)
    then 1
    else 0)
    (if ((r_w_x == ":W") : Bool)
    then 2
    else 0))

/-- Type quantifiers: err_no : Int -/
def page_fault_exception (addr : (BitVec 48)) (err_no : Int) : SailM (Bool × Int) := do
  let old_faults ← (( do (fault ()) ) : SailM Bool )
  let new_faults : ((String × (Int × (sbits 48))) × Bool) :=
    ((":PAGE-FAULT", (err_no, addr)), old_faults)
  (x86_fault "(!fault new-faults x86)")
  (pure (true, 0))

def _get_ia32e_page_tablesbits_r_w (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def page_read_write (entry : (BitVec 64)) : (BitVec 1) :=
  (_get_ia32e_page_tablesbits_r_w (Mk_ia32e_page_tablesbits entry))

def _get_ia32e_page_tablesbits_ps (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)

def page_size (entry : (BitVec 64)) : (BitVec 1) :=
  (_get_ia32e_page_tablesbits_ps (Mk_ia32e_page_tablesbits entry))

def _get_ia32e_page_tablesbits_u_s (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)

def page_user_supervisor (entry : (BitVec 64)) : (BitVec 1) :=
  (_get_ia32e_page_tablesbits_u_s (Mk_ia32e_page_tablesbits entry))

def paging_entry_no_page_fault_p_did_fault? (u_s_all : (BitVec 1)) (r_w_all : (BitVec 1)) (x_d_all : (BitVec 1)) (wp : (BitVec 1)) (smep : (BitVec 1)) (smap : (BitVec 1)) (ac : (BitVec 1)) (nxe : (BitVec 1)) (implicit_supervisor_access_var : (BitVec 1)) (r_w_x : String) (cpl : (BitVec 2)) : Bool :=
  (((r_w_x == ":R") && (if (((BitVec.toNatInt cpl) <b 3) : Bool)
      then
        (if ((u_s_all == 0#1) : Bool)
        then false
        else
          (if ((smap == 0#1) : Bool)
          then false
          else ((implicit_supervisor_access_var == 1#1) || (ac == 0#1))))
      else (u_s_all == 0#1))) || (((r_w_x == ":W") && (if (((BitVec.toNatInt cpl) <b 3) : Bool)
        then
          (if ((u_s_all == 0#1) : Bool)
          then ((wp == 1#1) && (r_w_all == 0#1))
          else
            (if ((wp == 0#1) : Bool)
            then
              (if ((smap == 0#1) : Bool)
              then false
              else ((implicit_supervisor_access_var == 1#1) || (ac == 0#1)))
            else
              (if ((smap == 0#1) : Bool)
              then (r_w_all == 0#1)
              else
                (if (((implicit_supervisor_access_var == 0#1) && (ac == 1#1)) : Bool)
                then (r_w_all == 0#1)
                else true))))
        else ((u_s_all == 0#1) || (r_w_all == 0#1)))) || ((r_w_x == ":X") && (if (((BitVec.toNatInt
               cpl) <b 3) : Bool)
        then
          (if ((u_s_all == 0#1) : Bool)
          then
            (if ((nxe == 0#1) : Bool)
            then false
            else (x_d_all == 1#1))
          else
            (if ((smep == 0#1) : Bool)
            then
              (if ((nxe == 0#1) : Bool)
              then false
              else (x_d_all == 1#1))
            else true))
        else ((u_s_all == 0#1) || ((nxe == 1#1) && (x_d_all == 1#1)))))))

def paging_entry_no_page_fault_p (structure_type : (BitVec 2)) (lin_addr : (BitVec 48)) (entry : (BitVec 64)) (u_s_acc : (BitVec 1)) (r_w_acc : (BitVec 1)) (x_d_acc : (BitVec 1)) (wp : (BitVec 1)) (smep : (BitVec 1)) (smap : (BitVec 1)) (ac : (BitVec 1)) (nxe : (BitVec 1)) (implicit_supervisor_access_var : (BitVec 1)) (r_w_x : String) (cpl : (BitVec 2)) : SailM (Bool × Int) := do
  let entry : (BitVec 64) := (loghead_bits 64 entry)
  let page_present_var : (BitVec 1) := (page_present entry)
  if ((page_present_var == 0#1) : Bool)
  then
    (do
      let err_no : Int := (page_fault_err_no page_present_var r_w_x cpl 0#1 smep 1#1 nxe)
      (page_fault_exception lin_addr err_no))
  else
    (do
      let read_write : (BitVec 1) := (page_read_write entry)
      let r_w_all : (BitVec 1) := (read_write &&& r_w_acc)
      let user_supervisor : (BitVec 1) := (page_user_supervisor entry)
      let u_s_all : (BitVec 1) := (user_supervisor &&& u_s_acc)
      let execute_disable : (BitVec 1) := (page_execute_disable entry)
      let x_d_all : (BitVec 1) := (execute_disable &&& x_d_acc)
      let page_size_var : (BitVec 1) := (page_size entry)
      let rsvd : Int :=
        if ((((structure_type == 0b11#2) && (page_size_var == 1#1)) || (((! (structure_type == 0b00#2)) && ((! (structure_type == 0b11#2)) && ((page_size_var == 1#1) && (if ((structure_type == 0b01#2) : Bool)
                     then (! ((Sail.BitVec.extractLsb entry 20 13) == 0x00#8))
                     else (! ((Sail.BitVec.extractLsb entry 29 13) == 0b00000000000000000#17)))))) || ((nxe == 0#1) && (! (execute_disable == 0#1))))) : Bool)
        then 1
        else 0
      if ((rsvd == 1) : Bool)
      then
        (do
          let err_no : Int :=
            (page_fault_err_no page_present_var r_w_x cpl (bits_of_int rsvd 1) smep 1#1 nxe)
          (page_fault_exception lin_addr err_no))
      else
        (do
          if ((paging_entry_no_page_fault_p_did_fault? u_s_all r_w_all x_d_all wp smep smap ac nxe
               implicit_supervisor_access_var r_w_x cpl) : Bool)
          then
            (do
              let err_no : Int :=
                (page_fault_err_no page_present_var r_w_x cpl (bits_of_int rsvd 1) smep 1#1 nxe)
              (page_fault_exception lin_addr err_no))
          else (pure (false, 0))))

/-- Type quantifiers: addr : Int -/
def rm_low_32 (addr : Int) : SailM (BitVec 32) := do
  (assert (! (← readReg app_view)) "./physical_memory.sail:12.27-12.28")
  let byte0 ← (( do (pure (loghead_bits 8 (← (memi (bits_of_int addr 64))))) ) : SailM
    (BitVec 8) )
  let byte1 ← (( do (pure (loghead_bits 8 (← (memi (bits_of_int (1 +i addr) 64))))) ) : SailM
    (BitVec 8) )
  let word0 : (BitVec 16) :=
    ((bits_of_int (ash_left_int (BitVec.toNatInt byte1) 8) 16) ||| (Sail.BitVec.zeroExtend byte0 16))
  let byte2 ← (( do (pure (loghead_bits 8 (← (memi (bits_of_int (2 +i addr) 64))))) ) : SailM
    (BitVec 8) )
  let byte3 ← (( do (pure (loghead_bits 8 (← (memi (bits_of_int (3 +i addr) 64))))) ) : SailM
    (BitVec 8) )
  let word1 : (BitVec 16) :=
    ((bits_of_int (ash_left_int (BitVec.toNatInt byte3) 8) 16) ||| (Sail.BitVec.zeroExtend byte2 16))
  (pure ((bits_of_int (ash_left_int (BitVec.toNatInt word1) 16) 32) ||| (Sail.BitVec.zeroExtend
        word0 32)))

/-- Type quantifiers: addr : Int -/
def rm_low_64 (addr : Int) : SailM (BitVec 64) := do
  (assert (! (← readReg app_view)) "./physical_memory.sail:40.27-40.28")
  let dword0 ← (( do (rm_low_32 addr) ) : SailM (BitVec 32) )
  let dword1 ← (( do (rm_low_32 (4 +i addr)) ) : SailM (BitVec 32) )
  (pure ((bits_of_int (ash_left_int (BitVec.toNatInt dword1) 32) 64) ||| (Sail.BitVec.zeroExtend
        dword0 64)))

def _update_ia32e_page_tablesbits_a (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 5 5 x)

def set_accessed_bit (entry : (BitVec 64)) : (BitVec 64) :=
  (_update_ia32e_page_tablesbits_a (Mk_ia32e_page_tablesbits entry) 1#1)

def _update_ia32e_page_tablesbits_d (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 6 6 x)

def set_dirty_bit (entry : (BitVec 64)) : (BitVec 64) :=
  (_update_ia32e_page_tablesbits_d (Mk_ia32e_page_tablesbits entry) 1#1)

def wm_low_32 (addr : (BitVec 52)) (sailval : (BitVec 32)) : SailM Unit := do
  (assert (! (← readReg app_view)) "./physical_memory.sail:25.27-25.28")
  let addr : Int := (BitVec.toNatInt addr)
  let byte0 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 7 0)
  let byte1 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 15 8)
  let byte2 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 23 16)
  let byte3 : (BitVec 8) := (Sail.BitVec.extractLsb sailval 31 24)
  (bang_memi (bits_of_int addr 64) byte0)
  (bang_memi (bits_of_int (1 +i addr) 64) byte1)
  (bang_memi (bits_of_int (2 +i addr) 64) byte2)
  (bang_memi (bits_of_int (3 +i addr) 64) byte3)

def wm_low_64 (addr : (BitVec 52)) (sailval : (BitVec 64)) : SailM Unit := do
  (assert (! (← readReg app_view)) "./physical_memory.sail:49.27-49.28")
  let addr : Int := (BitVec.toNatInt addr)
  let dword0 : (BitVec 32) := (Sail.BitVec.extractLsb sailval 31 0)
  let dword1 : (BitVec 32) := (Sail.BitVec.extractLsb sailval 63 32)
  (wm_low_32 (bits_of_int addr 52) dword0)
  (wm_low_32 (bits_of_int (4 +i addr) 52) dword1)

def ia32e_la_to_pa_page_table (lin_addr : (BitVec 48)) (base_addr : (BitVec 52)) (u_s_acc : (BitVec 1)) (r_w_acc : (BitVec 1)) (x_d_acc : (BitVec 1)) (wp : (BitVec 1)) (smep : (BitVec 1)) (smap : (BitVec 1)) (ac : (BitVec 1)) (nxe : (BitVec 1)) (implicit_supervisor_access_var : (BitVec 1)) (r_w_x : String) (cpl : (BitVec 2)) : SailM Int := do
  (assert (! (← readReg app_view)) "./paging.sail:197.27-197.28")
  let lin_addr ← (( do (binary_logext 48 (BitVec.toNatInt (loghead_bits 48 lin_addr))) ) : SailM
    Int )
  let base_addr : (BitVec 52) := (changeSlice_bits (loghead_bits 52 base_addr) 0 12 0x000#12)
  let p_entry_addr ← (( do (page_table_entry_addr (bits_of_int lin_addr 48) base_addr) ) : SailM
    (BitVec 52) )
  let entry ← (( do (rm_low_64 (BitVec.toNatInt p_entry_addr)) ) : SailM (BitVec 64) )
  let (fault_flg, sailval) ← (( do
    (paging_entry_no_page_fault_p 0b00#2 (bits_of_int lin_addr 48) entry u_s_acc r_w_acc x_d_acc wp
      smep smap ac nxe implicit_supervisor_access_var r_w_x cpl) ) : SailM (Bool × Int) )
  let marking_view? ← (( do readReg marking_view ) : SailM Bool )
  let (updated?, updated_entry) : (Bool × ia32e_page_tablesbits) :=
    if ((marking_view? && ((page_present entry) == 1#1)) : Bool)
    then
      (let accessed : (BitVec 1) := (accessed_bit entry)
      if ((accessed == 0#1) : Bool)
      then (true, (set_accessed_bit entry))
      else (false, (Mk_ia32e_page_tablesbits entry)))
    else (false, (Mk_ia32e_page_tablesbits entry))
  if (fault_flg : Bool)
  then
    (do
      if (updated? : Bool)
      then (wm_low_64 p_entry_addr updated_entry)
      else (pure ())
      (x86_model_error "Page-Fault"))
  else
    (do
      let (updated?, updated_entry) : (Bool × ia32e_page_tablesbits) :=
        if (marking_view? : Bool)
        then
          (let dirty : (BitVec 1) := (dirty_bit entry)
          if (((dirty == 0#1) && (r_w_x == ":W")) : Bool)
          then (true, (set_dirty_bit updated_entry))
          else (updated?, updated_entry))
        else (false, updated_entry)
      if (updated? : Bool)
      then (wm_low_64 p_entry_addr updated_entry)
      else (pure ())
      (pure (changeSlice_int
          (ash_left_int
            (BitVec.toNatInt (_get_ia32e_pte_4k_pagebits_page (Mk_ia32e_pte_4k_pagebits entry))) 12)
          0 12 (BitVec.toNatInt (get_slice_int 12 lin_addr 0)))))

def page_directory_entry_addr (lin_addr : (BitVec 48)) (base_addr : (BitVec 52)) : SailM (BitVec 52) := do
  (assert ((← (unsigned_byte_p_int 52 (BitVec.toNatInt base_addr))) && ((loghead_bits 12 base_addr) == 0x000#12)) "./paging.sail:76.91-76.92")
  (pure (changeSlice_bits base_addr 3 9 (Sail.BitVec.extractLsb lin_addr 29 21)))

def ia32e_la_to_pa_page_directory (lin_addr : (BitVec 48)) (base_addr : (BitVec 52)) (u_s_acc : (BitVec 1)) (r_w_acc : (BitVec 1)) (x_d_acc : (BitVec 1)) (wp : (BitVec 1)) (smep : (BitVec 1)) (smap : (BitVec 1)) (ac : (BitVec 1)) (nxe : (BitVec 1)) (implicit_supervisor_access_var : (BitVec 1)) (r_w_x : String) (cpl : (BitVec 2)) : SailM Int := do
  (assert (! (← readReg app_view)) "./paging.sail:233.27-233.28")
  let lin_addr ← (( do (binary_logext 48 (BitVec.toNatInt (loghead_bits 48 lin_addr))) ) : SailM
    Int )
  let base_addr : (BitVec 52) := (changeSlice_bits (loghead_bits 52 base_addr) 0 12 0x000#12)
  let p_entry_addr ← (( do (page_directory_entry_addr (bits_of_int lin_addr 48) base_addr) ) :
    SailM (BitVec 52) )
  let entry ← (( do (rm_low_64 (BitVec.toNatInt p_entry_addr)) ) : SailM (BitVec 64) )
  let u_s_all : (BitVec 1) := (u_s_acc &&& (page_user_supervisor entry))
  let r_w_all : (BitVec 1) := (r_w_acc &&& (page_read_write entry))
  let x_d_all : (BitVec 1) := (x_d_acc &&& (page_execute_disable entry))
  let (fault_flg, sailval) ← (( do
    (paging_entry_no_page_fault_p 0b01#2 (bits_of_int lin_addr 48) entry u_s_all r_w_all x_d_all wp
      smep smap ac nxe implicit_supervisor_access_var r_w_x cpl) ) : SailM (Bool × Int) )
  let marking_view? ← (( do readReg marking_view ) : SailM Bool )
  let (updated?, updated_entry) : (Bool × ia32e_page_tablesbits) :=
    if ((marking_view? && ((page_present entry) == 1#1)) : Bool)
    then
      (let accessed : (BitVec 1) := (accessed_bit entry)
      if ((accessed == 0#1) : Bool)
      then (true, (set_accessed_bit entry))
      else (false, (Mk_ia32e_page_tablesbits entry)))
    else (false, (Mk_ia32e_page_tablesbits entry))
  if (fault_flg : Bool)
  then
    (do
      if (updated? : Bool)
      then (wm_low_64 p_entry_addr updated_entry)
      else (pure ())
      (x86_model_error "Page-Fault"))
  else
    (do
      if (((page_size entry) == 1#1) : Bool)
      then
        (do
          let (updated?, updated_entry) : (Bool × ia32e_page_tablesbits) :=
            if (marking_view? : Bool)
            then
              (let dirty : (BitVec 1) := (dirty_bit entry)
              if (((dirty == 0#1) && (r_w_x == ":W")) : Bool)
              then (true, (set_dirty_bit updated_entry))
              else (updated?, updated_entry))
            else (false, (Mk_ia32e_page_tablesbits entry))
          if (updated? : Bool)
          then (wm_low_64 p_entry_addr updated_entry)
          else (pure ())
          (pure (changeSlice_int
              (ash_left_int
                (BitVec.toNatInt
                  (_get_ia32e_pde_2mb_pagebits_page (Mk_ia32e_pde_2mb_pagebits entry))) 21) 0 21
              (BitVec.toNatInt (get_slice_int 21 lin_addr 0)))))
      else
        (do
          let page_table_base_addr : Int :=
            (ash_left_int
              (BitVec.toNatInt (_get_ia32e_pde_pg_tablebits_pt (Mk_ia32e_pde_pg_tablebits entry)))
              12)
          let p_addr ← (( do
            (pure (bits_of_int
                (← (ia32e_la_to_pa_page_table (bits_of_int lin_addr 48)
                    (bits_of_int page_table_base_addr 52) u_s_all r_w_all x_d_all wp smep smap ac
                    nxe implicit_supervisor_access_var r_w_x cpl)) 52)) ) : SailM (BitVec 52) )
          let entry ← (( do (rm_low_64 (BitVec.toNatInt p_entry_addr)) ) : SailM (BitVec 64) )
          if (marking_view? : Bool)
          then
            (do
              let accessed : (BitVec 1) := (accessed_bit entry)
              if ((! (accessed == 0#1)) : Bool)
              then (pure ())
              else (wm_low_64 p_entry_addr (set_accessed_bit entry)))
          else (pure ())
          (pure (BitVec.toNatInt p_addr))))

def page_dir_ptr_table_entry_addr (lin_addr : (BitVec 48)) (base_addr : (BitVec 52)) : SailM (BitVec 52) := do
  (assert ((← (unsigned_byte_p_int 52 (BitVec.toNatInt base_addr))) && ((loghead_bits 12 base_addr) == 0x000#12)) "./paging.sail:82.91-82.92")
  (pure (changeSlice_bits base_addr 3 9 (Sail.BitVec.extractLsb lin_addr 38 30)))

def ia32e_la_to_pa_page_dir_ptr_table (lin_addr : (BitVec 48)) (base_addr : (BitVec 52)) (u_s_acc : (BitVec 1)) (r_w_acc : (BitVec 1)) (x_d_acc : (BitVec 1)) (wp : (BitVec 1)) (smep : (BitVec 1)) (smap : (BitVec 1)) (ac : (BitVec 1)) (nxe : (BitVec 1)) (implicit_supervisor_access_var : (BitVec 1)) (r_w_x : String) (cpl : (BitVec 2)) : SailM Int := do
  (assert (! (← readReg app_view)) "./paging.sail:285.27-285.28")
  let lin_addr ← (( do (binary_logext 48 (BitVec.toNatInt (loghead_bits 48 lin_addr))) ) : SailM
    Int )
  let base_addr : (BitVec 52) := (changeSlice_bits (loghead_bits 52 base_addr) 0 12 0x000#12)
  let p_entry_addr ← (( do (page_dir_ptr_table_entry_addr (bits_of_int lin_addr 48) base_addr) ) :
    SailM (BitVec 52) )
  let entry ← (( do (rm_low_64 (BitVec.toNatInt p_entry_addr)) ) : SailM (BitVec 64) )
  let u_s_all : (BitVec 1) := (u_s_acc &&& (page_user_supervisor entry))
  let r_w_all : (BitVec 1) := (r_w_acc &&& (page_read_write entry))
  let x_d_all : (BitVec 1) := (x_d_acc &&& (page_execute_disable entry))
  let (fault_flg, sailval) ← (( do
    (paging_entry_no_page_fault_p 0b10#2 (bits_of_int lin_addr 48) entry u_s_all r_w_all x_d_all wp
      smep smap ac nxe implicit_supervisor_access_var r_w_x cpl) ) : SailM (Bool × Int) )
  let marking_view? ← (( do readReg marking_view ) : SailM Bool )
  let (updated?, updated_entry) : (Bool × ia32e_page_tablesbits) :=
    if ((marking_view? && ((page_present entry) == 1#1)) : Bool)
    then
      (let accessed : (BitVec 1) := (accessed_bit entry)
      if ((accessed == 0#1) : Bool)
      then (true, (set_accessed_bit entry))
      else (false, (Mk_ia32e_page_tablesbits entry)))
    else (false, (Mk_ia32e_page_tablesbits entry))
  if (fault_flg : Bool)
  then
    (do
      if (updated? : Bool)
      then (wm_low_64 p_entry_addr updated_entry)
      else (pure ())
      (x86_model_error "Page-Fault"))
  else
    (do
      if (((page_size entry) == 1#1) : Bool)
      then
        (do
          let (updated?, updated_entry) : (Bool × ia32e_page_tablesbits) :=
            if (marking_view? : Bool)
            then
              (let dirty : (BitVec 1) := (dirty_bit entry)
              if (((dirty == 0#1) && (r_w_x == ":W")) : Bool)
              then (true, (set_dirty_bit updated_entry))
              else (updated?, updated_entry))
            else (false, (Mk_ia32e_page_tablesbits entry))
          if (updated? : Bool)
          then (wm_low_64 p_entry_addr updated_entry)
          else (pure ())
          (pure (changeSlice_int
              (ash_left_int
                (BitVec.toNatInt
                  (_get_ia32e_pdpte_1gb_pagebits_page (Mk_ia32e_pdpte_1gb_pagebits entry))) 30) 0 30
              (BitVec.toNatInt (get_slice_int 30 lin_addr 0)))))
      else
        (do
          let page_directory_base_addr : Int :=
            (ash_left_int
              (BitVec.toNatInt (_get_ia32e_pdpte_pg_dirbits_pd (Mk_ia32e_pdpte_pg_dirbits entry)))
              12)
          let p_addr ← (( do
            (pure (bits_of_int
                (← (ia32e_la_to_pa_page_directory (bits_of_int lin_addr 48)
                    (bits_of_int page_directory_base_addr 52) u_s_all r_w_all x_d_all wp smep smap
                    ac nxe implicit_supervisor_access_var r_w_x cpl)) 52)) ) : SailM (BitVec 52) )
          let entry ← (( do (rm_low_64 (BitVec.toNatInt p_entry_addr)) ) : SailM (BitVec 64) )
          if (marking_view? : Bool)
          then
            (do
              let accessed : (BitVec 1) := (accessed_bit entry)
              if ((! (accessed == 0#1)) : Bool)
              then (pure ())
              else (wm_low_64 p_entry_addr (set_accessed_bit entry)))
          else (pure ())
          (pure (BitVec.toNatInt p_addr))))

def pml4_table_entry_addr (lin_addr : (BitVec 48)) (base_addr : (BitVec 52)) : SailM (BitVec 52) := do
  (assert ((← (unsigned_byte_p_int 52 (BitVec.toNatInt base_addr))) && ((loghead_bits 12 base_addr) == 0x000#12)) "./paging.sail:88.91-88.92")
  (pure (changeSlice_bits base_addr 3 9 (Sail.BitVec.extractLsb lin_addr 47 39)))

def ia32e_la_to_pa_pml4_table (lin_addr : (BitVec 48)) (base_addr : (BitVec 52)) (wp : (BitVec 1)) (smep : (BitVec 1)) (smap : (BitVec 1)) (ac : (BitVec 1)) (nxe : (BitVec 1)) (implicit_supervisor_access_var : (BitVec 1)) (r_w_x : String) (cpl : (BitVec 2)) : SailM (BitVec 52) := do
  (assert (! (← readReg app_view)) "./paging.sail:337.27-337.28")
  let lin_addr ← (( do (binary_logext 48 (BitVec.toNatInt (loghead_bits 48 lin_addr))) ) : SailM
    Int )
  let base_addr : (BitVec 52) := (changeSlice_bits (loghead_bits 52 base_addr) 0 12 0x000#12)
  let p_entry_addr ← (( do (pml4_table_entry_addr (bits_of_int lin_addr 48) base_addr) ) : SailM
    (BitVec 52) )
  let entry ← (( do (rm_low_64 (BitVec.toNatInt p_entry_addr)) ) : SailM (BitVec 64) )
  let u_s_all : (BitVec 1) := (page_user_supervisor entry)
  let r_w_all : (BitVec 1) := (page_read_write entry)
  let x_d_all : (BitVec 1) := (page_execute_disable entry)
  let marking_view? ← (( do readReg marking_view ) : SailM Bool )
  let (fault_flg, sailval) ← (( do
    (paging_entry_no_page_fault_p 0b11#2 (bits_of_int lin_addr 48) entry u_s_all r_w_all x_d_all wp
      smep smap ac nxe implicit_supervisor_access_var r_w_x cpl) ) : SailM (Bool × Int) )
  if (fault_flg : Bool)
  then
    (do
      if ((marking_view? && ((page_present entry) == 1#1)) : Bool)
      then
        (do
          let accessed : (BitVec 1) := (accessed_bit entry)
          if ((! (accessed == 0#1)) : Bool)
          then (pure ())
          else (wm_low_64 p_entry_addr (set_accessed_bit entry)))
      else (pure ())
      (x86_model_error "Page-Fault"))
  else
    (do
      let page_dir_ptr_table_base_addr : Int :=
        (ash_left_int (BitVec.toNatInt (_get_ia32e_pml4ebits_pdpt (Mk_ia32e_pml4ebits entry))) 12)
      let p_addr ← (( do
        (pure (bits_of_int
            (← (ia32e_la_to_pa_page_dir_ptr_table (bits_of_int lin_addr 48)
                (bits_of_int page_dir_ptr_table_base_addr 52) u_s_all r_w_all x_d_all wp smep smap
                ac nxe implicit_supervisor_access_var r_w_x cpl)) 52)) ) : SailM (BitVec 52) )
      let entry ← (( do (rm_low_64 (BitVec.toNatInt p_entry_addr)) ) : SailM (BitVec 64) )
      if (marking_view? : Bool)
      then
        (do
          let accessed : (BitVec 1) := (accessed_bit entry)
          if ((! (accessed == 0#1)) : Bool)
          then (pure ())
          else (wm_low_64 p_entry_addr (set_accessed_bit entry)))
      else (pure ())
      (pure p_addr))

def ia32e_la_to_pa_without_tlb_internal (lin_addr : (BitVec 48)) (wp : (BitVec 1)) (smep : (BitVec 1)) (smap : (BitVec 1)) (ac : (BitVec 1)) (nxe : (BitVec 1)) (implicit_supervisor_access_var : (BitVec 1)) (r_w_x : String) (cpl : (BitVec 2)) : SailM (BitVec 52) := do
  (assert (! (← readReg app_view)) "./paging.sail:373.27-373.28")
  let lin_addr ← (( do (binary_logext 48 (BitVec.toNatInt (loghead_bits 48 lin_addr))) ) : SailM
    Int )
  let r_w_x : String :=
    if ((in_list r_w_x [":R", ":W", ":X"]) : Bool)
    then r_w_x
    else ":R"
  let cr3 ← (( do (pure (GetElem?.getElem! (← readReg ctrs) 3)) ) : SailM (BitVec 64) )
  let pml4_table_base_addr : Int :=
    (ash_left_int (BitVec.toNatInt (_get_cr3bits_pdb (Mk_cr3bits cr3))) 12)
  (ia32e_la_to_pa_pml4_table (bits_of_int lin_addr 48) (bits_of_int pml4_table_base_addr 52) wp smep
    smap ac nxe implicit_supervisor_access_var r_w_x cpl)

/-- Type quantifiers: idx : Nat, 0 ≤ idx ∧ idx ≤ 6 -/
def read_msr (idx : Nat) : SailM (BitVec 64) := do
  (pure (GetElem?.getElem! (← readReg msrs) idx))

def ia32e_la_to_pa_without_tlb (lin_addr : (BitVec 48)) (r_w_x : String) : SailM (BitVec 52) := do
  (assert (! (← readReg app_view)) "./paging.sail:386.27-386.28")
  let lin_addr ← (( do (binary_logext 48 (BitVec.toNatInt (loghead_bits 48 lin_addr))) ) : SailM
    Int )
  let r_w_x : String :=
    if ((in_list r_w_x [":R", ":W", ":X"]) : Bool)
    then r_w_x
    else ":R"
  let implicit_supervisor_access_var ← (( do readReg implicit_supervisor_access ) : SailM Bool )
  let cr0 ← (( do (pure (Sail.BitVec.truncate (GetElem?.getElem! (← readReg ctrs) 0) 32)) ) :
    SailM (BitVec 32) )
  let cr4 ← (( do (pure (Sail.BitVec.truncate (GetElem?.getElem! (← readReg ctrs) 4) 22)) ) :
    SailM (BitVec 22) )
  let cpl ← (( do
    if (implicit_supervisor_access_var : Bool)
    then (pure 0b00#2)
    else
      (pure (_get_segment_selectorbits_rpl
          (Mk_segment_selectorbits (GetElem?.getElem! (← readReg seg_visibles) 1)))) ) : SailM
    (BitVec 2) )
  let implicit_supervisor_access_var : (BitVec 1) :=
    if (implicit_supervisor_access_var : Bool)
    then 1#1
    else 0#1
  let ia32_efer ← (( do (pure (Sail.BitVec.truncate (← (read_msr 0)) 12)) ) : SailM (BitVec 12)
    )
  let wp : (BitVec 1) := (_get_cr0bits_wp (Mk_cr0bits cr0))
  let smep : (BitVec 1) := (_get_cr4bits_smep (Mk_cr4bits (Sail.BitVec.zeroExtend cr4 33)))
  let smap : (BitVec 1) := (_get_cr4bits_smap (Mk_cr4bits (Sail.BitVec.zeroExtend cr4 33)))
  let ac ← (( do (pure (_get_rflagsbits_ac (← readReg rflags))) ) : SailM (BitVec 1) )
  let nxe : (BitVec 1) := (_get_ia32_eferbits_nxe (Mk_ia32_eferbits ia32_efer))
  (ia32e_la_to_pa_without_tlb_internal (bits_of_int lin_addr 48) wp smep smap ac nxe
    implicit_supervisor_access_var r_w_x cpl)

def ia32e_la_to_pa (lin_addr : (BitVec 48)) (r_w_x : String) : SailM (BitVec 52) := do
  (ia32e_la_to_pa_without_tlb lin_addr r_w_x)

/-- Type quantifiers: k_addr_width : Nat, n : Nat, k_addr_width > 0 ∧ n > 0 -/
def rb (n : Nat) (addr : (BitVec k_addr_width)) (access_kind : String) : SailM (BitVec (8 * n)) := do
  let result : (BitVec (8 * n)) := (BitVec.zero (8 *i n))
  let loop_offset_lower := 0
  let loop_offset_upper := (n -i 1)
  let mut loop_vars := result
  for offset in [loop_offset_lower:loop_offset_upper:1]i do
    let result := loop_vars
    loop_vars ← do
      if ((! (← (canonical_address_p ((BitVec.toInt addr) +i offset)))) : Bool)
      then (x86_model_error "rb: non-canonical address")
      else (pure ())
      let lin_addr : (BitVec 48) := (BitVec.addInt (sail_mask_signed 48 addr) offset)
      let phys_addr ← (( do
        if ((← readReg app_view) : Bool)
        then (pure (Sail.BitVec.zeroExtend lin_addr 52))
        else (ia32e_la_to_pa lin_addr access_kind) ) : SailM (BitVec 52) )
      (pure (Sail.BitVec.updateSubrange result ((8 *i offset) +i 7) (8 *i offset)
          (← (memi phys_addr))))
  (pure loop_vars)

/-- Type quantifiers: len : Int -/
def observe_mem_write (addr : (BitVec 48)) (len : Int) : Unit :=
  ()

/-- Type quantifiers: k_addr_width : Nat, n : Nat, k_addr_width > 0 ∧ n > 0 -/
def wb (n : Nat) (addr : (BitVec k_addr_width)) (access_kind : String) (value : (BitVec (8 * n))) : SailM Unit := do
  let loop_offset_lower := 0
  let loop_offset_upper := (n -i 1)
  let mut loop_vars := ()
  for offset in [loop_offset_lower:loop_offset_upper:1]i do
    let () := loop_vars
    loop_vars ← do
      if ((! (← (canonical_address_p ((BitVec.toInt addr) +i offset)))) : Bool)
      then
        (do
          let _ : Unit :=
            if ((offset != 0) : Bool)
            then (observe_mem_write (sail_mask_signed 48 addr) (offset -i 1))
            else ()
          (x86_model_error "wb: non-canonical address"))
      else (pure ())
      let lin_addr : (BitVec 48) := (BitVec.addInt (sail_mask_signed 48 addr) offset)
      let phys_addr ← (( do
        if ((← readReg app_view) : Bool)
        then (pure (Sail.BitVec.zeroExtend lin_addr 52))
        else (ia32e_la_to_pa lin_addr access_kind) ) : SailM (BitVec 52) )
      (bang_memi phys_addr (Sail.BitVec.extractLsb value ((8 *i offset) +i 7) (8 *i offset)))
  (pure loop_vars)
  let dummy := (observe_mem_write (sail_mask_signed 48 addr) n)
  (pure ())

