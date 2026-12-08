import KrakenRefinement.Model.Forms.ExtMisc.Movsx

/-!
# E4 `ExtMisc`, model side: `bswap r32` and `bswap r64` (`0F C8+r`)

* `dispatch_bswap`: the two-byte dispatch of `C8`..`CF` to `x86_bswap`;
* `twobyte_plain_run`: the two-byte stage for an opcode without ModRM;
* `bswap_exec_run`: the handler after decode, at operand size 4 (no REX.W) or 8 (REX.W);
* `bswap64_val`, `bswap32_val`: the model's byte reversal (`logapp`/`logtail_int` over the
  integer value) is Kraken's (`++` of the bytes in reverse order), by `toNat`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Model.ExtMisc

/-! ## Values -/

theorem loghead8 (i : Int) : loghead_int 8 i = i % 256 := by
  simp only [loghead_int, BitVec.toNatInt, Sail.get_slice_int]
  simp
  omega

theorem iterate_div2 (y : Int) (k : Nat) :
    Sail.Nat.iterate (fun x : Int => x / 2) k y = y / 2 ^ k := by
  induction k generalizing y with
  | zero => simp [Sail.Nat.iterate]
  | succ k ih =>
    simp only [Sail.Nat.iterate, ih]
    rw [Int.ediv_ediv_of_nonneg (by decide), Int.pow_succ, Int.mul_comm]

theorem logtail_nat (k : Nat) (x : Nat) : logtail_int k (x : Int) = ((x / 2 ^ k : Nat) : Int) := by
  simp only [logtail_int, _shr_int_general, Int.shiftr]
  simp [iterate_div2]

theorem logapp8 (i j : Int) : logapp 8 i j = i % 256 + j * 256 := by
  simp only [logapp]
  rw [show ((8 : Nat) : Int) = 8 from rfl, loghead8]; rfl

theorem toNat_append' {n m : Nat} (x : BitVec n) (y : BitVec m) :
    (x ++ y).toNat = x.toNat * 2 ^ m + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

def bswapK64 (a : BitVec 64) : BitVec 64 :=
  (a.extractLsb' 0 8 ++ a.extractLsb' 8 8 ++ a.extractLsb' 16 8 ++ a.extractLsb' 24 8 ++
    a.extractLsb' 32 8 ++ a.extractLsb' 40 8 ++ a.extractLsb' 48 8 ++ a.extractLsb' 56 8)

def bswapR8 (x : Int) : Int :=
  logapp 8 (logtail_int 56 x) (logapp 8 (logtail_int 48 x) (logapp 8 (logtail_int 40 x)
    (logapp 8 (logtail_int 32 x) (logapp 8 (logtail_int 24 x) (logapp 8 (logtail_int 16 x)
      (logapp 8 (logtail_int 8 x) (logapp 8 (logtail_int 0 x) 0)))))))

theorem logtail_shr (k : Nat) (x : Nat) : logtail_int k (x : Int) = ((x >>> k : Nat) : Int) := by
  rw [logtail_nat, Nat.shiftRight_eq_div_pow]

theorem bswap64_key (a : BitVec 64) : bswapR8 (a.toNat : Int) = ((bswapK64 a).toNat : Int) := by
  simp only [bswapR8, logapp8, bswapK64, toNat_append', BitVec.extractLsb'_toNat]
  generalize a.toNat = x
  rw [show logtail_int 56 (x : Int) = _ from logtail_shr 56 x,
    show logtail_int 48 (x : Int) = _ from logtail_shr 48 x,
    show logtail_int 40 (x : Int) = _ from logtail_shr 40 x,
    show logtail_int 32 (x : Int) = _ from logtail_shr 32 x,
    show logtail_int 24 (x : Int) = _ from logtail_shr 24 x,
    show logtail_int 16 (x : Int) = _ from logtail_shr 16 x,
    show logtail_int 8 (x : Int) = _ from logtail_shr 8 x,
    show logtail_int 0 (x : Int) = _ from logtail_shr 0 x]
  generalize x >>> 56 = y7
  generalize x >>> 48 = y6
  generalize x >>> 40 = y5
  generalize x >>> 32 = y4
  generalize x >>> 24 = y3
  generalize x >>> 16 = y2
  generalize x >>> 8 = y1
  generalize x >>> 0 = y0
  simp only [Nat.reducePow]
  omega

def bswapK32 (a : BitVec 32) : BitVec 32 :=
  (a.extractLsb' 0 8 ++ a.extractLsb' 8 8 ++ a.extractLsb' 16 8 ++ a.extractLsb' 24 8)

def bswapR4 (x : Int) : Int :=
  logapp 8 (logtail_int 24 x) (logapp 8 (logtail_int 16 x)
    (logapp 8 (logtail_int 8 x) (logapp 8 (logtail_int 0 x) 0)))

theorem bswap32_key (a : BitVec 32) : bswapR4 (a.toNat : Int) = ((bswapK32 a).toNat : Int) := by
  simp only [bswapR4, logapp8, bswapK32, toNat_append', BitVec.extractLsb'_toNat]
  generalize a.toNat = x
  rw [show logtail_int 24 (x : Int) = _ from logtail_shr 24 x,
    show logtail_int 16 (x : Int) = _ from logtail_shr 16 x,
    show logtail_int 8 (x : Int) = _ from logtail_shr 8 x,
    show logtail_int 0 (x : Int) = _ from logtail_shr 0 x]
  generalize x >>> 24 = y3
  generalize x >>> 16 = y2
  generalize x >>> 8 = y1
  generalize x >>> 0 = y0
  simp only [Nat.reducePow]
  omega

theorem bswap64_val (a : BitVec 64) : bits_of_int (bswapR8 a.toNatInt) 64 = bswapK64 a := by
  rw [bits_of_int_eq, show a.toNatInt = (a.toNat : Int) from rfl, bswap64_key,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem bswap32_val (a : BitVec 64) :
    ((bits_of_int (bswapR4 ((a.setWidth 32).setWidth 64).toNatInt) 64).setWidth 32).setWidth 64 =
      (bswapK32 (a.setWidth 32)).setWidth 64 := by
  have e : ((a.setWidth 32).setWidth 64).toNatInt = ((a.setWidth 32).toNat : Int) := by
    simp [BitVec.toNatInt]
    omega
  rw [e, bswap32_key, bits_of_int_eq, BitVec.ofInt_natCast]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp

/-! ## Decode and execute -/

variable [SailChoice]

omit [SailChoice] in
/-- `C8`..`CF`: the opcode byte is `C8 + k` for `k < 8`. -/
theorem bswap_op_cases {op : BitVec 8} (h1 : 0xC8 ≤ op.toNat) (h2 : op.toNat ≤ 0xCF) :
    op = 0xC8#8 ∨ op = 0xC9#8 ∨ op = 0xCA#8 ∨ op = 0xCB#8 ∨ op = 0xCC#8 ∨ op = 0xCD#8 ∨
      op = 0xCE#8 ∨ op = 0xCF#8 := by
  bv_omega

set_option maxRecDepth 8000 in
theorem dispatch_bswap (pm sr tr pf mp rex modrm sib) {op : BitVec 8} (h1 : 0xC8 ≤ op.toNat)
    (h2 : op.toNat ≤ 0xCF) :
    two_byte_opcode_execute pm sr tr pf mp rex op modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_bswap pm sr tr pf rex op modrm sib) := by
  rcases bswap_op_cases h1 h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

omit [SailChoice] in
theorem bswap_decode_facts {op : BitVec 8} (h1 : 0xC8 ≤ op.toNat) (h2 : op.toNat ≤ 0xCF)
    (pn : BitVec 4) :
    two_byte_opcode_modr_m_p .Mode_64bit
      (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op (pfOf 0x0F#8 pn)) op = false ∧
    (op == 32#8 || (op == 33#8 || (op == 34#8 || op == 35#8))) = false := by
  revert pn
  rcases bswap_op_cases h1 h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The two-byte stage for an opcode `op` at `pc + T` without ModRM. -/
theorem twobyte_plain_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (T : Nat)
    (hc : ∀ k ≤ T + 1, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52} {rex op : BitVec 8}
    (hadr : _get_prefixes_adr pf = 0#8) (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 T)]? = some op)
    (hmp : two_byte_opcode_modr_m_p .Mode_64bit
      (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op pf) op = false)
    (hcr : (op == 32#8 || (op == 33#8 || (op == 34#8 || op == 35#8))) = false) (sr : BitVec 48) :
    (two_byte_opcode_decode_and_execute .Mode_64bit sr
        ((pc + BitVec.ofNat 64 T).setWidth 48) pf rex 0x0F#8).run σ =
      (two_byte_opcode_execute .Mode_64bit sr ((pc + BitVec.ofNat 64 (T + 1)).setWidth 48) pf
        (compute_mandatory_prefix_for_two_byte_opcode .Mode_64bit op pf) rex op 0#8 0#8).run σ :=
    by
  have hcT : Canonical (pc + BitVec.ofNat 64 T) := hc T (by omega)
  have hcT1 : Canonical (pc + BitVec.ofNat 64 (T + 1)) := hc (T + 1) (by omega)
  simp only [two_byte_opcode_decode_and_execute, run_bind, rme08_fetch_run h hrip _ hb1,
    add_to_iptr_off σ pc T 1 hcT (by decide) hcT1, hmp, Bool.false_eq_true, ↓reduceIte, run_pure,
    Bool.false_and, hcr, Mk_modr_m, Mk_sib, select_address_size, hadr, in_64bit_mode,
    BitVec.reduceBEq, Int.reduceBEq]

/-- The register `bswap` names: the opcode's low three bits, extended by REX.B. -/
def bswapReg (rex op : BitVec 8) : Reg64 :=
  regOfIdx (reg_index (Sail.BitVec.truncate (0x07#8 &&& op) 3) rex 0#2)

/-- The register's new value: the 8 bytes reversed (REX.W), or the low 4 bytes reversed and
zero-extended. -/
def bswapRes (W : Bool) (a : BitVec 64) : BitVec 64 :=
  if W then bswapK64 a else (bswapK32 (a.setWidth 32)).setWidth 64

/-- `bswap` after decode (`L` bytes): the register `idx` (from the opcode's low three bits and
REX.B) is byte-reversed at operand size 8 (REX.W) or 4 (the result zero-extended). -/
theorem bswap_exec_run {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (L : Nat) (hL : L ≤ 15)
    (hc : ∀ k ≤ L, Canonical (pc + BitVec.ofNat 64 k)) {pf : BitVec 52}
    (hopr : _get_prefixes_opr pf = 0) {rex op : BitVec 8} {W : Bool}
    (hw : logbitp_bits 3 rex = W) {a : BitVec 64}
    (ha : gprGet? σ.regs (bswapReg rex op) = some a) :
    (x86_bswap .Mode_64bit (pc.setWidth 48) ((pc + BitVec.ofNat 64 L).setWidth 48) pf rex op 0#8
        0#8).run σ = .ok ()
      { σ with
        regs := (gprSet σ.regs (bswapReg rex op) (bswapRes W a)).insert .rip
          (pc + BitVec.ofNat 64 L) }
      := by
  have hc0 : Canonical pc := canonical_of_offsets hc
  have hcL : Canonical (pc + BitVec.ofNat 64 L) := hc L (Nat.le_refl _)
  have hlog := h.log_register_writes
  have hlog' : ∀ q x, (gprSet σ.regs q x).get? .log_register_writes = some false := fun q x => by
    rw [get?_gprSet_of_not_gpr _ _ _ (fun q => by cases q <;> decide)]; exact hlog
  have hip : ∀ σ' : XState, σ'.regs.get? .log_register_writes = some false →
      (write_iptr .Mode_64bit ((pc + BitVec.ofNat 64 L).setWidth 48)).run σ' =
        .ok () { σ' with regs := σ'.regs.insert .rip (pc + BitVec.ofNat 64 L) } :=
    fun σ' hl => write_iptr_run hcL hl
  unfold bswapReg at ha
  cases W
  · simp only [x86_bswap, run_bind, select_operand_size_norexw hw hopr,
      check_range_run 2 8 4 (by decide) (by decide), check_instruction_length_ok L hL hc0 hcL,
      is_some, Bool.false_eq_true, ↓reduceIte, run_pure, rgfi_size4_run, ha,
      write_rgfi_size4_run _ _ _ hlog]
    refine (hip { σ with regs := gprSet σ.regs _ _ } (hlog' _ _)).trans ?_
    simp only [bswapRes, bswapReg, Bool.false_eq_true, ↓reduceIte]
    rw [← bswap32_val]
    rfl
  · simp only [x86_bswap, run_bind, select_operand_size_rexw hw,
      check_range_run 2 8 8 (by decide) (by decide), check_instruction_length_ok L hL hc0 hcL,
      is_some, Bool.false_eq_true, ↓reduceIte, run_pure, rgfi_size8_run, ha,
      write_rgfi_size8_run _ _ _ hlog]
    refine (hip { σ with regs := gprSet σ.regs _ _ } (hlog' _ _)).trans ?_
    simp only [bswapRes, bswapReg, ↓reduceIte]
    rw [← bswap64_val]
    rfl

end KrakenRefinement.Model.ExtMisc
