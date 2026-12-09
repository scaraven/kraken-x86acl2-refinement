import KrakenRefinement.Programs3a20.Verify
import KrakenRefinement.Programs.Start
import LeanXmss3a20Elf.Rodata

/-!
# Start states of the six programs (leanVM 3a2085219b) on `verifyHost`, and `R` for them

As `Programs/Start.lean` does for `sixHost`, at the layout of the ELF built by leanVM's own link
recipe. For each of memcpy, memset, xmss_verify, keccak_f, Hasher::update and Hasher::finalize,
`start<p>` is a Kraken state at the function's entry in `verifyHost` (`start_pc`, `start_addrOf`).
All six share one data memory, `startMem`:
* a stack `[0x7FFF_0000_0000, 0x7FFF_0000_8000)` with rsp = `0x7FFF_0000_7000` (28 KiB below
  rsp, more than the 5456 bytes leanVM's `verify_correct` asks for) and the return address
  `0x2014b0` (`_start`) in the 8 bytes at rsp;
* the two GOT slots `0x207808` and `0x207810`, holding the ELF symbol values of memcpy
  (`0x2014e0`) and memset (`0x201540`);
* an argument buffer `[0x1000_0000, 0x1000_2000)`, zero; pointer arguments point into it (for
  xmss_verify: the 32-byte public key at `buf`, the 32-byte message at `buf2`, the 1556-byte
  signature at `buf3`);
* the ELF's `.rodata` section, 216 bytes at `0x200190`, the same bytes as the ae850bda ELF's
  (`rodata3a20_eq`), whose first 192 bytes are the Keccak round constants (`Programs.rodata_rc`).

Every data address is in `[0x200190, 0x200268)` (`.rodata`) or in `[0x206803, 2^47)`
(`startMem_range`), every code byte of `verifyHost` is in `[0x2014b0, 0x206803)`
(`verify_byteAddr_ge`, `verify_byteAddr_lt`), so `CodeDisjoint` holds and the data addresses
are canonical; `start_R` gives `∃ σ, R … start<p> σ` from `rTotal`, `verify_encodable` and
`verify_codeConsistent`, for every choice source with an inhabited state type. The states are
synthetic (zero buffers), not leanVM's preconditions with a known answer.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out

namespace KrakenRefinement.Programs3a20

open KrakenRefinement.Programs (range_of_mem_At mem_At_of_range getElem?_At_of_range
  getElem?_At_of_not_range byteAddr_toNat_lt byteAddr_toNat_ge rodataBytes rodataBytes_length
  rodata_words_load rodataWord keccakRC keccakRC_length rodata_rc canonical_of_lt Image
  enc_codeBytes_le exe_getElem?_instr)

/-! ## `.rodata` -/

/-- The `.rodata` bytes of the leanVM-built 3a2085219b ELF are those of the ae850bda ELF (at
another address), so `Programs.rodataBytes` and its lemmas apply. -/
theorem rodata3a20_eq : LeanXmss3a20Elf.Rodata.bytes = LeanXmssElf.Rodata.bytes := by
  decide +kernel

/-- The address of `.rodata` (`LeanXmss3a20Elf.Rodata.start`). -/
def rodataBase : BitVec 64 := 0x200190

theorem rodataBase_toNat : rodataBase.toNat = 0x200190 := rfl

theorem rodata_start : LeanXmss3a20Elf.Rodata.start = rodataBase.toNat := rfl

/-! ## The data memory -/

/-- The lowest address of the stack region. -/
def stackBase : BitVec 64 := 0x7FFF_0000_0000

/-- The initial stack pointer. -/
def startRsp : UInt64 := 0x7FFF_0000_7000

/-- The return address `0x2014b0` (`_start`), little-endian. -/
def retBytes : List UInt8 := [0xb0, 0x14, 0x20, 0, 0, 0, 0, 0]

/-- 32 KiB of stack, zero except the return address at `startRsp`. -/
def stackBytes : List UInt8 :=
  List.replicate 0x7000 0 ++ retBytes ++ List.replicate 0xFF8 0

/-- The address of the first GOT slot (memcpy's), `Host.gotSlot "memcpy"` under `verifyHost`
(`start_gotSlot`). -/
def gotBase : BitVec 64 := 0x207808

/-- The GOT words: memcpy's address at `0x207808`, memset's at `0x207810`. -/
def gotBytes : List UInt8 :=
  [0xe0, 0x14, 0x20, 0, 0, 0, 0, 0, 0x40, 0x15, 0x20, 0, 0, 0, 0, 0]

/-- The lowest address of the argument buffer. -/
def bufBase : BitVec 64 := 0x1000_0000

/-- 8 KiB of argument buffer, zero. -/
def bufBytes : List UInt8 := List.replicate 0x2000 0

/-- The data memory of every start state. -/
def startMem : DataMem :=
  stackBytes.At stackBase ∪ gotBytes.At gotBase ∪ bufBytes.At bufBase ∪ rodataBytes.At rodataBase

theorem stackBytes_length : stackBytes.length = 0x8000 := by
  simp only [stackBytes, retBytes, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]

theorem gotBytes_length : gotBytes.length = 16 := rfl

theorem bufBytes_length : bufBytes.length = 0x2000 := List.length_replicate

theorem stackBase_toNat : stackBase.toNat = 0x7FFF_0000_0000 := rfl
theorem gotBase_toNat : gotBase.toNat = 0x207808 := rfl
theorem bufBase_toNat : bufBase.toNat = 0x1000_0000 := rfl

/-- Every data address is in `.rodata`, below the code of `verifyHost`, or above that code and
below `2^47`. -/
theorem startMem_range {a : BitVec 64} (h : a ∈ startMem) :
    (0x200190 ≤ a.toNat ∧ a.toNat < 0x200268) ∨ (0x206803 ≤ a.toNat ∧ a.toNat < 2 ^ 47) := by
  simp only [startMem, Std.ExtHashMap.mem_union_iff] at h
  rcases h with ((h | h) | h) | h
  · have := range_of_mem_At (by rw [stackBytes_length]; decide) h
    rw [stackBytes_length, stackBase_toNat] at this
    omega
  · have := range_of_mem_At (by rw [gotBytes_length]; decide) h
    rw [gotBytes_length, gotBase_toNat] at this
    omega
  · have := range_of_mem_At (by rw [bufBytes_length]; decide) h
    rw [bufBytes_length, bufBase_toNat] at this
    omega
  · have := range_of_mem_At (by rw [rodataBytes_length]; decide) h
    rw [rodataBytes_length, rodataBase_toNat] at this
    omega

theorem startMem_lt {a : BitVec 64} (h : a ∈ startMem) : a.toNat < 2 ^ 47 := by
  rcases startMem_range h with h | h <;> omega

theorem startMem_canonical : ∀ a ∈ startMem, Canonical a := fun _ h =>
  canonical_of_lt (startMem_lt h)

/-- Every address of the argument buffer `[0x1000_0000, 0x1000_2000)` is in the data memory. -/
theorem startMem_buf {a : BitVec 64} (h₁ : 0x1000_0000 ≤ a.toNat)
    (h₂ : a.toNat < 0x1000_2000) : a ∈ startMem := by
  simp only [startMem, Std.ExtHashMap.mem_union_iff]
  exact Or.inl <| Or.inr (mem_At_of_range (by rw [bufBytes_length]; decide)
    (by rw [bufBase_toNat]; omega) (by rw [bufBytes_length, bufBase_toNat]; omega))

/-- The GOT bytes in the data memory. -/
theorem startMem_getElem?_got {a : BitVec 64} (h₁ : 0x207808 ≤ a.toNat)
    (h₂ : a.toNat < 0x207818) : startMem[a]? = gotBytes[a.toNat - 0x207808]? := by
  simp only [startMem, Std.ExtHashMap.getElem?_union]
  rw [getElem?_At_of_not_range (by rw [rodataBytes_length]; decide)
      (by rw [rodataBytes_length, rodataBase_toNat]; omega), Option.none_or,
    getElem?_At_of_not_range (by rw [bufBytes_length]; decide)
      (by rw [bufBytes_length, bufBase_toNat]; omega),
    getElem?_At_of_range (bs := gotBytes) (by decide) (by rw [gotBase_toNat]; omega),
    getElem?_At_of_not_range (by rw [stackBytes_length]; decide)
      (by rw [stackBytes_length, stackBase_toNat]; omega), gotBase_toNat, Option.or_none,
    Option.none_or]

/-- An 8-byte load inside the GOT reads the GOT bytes. -/
theorem startMem_loadBytes_got (o : Nat) (ho : o ≤ 8) :
    Mem.loadBytes startMem (gotBase + .ofNat 64 o) 8 =
      ((List.range 8).map fun i => gotBytes[o + i]?).mapM id := by
  have key : ∀ i ∈ List.range 8,
      startMem.get? (gotBase + .ofNat 64 o + .ofNat 64 i) = gotBytes[o + i]? := by
    intro i hi
    have hi := List.mem_range.mp hi
    have ht : (gotBase + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = 0x207808 + o + i := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, gotBase_toNat]
      omega
    rw [Std.ExtHashMap.get?_eq_getElem?, startMem_getElem?_got (by omega) (by omega), ht,
      show 0x207808 + o + i - 0x207808 = o + i by omega]
  simp only [Mem.loadBytes]
  rw [List.map_congr_left key]

/-- Kraken's 8-byte loads of the two GOT slots read memcpy's and memset's addresses. -/
theorem startMem_got_load :
    Mem.loadInt startMem 0x207808 8 = some 0x2014e0 ∧
      Mem.loadInt startMem 0x207810 8 = some 0x201540 := by
  have h0 := startMem_loadBytes_got 0 (by decide)
  have h8 := startMem_loadBytes_got 8 (by decide)
  rw [show gotBase + BitVec.ofNat 64 0 = 0x207808 from rfl] at h0
  rw [show gotBase + BitVec.ofNat 64 8 = 0x207810 from rfl] at h8
  simp only [Mem.loadInt, h0, h8]
  decide

/-- The stack bytes in the data memory. -/
theorem startMem_getElem?_stack {a : BitVec 64} (h₁ : 0x7FFF_0000_0000 ≤ a.toNat)
    (h₂ : a.toNat < 0x7FFF_0000_8000) :
    startMem[a]? = stackBytes[a.toNat - 0x7FFF_0000_0000]? := by
  simp only [startMem, Std.ExtHashMap.getElem?_union]
  rw [getElem?_At_of_not_range (by rw [rodataBytes_length]; decide)
      (by rw [rodataBytes_length, rodataBase_toNat]; omega), Option.none_or,
    getElem?_At_of_not_range (by rw [bufBytes_length]; decide)
      (by rw [bufBytes_length, bufBase_toNat]; omega),
    getElem?_At_of_not_range (bs := gotBytes) (by decide)
      (by rw [gotBytes_length, gotBase_toNat]; omega),
    getElem?_At_of_range (by rw [stackBytes_length]; decide) (by rw [stackBase_toNat]; omega),
    stackBase_toNat, Option.none_or, Option.none_or]

/-- The return address sits at rsp. -/
theorem startMem_ret_load : Mem.loadInt startMem startRsp.toBitVec 8 = some 0x2014b0 := by
  have key : ∀ i ∈ List.range 8,
      startMem.get? (startRsp.toBitVec + .ofNat 64 i) = retBytes[i]? := by
    intro i hi
    have hi := List.mem_range.mp hi
    have ht : (startRsp.toBitVec + BitVec.ofNat 64 i).toNat = 0x7FFF_0000_7000 + i := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show startRsp.toBitVec.toNat =
        0x7FFF_0000_7000 from rfl]
      omega
    rw [Std.ExtHashMap.get?_eq_getElem?, startMem_getElem?_stack (by omega) (by omega), ht,
      show 0x7FFF_0000_7000 + i - 0x7FFF_0000_0000 = 0x7000 + i by omega, stackBytes,
      List.append_assoc, List.getElem?_append_right (by rw [List.length_replicate]; omega),
      List.length_replicate, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simp only [retBytes, List.length_cons, List.length_nil]; omega)]
  simp only [Mem.loadInt, Mem.loadBytes]
  rw [List.map_congr_left key]
  decide

/-! ## The code of `verifyHost` is in `[0x2014b0, 0x206803)` -/

theorem verify_end : verifyImage.base + (verifyImage.exeProg.map (·.size)).sum = 0x206803 := by
  decide +kernel

theorem verify_exe_total : (letI := verifyHost;
    Host.exe.sizeBefore Host.exe.program.length) = (verifyImage.exeProg.map (·.size)).sum := by
  letI := verifyHost
  simp only [Kraken.Executable.sizeBefore, List.take_length]
  rw [show Host.exe.program = verifyImage.exeProg from verifyImage.apply_program]

theorem verify_exe_start : (letI := verifyHost; Host.exe.startAddr.toBitVec.toNat) =
    verifyImage.base := by
  show (Int64.ofNat verifyImage.base).toBitVec.toNat = _
  rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by have := verify_end; omega)

/-- Every code byte of `verifyHost` (any hints) is below `0x206803`. -/
theorem verify_byteAddr_lt (hints : Nat → Enc.enc.Hint) {k j : Nat}
    (hj : j < (@codeBytes verifyHost Enc.enc hints k).length) :
    (@byteAddr verifyHost k j).toNat < 0x206803 := by
  letI := verifyHost
  have hend := verify_end
  have := byteAddr_toNat_lt (enc_codeBytes_le hints)
    (by rw [verify_exe_total, verify_exe_start]; omega) hj
  rw [verify_exe_total, verify_exe_start] at this
  omega

/-- `verifyHost`'s program starts at `.rodata` (`0x200190`), and its first four directives (data
arrays and labels over `.rodata` and the gap before `.text`) take `0x2014b0 - 0x200190` bytes. -/
theorem verify_base : verifyImage.base = 0x200190 ∧
    ((verifyImage.exeProg.take 4).map (·.size)).sum = 0x2014b0 - 0x200190 := by
  decide +kernel

/-- Whether a directive is an instruction. -/
private def isInstrD : Directive → Bool
  | .instr _ => true
  | _ => false

/-- None of the first four directives of `verifyHost`'s program is an instruction. -/
theorem verify_head_noInstr : ∀ k < 4, verifyImage.prog[k]?.map isInstrD = some false := by
  decide +kernel

/-- Every code byte of `verifyHost` (any hints) is at or above `0x2014b0`, the start of `.text`. -/
theorem verify_byteAddr_ge (hints : Nat → Enc.enc.Hint) {k j : Nat}
    (hj : j < (@codeBytes verifyHost Enc.enc hints k).length) :
    0x2014b0 ≤ (@byteAddr verifyHost k j).toNat := by
  letI := verifyHost
  have hk : 4 ≤ k := by
    refine Nat.le_of_not_lt fun hk => ?_
    have hne : codeBytes Enc.enc hints k ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨i, hi⟩ : ∃ i, Host.prog[k]? = some (.instr i : Directive) := by
      unfold codeBytes at hne
      split at hne
      · exact ⟨_, by assumption⟩
      · exact absurd rfl hne
    have h := verify_head_noInstr k hk
    rw [show verifyImage.prog = Host.prog from rfl, hi] at h
    cases h
  have h4 : Host.exe.sizeBefore 4 = 0x2014b0 - 0x200190 := by
    simp only [Kraken.Executable.sizeBefore]
    rw [show Host.exe.program = verifyImage.exeProg from verifyImage.apply_program]
    exact verify_base.2
  have hend := verify_end
  have := byteAddr_toNat_ge (enc_codeBytes_le hints)
    (by rw [verify_exe_total, verify_exe_start]; omega) hk hj
  rw [verify_exe_start, verify_base.1, h4] at this
  omega

/-- No code byte of `verifyHost` is at an address of `startMem`. -/
theorem startMem_codeDisjoint (hints : Nat → Enc.enc.Hint) :
    @CodeDisjoint verifyHost Enc.enc hints startMem := fun _ _ hj hm => by
  have h1 := verify_byteAddr_ge hints hj
  have h2 := verify_byteAddr_lt hints hj
  rcases startMem_range hm with h | h <;> omega

/-! ## `.rodata` in the data memory: the round-constant loads -/

/-- The `.rodata` bytes in the data memory. -/
theorem startMem_getElem?_rodata {a : BitVec 64} (h₁ : 0x200190 ≤ a.toNat)
    (h₂ : a.toNat < 0x200268) : startMem[a]? = rodataBytes[a.toNat - 0x200190]? := by
  have hl : a.toNat - 0x200190 < rodataBytes.length := by rw [rodataBytes_length]; omega
  simp only [startMem, Std.ExtHashMap.getElem?_union]
  rw [getElem?_At_of_range (by rw [rodataBytes_length]; decide) (by rw [rodataBase_toNat]; omega),
    rodataBase_toNat, List.getElem?_eq_getElem hl, Option.some_or]

/-- Kraken's 8-byte load of the `i`-th round constant, from a start memory, reads it. -/
theorem startMem_rc_load (i : Nat) (hi : i < 24) :
    Mem.loadInt startMem (rodataBase + .ofNat 64 (8 * i)) 8 =
      some ((keccakRC[i]'(keccakRC_length ▸ hi)).toNat : Int) := by
  have key : ∀ j ∈ List.range 8,
      startMem.get? (rodataBase + .ofNat 64 (8 * i) + .ofNat 64 j) = rodataBytes[8 * i + j]? := by
    intro j hj
    have hj := List.mem_range.mp hj
    have ht : (rodataBase + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j).toNat =
        0x200190 + 8 * i + j := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, rodataBase_toNat]
      omega
    rw [Std.ExtHashMap.get?_eq_getElem?, startMem_getElem?_rodata (by omega) (by omega), ht,
      show 0x200190 + 8 * i + j - 0x200190 = 8 * i + j by omega]
  have hw : rodataWord i = (keccakRC[i]'(keccakRC_length ▸ hi)).toNat := by
    have := congrArg (·[i]?) rodata_rc
    simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some,
      List.getElem?_eq_getElem (keccakRC_length ▸ hi : i < keccakRC.length)] at this
    exact Option.some.inj this
  simp only [Mem.loadInt, Mem.loadBytes]
  rw [List.map_congr_left key, rodata_words_load i hi, hw]

/-- The label keccak_f loads the round constants through is `0x200190` under `verifyHost`, the
address of `.rodata` in the ELF. -/
theorem rodata_label :
    verifyImage.labels.label? ".Lanon.d9de0f74e5092ce4fc2069d197adfd4c.5" = some 0x200190 ∧
      rodataBase.toNat = LeanXmss3a20Elf.Rodata.start :=
  ⟨by decide +kernel, rfl⟩

/-! ## The start states -/

/-- A start state at entry address `pc` with argument registers `rdi`, `rsi`, `rdx`. -/
def startState (pc rdi rsi rdx : UInt64) : MachineState :=
  ⟨{ regs := { rsp := startRsp, rdi, rsi, rdx }, dmem := startMem }, .ofNat pc.toNat⟩

/-- `R` holds for every start state at a canonical pc, for every choice source with an inhabited
state type. -/
theorem startState_R [SailChoice] (h : Nonempty SailChoice.src.α) {pc rdi rsi rdx : UInt64}
    (hpc : pc.toNat < 2 ^ 47) :
    ∃ σ, @R _ verifyHost Enc.enc (fun _ => {}) (startState pc rdi rsi rdx) σ :=
  @rTotal Enc.enc verifyHost _ (fun _ => {}) (startState pc rdi rsi rdx) h verify_encodable
    (verify_codeConsistent _) startMem_canonical
    (canonical_of_lt (by
      show (Int64.ofNat pc.toNat).toBitVec.toNat < _
      rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hpc))
    (startMem_codeDisjoint _)

/-- The first argument buffer, the start of the buffer region. -/
def buf : UInt64 := 0x1000_0000
/-- The second argument buffer, 4 KiB above `buf`. -/
def buf2 : UInt64 := 0x1000_1000
/-- The third argument buffer, 6 KiB above `buf` (room for xmss_verify's 1556-byte signature). -/
def buf3 : UInt64 := 0x1000_1800

/-- The 64 bytes from `buf` and `buf2`, and the 1556 bytes from `buf3`, lie in the argument
buffer, so every pointer argument of the six start states points into the data memory. -/
theorem startMem_args :
    (∀ i < 64, BitVec.ofNat 64 (buf.toNat + i) ∈ startMem ∧
      BitVec.ofNat 64 (buf2.toNat + i) ∈ startMem) ∧
    ∀ i < 1556, BitVec.ofNat 64 (buf3.toNat + i) ∈ startMem := by
  have hb : buf.toNat = 0x1000_0000 := rfl
  have hb2 : buf2.toNat = 0x1000_1000 := rfl
  have hb3 : buf3.toNat = 0x1000_1800 := rfl
  refine ⟨fun i hi => ⟨?_, ?_⟩, fun i hi => ?_⟩ <;> apply startMem_buf <;>
    simp only [BitVec.toNat_ofNat, hb, hb2, hb3] <;> omega

/-- memcpy(dst = buf, src = buf2, n = 64). -/
def startMemcpy : MachineState := startState 0x2014e0 buf buf2 64
/-- memset(dst = buf, c = 0, n = 64). -/
def startMemset : MachineState := startState 0x201540 buf 0 64
/-- xmss_verify(pk = buf, msg = buf2, sig = buf3). -/
def startXmssVerify : MachineState := startState 0x204990 buf buf2 buf3
/-- keccak_f(state = buf). -/
def startKeccakF : MachineState := startState 0x205b40 buf 0 0
/-- Hasher::update(self = buf, data = buf2, len = 64). -/
def startUpdate : MachineState := startState 0x206460 buf buf2 64
/-- Hasher::finalize(out = buf2, self = buf). -/
def startFinalize : MachineState := startState 0x206640 buf2 buf 0

/-- The six start states. -/
def starts : List MachineState :=
  [startMemcpy, startMemset, startXmssVerify, startKeccakF, startUpdate, startFinalize]

/-- The labels `verifyHost` derives are `verifyImage.labels`. -/
theorem verifyHost_labels : (letI := verifyHost; (inferInstance : Labels)) = verifyImage.labels :=
  verifyImage.host_labels verify_wf

/-- Each pc is the entry: the address `verifyHost`'s labels give the entry symbol. -/
theorem start_pc :
    starts.map (some ·.pc) = fns.map (verifyImage.labels.label? ·.entry) := by
  decide +kernel

/-- Each pc is the address of the entry label directive where the body starts in the host
program (`verify_<p>_infix`). -/
theorem start_addrOf :
    [7, 40, 74, 870, 1488, 1597].map (letI := verifyHost; Host.addrOf ·) = starts.map (·.pc) := by
  simp only [List.map_cons, List.map_nil, Image.host_addrOf]
  decide +kernel

theorem start_R [SailChoice] (h : Nonempty SailChoice.src.α) :
    ∀ s ∈ starts, ∃ σ, @R _ verifyHost Enc.enc (fun _ => {}) s σ := by
  intro s hs
  simp only [starts, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> exact startState_R h (by decide)

/-- The start states hold the GOT words, so the `CallGot` load succeeds on the Kraken side. -/
theorem start_got (s : MachineState) (hs : s ∈ starts) :
    Mem.loadInt s.data.dmem 0x207808 8 = some 0x2014e0 ∧
      Mem.loadInt s.data.dmem 0x207810 8 = some 0x201540 := by
  have : s.data.dmem = startMem := by
    simp only [starts, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [this]
  exact startMem_got_load

/-- The GOT slots `verifyHost` gives memcpy and memset, and the words in them are the entry labels
of memcpy and memset. -/
theorem start_gotSlot :
    (letI := verifyHost; Host.gotSlot memcpyFn.entry) = some 0x207808 ∧
      (letI := verifyHost; Host.gotSlot memsetFn.entry) = some 0x207810 ∧
      verifyImage.labels.label? memcpyFn.entry = some 0x2014e0 ∧
      verifyImage.labels.label? memsetFn.entry = some 0x201540 := by
  decide +kernel

/-- The return address is the `_start` label, and directive 4 of `verifyHost`, which starts there,
is a 32-byte data array, not an instruction. -/
theorem start_ret :
    verifyImage.labels.label? "_start" = some 0x2014b0 ∧
      (letI := verifyHost; Host.addrOf 4) = 0x2014b0 ∧
      verifyImage.prog[4]? = some (.byteArray (ByteArray.mk (Array.replicate 32 0))) := by
  simp only [Image.host_addrOf]
  decide +kernel

end KrakenRefinement.Programs3a20
