import KrakenRefinement.Programs.Six
import KrakenRefinement.Statement.RTotal

/-!
# Start states of the six programs on `sixHost`, and `R` for them

For each of memcpy, memset, keccak_f, Hasher::update, Hasher::finalize and
LayerSignature::read, `start<p>` is a Kraken state at the function's entry in `sixHost`
(`start_pc`: the address `sixHost`'s labels give the entry symbol, which is also the address
of the directive where the body starts, `start_addrOf`). All six share one data memory,
`startMem`:
* a stack `[0x7FFF_0000_0000, 0x7FFF_0000_8000)` with rsp = `0x7FFF_0000_7000` and the return
  address `0x2015c0` (`_start`) in the 8 bytes at rsp;
* the two GOT slots `0x207b50` and `0x207b58`, holding the ELF symbol values of memcpy
  (`0x2015e0`) and memset (`0x201640`);
* an argument buffer `[0x1000_0000, 0x1000_2000)`, zero; pointer arguments point into it.

Every data address is in `[0x205eb0, 2^47)` (`startMem_range`), and every code byte of
`sixHost` is below `0x205eb0` (`six_byteAddr_lt`), so `CodeDisjoint` holds by a range argument
and the data addresses are canonical. `start_R` then gives `∃ σ, R … start<p> σ` from
`rTotal`, `six_encodable` and `six_codeConsistent`, for every choice source with an inhabited
state type. `startMem_got_load`, `startMem_load_got` and `start_got` make the GOT obligation of
the `CallGot` form explicit: Kraken's 8-byte load of either slot reads the slot's value.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out

namespace KrakenRefinement.Programs

/-! ## Regions given by `List.At` -/

/-- An address of a region lies in its range. -/
theorem range_of_mem_At {bs : List UInt8} {base a : BitVec 64}
    (hw : base.toNat + bs.length ≤ 2 ^ 64) (h : a ∈ bs.At base) :
    base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + bs.length := by
  obtain ⟨i, hi, rfl⟩ := (mem_At_iff bs base a).mp h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- Lookup in a region, at an address in its range. -/
theorem getElem?_At_of_range {bs : List UInt8} {base a : BitVec 64}
    (hw : base.toNat + bs.length ≤ 2 ^ 64) (h₁ : base.toNat ≤ a.toNat) :
    (bs.At base)[a]? = bs[a.toNat - base.toNat]? := by
  rw [get?_At _ _ _ (by omega), BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using h₁)]

/-- Lookup in a region, at an address outside its range. -/
theorem getElem?_At_of_not_range {bs : List UInt8} {base a : BitVec 64}
    (hw : base.toNat + bs.length ≤ 2 ^ 64)
    (h : a.toNat < base.toNat ∨ base.toNat + bs.length ≤ a.toNat) : (bs.At base)[a]? = none :=
  Std.ExtHashMap.getElem?_eq_none fun hm => by
    have := range_of_mem_At hw hm
    omega

/-! ## The data memory -/

def stackBase : BitVec 64 := 0x7FFF_0000_0000

/-- The initial stack pointer. -/
def startRsp : UInt64 := 0x7FFF_0000_7000

/-- The return address `0x2015c0`, little-endian. -/
def retBytes : List UInt8 := [0xc0, 0x15, 0x20, 0, 0, 0, 0, 0]

/-- 32 KiB of stack, zero except the return address `0x2015c0` (`_start`, a canonical address
over a gap of `sixHost`) at `startRsp`. -/
def stackBytes : List UInt8 :=
  List.replicate 0x7000 0 ++ retBytes ++ List.replicate 0xFF8 0

def gotBase : BitVec 64 := 0x207b50

/-- The GOT words: memcpy's address at `0x207b50`, memset's at `0x207b58`. -/
def gotBytes : List UInt8 :=
  [0xe0, 0x15, 0x20, 0, 0, 0, 0, 0, 0x40, 0x16, 0x20, 0, 0, 0, 0, 0]

def bufBase : BitVec 64 := 0x1000_0000

/-- 8 KiB of argument buffer, zero. -/
def bufBytes : List UInt8 := List.replicate 0x2000 0

/-- The data memory of every start state. -/
def startMem : DataMem := stackBytes.At stackBase ∪ gotBytes.At gotBase ∪ bufBytes.At bufBase

theorem stackBytes_length : stackBytes.length = 0x8000 := by
  simp only [stackBytes, retBytes, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]

theorem gotBytes_length : gotBytes.length = 16 := rfl

theorem bufBytes_length : bufBytes.length = 0x2000 := List.length_replicate

theorem stackBase_toNat : stackBase.toNat = 0x7FFF_0000_0000 := rfl
theorem gotBase_toNat : gotBase.toNat = 0x207b50 := rfl
theorem bufBase_toNat : bufBase.toNat = 0x1000_0000 := rfl

/-- Every data address is above the code of `sixHost` and below `2^47`. -/
theorem startMem_range {a : BitVec 64} (h : a ∈ startMem) :
    0x205eb0 ≤ a.toNat ∧ a.toNat < 2 ^ 47 := by
  simp only [startMem, Std.ExtHashMap.mem_union_iff] at h
  rcases h with (h | h) | h
  · have := range_of_mem_At (by rw [stackBytes_length]; decide) h
    rw [stackBytes_length] at this
    rw [stackBase_toNat] at this
    omega
  · have := range_of_mem_At (by rw [gotBytes_length]; decide) h
    rw [gotBytes_length] at this
    rw [gotBase_toNat] at this
    omega
  · have := range_of_mem_At (by rw [bufBytes_length]; decide) h
    rw [bufBytes_length] at this
    rw [bufBase_toNat] at this
    omega

theorem startMem_canonical : ∀ a ∈ startMem, Canonical a := fun _ h =>
  canonical_of_lt (startMem_range h).2

/-- The GOT bytes in the data memory. -/
theorem startMem_getElem?_got {a : BitVec 64} (h₁ : 0x207b50 ≤ a.toNat)
    (h₂ : a.toNat < 0x207b60) : startMem[a]? = gotBytes[a.toNat - 0x207b50]? := by
  simp only [startMem, Std.ExtHashMap.getElem?_union]
  rw [getElem?_At_of_not_range (by rw [bufBytes_length]; decide)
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
    have ht : (gotBase + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = 0x207b50 + o + i := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, gotBase_toNat]
      omega
    rw [Std.ExtHashMap.get?_eq_getElem?, startMem_getElem?_got (by omega) (by omega), ht,
      show 0x207b50 + o + i - 0x207b50 = o + i by omega]
  simp only [Mem.loadBytes]
  rw [List.map_congr_left key]

/-- Kraken's 8-byte loads of the two GOT slots read memcpy's and memset's addresses. -/
theorem startMem_got_load :
    Mem.loadInt startMem 0x207b50 8 = some 0x2015e0 ∧
      Mem.loadInt startMem 0x207b58 8 = some 0x201640 := by
  have h0 := startMem_loadBytes_got 0 (by decide)
  have h8 := startMem_loadBytes_got 8 (by decide)
  rw [show gotBase + BitVec.ofNat 64 0 = 0x207b50 from rfl] at h0
  rw [show gotBase + BitVec.ofNat 64 8 = 0x207b58 from rfl] at h8
  simp only [Mem.loadInt, h0, h8]
  decide

/-- The stack bytes in the data memory. -/
theorem startMem_getElem?_stack {a : BitVec 64} (h₁ : 0x7FFF_0000_0000 ≤ a.toNat)
    (h₂ : a.toNat < 0x7FFF_0000_8000) :
    startMem[a]? = stackBytes[a.toNat - 0x7FFF_0000_0000]? := by
  simp only [startMem, Std.ExtHashMap.getElem?_union]
  rw [getElem?_At_of_not_range (by rw [bufBytes_length]; decide)
      (by rw [bufBytes_length, bufBase_toNat]; omega),
    getElem?_At_of_not_range (bs := gotBytes) (by decide) (by rw [gotBytes_length, gotBase_toNat]; omega),
    getElem?_At_of_range (by rw [stackBytes_length]; decide) (by rw [stackBase_toNat]; omega),
    stackBase_toNat, Option.none_or, Option.none_or]

/-- The return address sits at rsp. -/
theorem startMem_ret_load : Mem.loadInt startMem startRsp.toBitVec 8 = some 0x2015c0 := by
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

/-- The `CallGot` obligation on the Kraken side: from a start memory, Kraken's 8-byte load of a
GOT slot continues with the slot's value. -/
theorem startMem_load_got (d : MachineData) (hd : d.dmem = startMem)
    (ret : BitVec 64 → MachineData → Effects) (P : MachineState → Prop) :
    ((d.load 0x207b50 .W64 ret).All P ↔ (ret 0x2015e0 d).All P) ∧
      ((d.load 0x207b58 .W64 ret).All P ↔ (ret 0x201640 d).All P) := by
  simp only [MachineData.load, Effects.All_require_read_access, Width.bytes, hd,
    startMem_got_load.1, startMem_got_load.2]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-! ## The code of `sixHost` is below `0x205eb0` -/

theorem six_end : sixImage.base + (sixImage.exeProg.map (·.size)).sum = 0x205eb0 := by
  decide +kernel

/-- Every code byte lies below the end of the laid-out program, if that end does not wrap. -/
theorem byteAddr_toNat_lt [Host] {E : Encoder} {hints : Nat → E.Hint}
    (hE : ∀ k, (codeBytes E hints k).length ≤ Host.layout.instrSize k)
    (hw : Host.exe.startAddr.toBitVec.toNat + Host.exe.sizeBefore Host.exe.program.length < 2 ^ 64)
    {k j : Nat} (hj : j < (codeBytes E hints k).length) :
    (byteAddr k j).toNat <
      Host.exe.startAddr.toBitVec.toNat + Host.exe.sizeBefore Host.exe.program.length := by
  have hne : codeBytes E hints k ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨i, hi⟩ : ∃ i, Host.prog[k]? = some (.instr i : Directive) := by
    unfold codeBytes at hne
    split at hne
    · exact ⟨_, by assumption⟩
    · exact absurd rfl hne
  have hle := hE k
  have hs := Kraken.Executable.sizeBefore_succ Host.exe (exe_getElem?_instr hi)
  have ht := Exec.sizeBefore_le_total Host.exe (k + 1)
  simp only at hs
  simp only [byteAddr, Host.addrOf, Kraken.Executable.addrOf, Int64.toBitVec_add,
    BitVec.toNat_add, Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := Host.exe.sizeBefore k) (by omega), Nat.mod_eq_of_lt (a := j) (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- Every code byte of `sixHost` (any hints) is below `0x205eb0`. -/
theorem six_byteAddr_lt (hints : Nat → Enc.enc.Hint) {k j : Nat}
    (hj : j < (@codeBytes sixHost Enc.enc hints k).length) :
    (@byteAddr sixHost k j).toNat < 0x205eb0 := by
  letI := sixHost
  have htot : Host.exe.sizeBefore Host.exe.program.length = (sixImage.exeProg.map (·.size)).sum := by
    simp only [Kraken.Executable.sizeBefore, List.take_length]
    rw [show Host.exe.program = sixImage.exeProg from sixImage.apply_program]
  have hst : Host.exe.startAddr.toBitVec.toNat = sixImage.base := by
    show (Int64.ofNat sixImage.base).toBitVec.toNat = _
    rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := six_end; omega)
  have hend := six_end
  have := byteAddr_toNat_lt (enc_codeBytes_le hints) (by rw [htot, hst]; omega) hj
  rw [htot, hst] at this
  omega

theorem startMem_codeDisjoint (hints : Nat → Enc.enc.Hint) :
    @CodeDisjoint sixHost Enc.enc hints startMem := fun _ _ hj hm =>
  absurd (six_byteAddr_lt hints hj) (Nat.not_lt.mpr (startMem_range hm).1)

/-! ## The start states -/

/-- A start state at entry address `pc` with argument registers `rdi`, `rsi`, `rdx`. -/
def startState (pc rdi rsi rdx : UInt64) : MachineState :=
  ⟨{ regs := { rsp := startRsp, rdi, rsi, rdx }, dmem := startMem }, .ofNat pc.toNat⟩

/-- `R` holds for every start state at a canonical pc, for every choice source with an inhabited
state type. -/
theorem startState_R [SailChoice] (h : Nonempty SailChoice.src.α) {pc rdi rsi rdx : UInt64}
    (hpc : pc.toNat < 2 ^ 47) :
    ∃ σ, @R _ sixHost Enc.enc (fun _ => {}) (startState pc rdi rsi rdx) σ :=
  @rTotal Enc.enc sixHost _ (fun _ => {}) (startState pc rdi rsi rdx) h six_encodable
    (six_codeConsistent _) startMem_canonical
    (canonical_of_lt (by
      show (Int64.ofNat pc.toNat).toBitVec.toNat < _
      rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hpc))
    (startMem_codeDisjoint _)

def buf : UInt64 := 0x1000_0000
def buf2 : UInt64 := 0x1000_1000

/-- memcpy(dst = buf, src = buf2, n = 64). -/
def startMemcpy : MachineState := startState 0x2015e0 buf buf2 64
/-- memset(dst = buf, c = 0, n = 64). -/
def startMemset : MachineState := startState 0x201640 buf 0 64
/-- keccak_f(state = buf). -/
def startKeccakF : MachineState := startState 0x204e30 buf 0 0
/-- Hasher::update(self = buf, data = buf2, len = 64). -/
def startUpdate : MachineState := startState 0x205750 buf buf2 64
/-- Hasher::finalize(out = buf2, self = buf). -/
def startFinalize : MachineState := startState 0x205930 buf2 buf 0
/-- LayerSignature::read(out = buf, input = buf2, len = 64). -/
def startLayerRead : MachineState := startState 0x205b00 buf buf2 64

/-! Each pc is the entry: the address `sixHost`'s labels give the entry symbol, and the address of
the entry label directive where the body starts in the host program (`six_<p>_infix`). -/

theorem sixHost_labels : (letI := sixHost; (inferInstance : Labels)) = sixImage.labels :=
  sixImage.host_labels six_noWrap

theorem start_pc :
    startMemcpy.pc = sixImage.labels.label memcpyFn.entry ∧
    startMemset.pc = sixImage.labels.label memsetFn.entry ∧
    startKeccakF.pc = sixImage.labels.label keccakFFn.entry ∧
    startUpdate.pc = sixImage.labels.label updateFn.entry ∧
    startFinalize.pc = sixImage.labels.label finalizeFn.entry ∧
    startLayerRead.pc = sixImage.labels.label layerReadFn.entry := by
  have h := six_entry
  simp only [sixSet, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [h1, h2, h3, h4, h5, h6]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem start_addrOf :
    (letI := sixHost; Host.addrOf 7) = startMemcpy.pc ∧
    (letI := sixHost; Host.addrOf 40) = startMemset.pc ∧
    (letI := sixHost; Host.addrOf 84) = startKeccakF.pc ∧
    (letI := sixHost; Host.addrOf 702) = startUpdate.pc ∧
    (letI := sixHost; Host.addrOf 811) = startFinalize.pc ∧
    (letI := sixHost; Host.addrOf 897) = startLayerRead.pc := by
  simp only [Image.host_addrOf]
  decide +kernel

theorem start_R [SailChoice] (h : Nonempty SailChoice.src.α) :
    (∃ σ, @R _ sixHost Enc.enc (fun _ => {}) startMemcpy σ) ∧
    (∃ σ, @R _ sixHost Enc.enc (fun _ => {}) startMemset σ) ∧
    (∃ σ, @R _ sixHost Enc.enc (fun _ => {}) startKeccakF σ) ∧
    (∃ σ, @R _ sixHost Enc.enc (fun _ => {}) startUpdate σ) ∧
    (∃ σ, @R _ sixHost Enc.enc (fun _ => {}) startFinalize σ) ∧
    (∃ σ, @R _ sixHost Enc.enc (fun _ => {}) startLayerRead σ) :=
  ⟨startState_R h (by decide), startState_R h (by decide), startState_R h (by decide),
   startState_R h (by decide), startState_R h (by decide), startState_R h (by decide)⟩

/-- The start states hold the GOT words, so the `CallGot` load succeeds on the Kraken side. -/
theorem start_got (s : MachineState)
    (hs : s ∈ [startMemcpy, startMemset, startKeccakF, startUpdate, startFinalize,
      startLayerRead]) :
    Mem.loadInt s.data.dmem 0x207b50 8 = some 0x2015e0 ∧
      Mem.loadInt s.data.dmem 0x207b58 8 = some 0x201640 := by
  have : s.data.dmem = startMem := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [this]
  exact startMem_got_load

end KrakenRefinement.Programs
