import Compose.Verify
import Compose.Witness

/-!
# Non-vacuity for keccak_f and for `verify_refines`

At `verifyHost`, the start states `startKeccakF` and `startXmssVerify` of
`Programs3a20/Start.lean` satisfy, jointly, every hypothesis of `keccakF_refines` and of
`verify_refines`. For xmss_verify the inputs are the all-zero public key, message and signature
in the argument buffer (`buf`, `buf2`, `buf3`), the return address is `0x2014b0` (`_start`); the
round constants are the ELF's `.rodata` at the label leanVM's statement names, and the GOT slots
hold the ELF's memcpy and memset addresses. `verify_reached`: from that configuration the model
returns to `0x2014b0` with leanXMSS's verdict on those inputs in RAX.

What is not shown: a start state for `Hasher::update` or `Hasher::finalize`, whose preconditions
ask for a hasher state that `Keccak.HasherHolds` some absorbed input; the zero buffer is not shown
to be one.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open NativeRustc NativeRustc.Keccak Native.Keccak LeanVM.Protocol.KeccakHash
open NativeRustcX64.XmssVerifier (pkSize msgSize sigSize xmssStackSize retAddrSize roundConstsAddr
  roundConstsBytes ReadOnlyBuf GotSlotsOk stackBottomAddr)
open NativeRustcX64 (StackOk BytesAt reg)
open KrakenRefinement KrakenRefinement.Lift KrakenRefinement.Programs3a20
open KrakenRefinement.Programs (getElem?_At_of_range getElem?_At_of_not_range rodataBytes
  rodataBytes_length)

namespace KrakenCompose

/-! ## Reading byte lists out of `startMem` -/

theorem bytesAt_of_getElem? {d : DataMem} {a : BitVec 64} {bs : List UInt8}
    (h : ∀ i < bs.length, d[a + BitVec.ofNat 64 i]? = bs[i]?) : BytesAt d a bs :=
  fun i hi => by rw [Std.ExtHashMap.get?_eq_getElem?, h i hi, List.getElem?_eq_getElem hi]

theorem toNat_add_small (a : BitVec 64) {c i : Nat} (ha : a.toNat = c) (h : c + i < 2 ^ 64) :
    (a + BitVec.ofNat 64 i).toNat = c + i := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ha]
  omega

/-- The argument buffer is zero. -/
theorem startMem_getElem?_buf {a : BitVec 64} (h₁ : 0x1000_0000 ≤ a.toNat)
    (h₂ : a.toNat < 0x1000_2000) : startMem[a]? = some 0 := by
  simp only [startMem, Std.ExtHashMap.getElem?_union]
  rw [getElem?_At_of_not_range (by rw [rodataBytes_length]; decide)
      (by rw [rodataBytes_length, rodataBase_toNat]; omega), Option.none_or,
    getElem?_At_of_range (by rw [bufBytes_length]; decide) (by rw [bufBase_toNat]; omega),
    bufBase_toNat, bufBytes, List.getElem?_replicate_of_lt (by omega)]
  rfl

theorem zeros_at {a : BitVec 64} {n : Nat} (h₁ : 0x1000_0000 ≤ a.toNat)
    (h₂ : a.toNat + n ≤ 0x1000_2000) : BytesAt startMem a (List.replicate n 0) := by
  apply bytesAt_of_getElem?
  intro i hi
  rw [List.length_replicate] at hi
  have ht := toNat_add_small a rfl (i := i) (by omega)
  rw [startMem_getElem?_buf (by rw [ht]; omega) (by rw [ht]; omega),
    List.getElem?_replicate_of_lt hi]

/-- The first 192 bytes of the ELF's `.rodata` are leanVM's round-constant bytes. -/
theorem rodata_rcBytes : rodataBytes.take 192 = NativeRustcX64.rcBytes := by decide +kernel

theorem rcBytes_length : NativeRustcX64.rcBytes.length = 192 := by
  rw [← rodata_rcBytes, List.length_take, rodataBytes_length]
  rfl

theorem startMem_rc : BytesAt startMem 0x200190 NativeRustcX64.rcBytes := by
  apply bytesAt_of_getElem?
  intro i hi
  rw [rcBytes_length] at hi
  have ht := toNat_add_small (0x200190 : BitVec 64) (c := 0x200190) rfl (i := i) (by omega)
  rw [startMem_getElem?_rodata (by rw [ht]; omega) (by rw [ht]; omega), ht, ← rodata_rcBytes,
    List.getElem?_take_of_lt hi, Nat.add_sub_cancel_left]

/-- The 8 bytes at the start rsp are the return address `0x2014b0`, as leanVM writes it. -/
theorem start_retBytes (m : MachineData) (hm : m.dmem = startMem) (hsp : m.regs.rsp = startRsp) :
    BytesAt m.dmem (NativeRustcX64.rspOf m)
      (wordBytes (UInt64.ofBitVec (0x2014b0 : Int64).toBitVec)) := by
  have hw : wordBytes (UInt64.ofBitVec (0x2014b0 : Int64).toBitVec) = retBytes := by decide
  have hr : NativeRustcX64.rspOf m = (0x7FFF_0000_7000 : BitVec 64) := by
    simp [NativeRustcX64.rspOf, Reg64s.get64, hsp, startRsp]
  rw [hw, hm, hr]
  apply bytesAt_of_getElem?
  intro i hi
  have hi : i < 8 := by simpa [retBytes] using hi
  have ht := toNat_add_small (0x7FFF_0000_7000 : BitVec 64) (c := 0x7FFF_0000_7000) rfl (i := i)
    (by omega)
  rw [startMem_getElem?_stack (by omega) (by omega), ht,
    show 0x7FFF_0000_7000 + i - 0x7FFF_0000_0000 = 0x7000 + i by omega, stackBytes,
    List.append_assoc, List.getElem?_append_right (by rw [List.length_replicate]; omega),
    List.length_replicate, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simp only [retBytes, List.length_cons, List.length_nil]; omega)]

section
attribute [local instance] verifyHost

/-- The round constants' label is `.rodata`'s address, `0x200190`. -/
theorem rcAddr_eq : NativeRustcX64.rcAddr = 0x200190 := by
  rw [verifyHost_labels']
  decide +kernel

theorem start_rspNat (m : MachineData) (hsp : m.regs.rsp = startRsp) :
    (NativeRustcX64.rspOf m).toNat = 0x7FFF_0000_7000 := by
  simp [NativeRustcX64.rspOf, Reg64s.get64, hsp, startRsp]

theorem start_stackBelow (m : MachineData) (hsp : m.regs.rsp = startRsp) {n : Nat}
    (hn : n ≤ 0x7000) : (NativeRustcX64.stackBelow m n).toNat = 0x7FFF_0000_7000 - n := by
  have hr := start_rspNat m hsp
  simp only [NativeRustcX64.stackBelow]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hr, BitVec.toNat_ofNat]; omega), hr,
    BitVec.toNat_ofNat]
  omega

/-- leanVM's `RcAt m n` at a start state. -/
theorem start_rcAt (m : MachineData) (hm : m.dmem = startMem) (hsp : m.regs.rsp = startRsp)
    {n : Nat} (hn : n ≤ 0x7000) : NativeRustcX64.RcAt m n := by
  have hb := start_stackBelow m hsp hn
  refine ⟨?_, ?_, Or.inl ?_⟩ <;> rw [rcAddr_eq]
  · rw [hm]; exact startMem_rc
  · exact noWrap (by decide)
  · show 0x200190 + 192 ≤ (NativeRustcX64.stackBelow m n).toNat
    rw [hb]; omega

/-- The GOT slots of `verifyHost` and the entry addresses of memcpy and memset. -/
theorem got_labels :
    NativeRustcX64.gotAddr "memcpy" = 0x207808 ∧ NativeRustcX64.gotAddr "memset" = 0x207810 ∧
      (label "memcpy").toBitVec.toInt = 0x2014e0 ∧
      (label "memset").toBitVec.toInt = 0x201540 := by
  rw [verifyHost_labels']
  decide +kernel

theorem gotBytes_take : gotBytes.take 8 = Int.toBytes 8 0x2014e0 := by decide
theorem gotBytes_drop : gotBytes.drop 8 = Int.toBytes 8 0x201540 := by decide

/-- The loader's GOT slots for memcpy and memset, at a start state. -/
theorem start_gotSlotsOk (m : MachineData) (hm : m.dmem = startMem)
    (hsp : m.regs.rsp = startRsp) : GotSlotsOk m xmssStackSize ["memcpy", "memset"] := by
  obtain ⟨g1, g2, l1, l2⟩ := got_labels
  have hb := start_stackBelow m hsp (n := xmssStackSize) (by decide)
  have hs : NativeRustcX64.rspOf m - BitVec.ofNat 64 xmssStackSize =
      NativeRustcX64.stackBelow m xmssStackSize := rfl
  refine ⟨fun l hl => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · rw [g1, l1, hs]
      refine ⟨?_, noWrap (by decide), Or.inl ?_, fun _ h => nomatch h⟩
      · rw [hm]
        apply bytesAt_of_getElem?
        intro i hi
        have hi : i < 8 := by rwa [show (Int.toBytes 8 0x2014e0).length = 8 by decide] at hi
        have ht := toNat_add_small (0x207808 : BitVec 64) (c := 0x207808) rfl (i := i) (by omega)
        rw [startMem_getElem?_got (by rw [ht]; omega) (by rw [ht]; omega), ht,
          Nat.add_sub_cancel_left, ← gotBytes_take, List.getElem?_take_of_lt hi]
      · show 0x207808 + 8 ≤ (NativeRustcX64.stackBelow m xmssStackSize).toNat
        rw [hb]; decide
    · rw [g2, l2, hs]
      refine ⟨?_, noWrap (by decide), Or.inl ?_, fun _ h => nomatch h⟩
      · rw [hm]
        apply bytesAt_of_getElem?
        intro i hi
        have hi : i < 8 := by rwa [show (Int.toBytes 8 0x201540).length = 8 by decide] at hi
        have ht := toNat_add_small (0x207810 : BitVec 64) (c := 0x207810) rfl (i := i) (by omega)
        rw [startMem_getElem?_got (by rw [ht]; omega) (by rw [ht]; omega), ht, ← gotBytes_drop,
          List.getElem?_drop, show 0x207810 + i - 0x207808 = 8 + i by omega]
      · show 0x207810 + 8 ≤ (NativeRustcX64.stackBelow m xmssStackSize).toNat
        rw [hb]; decide
  · refine List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ h => nomatch h) .nil)
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl
    rw [g1, g2]
    exact Or.inl (by decide)

/-! ## keccak_f -/

theorem startKeccakF_pre : NativeRustcX64.KeccakFPre startKeccakF.data := by
  have hb := start_stackBelow startKeccakF.data rfl (n := NativeRustcX64.keccakFStack) (by decide)
  refine ⟨start_stackOk _ rfl rfl (by decide), start_rcAt _ rfl rfl (by decide),
    mapped_buf (by decide) (by decide), noWrap (by decide), Or.inl ?_, Or.inr ?_⟩
  · show 0x10000000 + 200 ≤ (NativeRustcX64.stackBelow startKeccakF.data _).toNat
    rw [hb]; decide
  · rw [rcAddr_eq]; decide

theorem keccakF_start_eq :
    (⟨startKeccakF.data, label NativeRustcX64.Common.KeccakF.entryLabel⟩ : MachineState) =
      startKeccakF := by
  have := congrArg (·[3]?) entries_starts
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.map_cons, starts,
    Option.some.injEq] at this
  rw [this]

/-- Every hypothesis of `keccakF_refines` holds, jointly, at `startKeccakF` (permute the 200 zero
bytes at `buf`), for some model state `σ`. -/
theorem keccakF_nonvacuous [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ (m : MachineData) (σ : XState), m = startKeccakF.data ∧
      NativeRustcX64.KeccakFPre m ∧ DomMargin m.dmem ∧
      Canonical (NativeRustcX64.retOf m).toBitVec ∧
      R Enc.enc (fun _ => {}) ⟨m, label NativeRustcX64.Common.KeccakF.entryLabel⟩ σ := by
  obtain ⟨σ, hR⟩ := start_R hne startKeccakF (by simp [starts])
  exact ⟨_, σ, rfl, startKeccakF_pre, startMem990_domMargin,
    start_retOf_canonical _ rfl rfl, keccakF_start_eq ▸ hR⟩

/-- `keccakF_refines`'s conclusion, reached from `startKeccakF`. -/
theorem keccakF_reached [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startKeccakF σ ∧
      ∃ n σ' s', runN n σ = some σ' ∧
        (s'.pc = 0x2014b0 ∧
          NativeRustcX64.rspOf s'.data = NativeRustcX64.rspOf startKeccakF.data + 8#64 ∧
          NativeRustcX64.KeccakFPost startKeccakF.data s'.data) ∧
        R Enc.enc (fun _ => {}) s' σ' := by
  obtain ⟨m, σ, rfl, hP, hm, hr, hR⟩ := keccakF_nonvacuous hne
  obtain ⟨n, σ', s', hrun, ⟨hpc, hsp, hQ⟩, hR', -, -⟩ := keccakF_refines hP hm hr hR
  refine ⟨σ, keccakF_start_eq ▸ hR, n, σ', s', hrun, ⟨?_, hsp, hQ⟩, hR'⟩
  rw [hpc, start_retOf _ rfl rfl]

/-! ## xmss_verify -/

/-- The all-zero inputs. -/
abbrev zeroPk : Vector UInt8 pkSize := Vector.replicate _ 0
abbrev zeroMsg : Vector UInt8 msgSize := Vector.replicate _ 0
abbrev zeroSig : Vector UInt8 sigSize := Vector.replicate _ 0

theorem xmssVerify_start_eq :
    (⟨startXmssVerify.data, label NativeRustcX64.Xmss.XmssVerify.entryLabel⟩ : MachineState) =
      startXmssVerify := by
  have := congrArg (·[2]?) entries_starts
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.map_cons, starts,
    Option.some.injEq] at this
  rw [this]

/-- A buffer of zeros in the argument region, apart from the stack span of `verify_correct`. -/
theorem start_zeroBuf (m : MachineData) (hm : m.dmem = startMem) (hsp : m.regs.rsp = startRsp)
    {a : BitVec 64} {n : Nat} (h₁ : 0x1000_0000 ≤ a.toNat) (h₂ : a.toNat + n ≤ 0x1000_2000) :
    ReadOnlyBuf m.dmem a (List.replicate n 0) m (xmssStackSize + retAddrSize) := by
  have hb := start_stackBelow m hsp (n := xmssStackSize) (by decide)
  refine ⟨hm ▸ zeros_at h₁ h₂, ?_, Or.inl ?_⟩ <;> rw [List.length_replicate]
  · show a.toNat + n ≤ 2 ^ 64; omega
  · show a.toNat + n ≤ (NativeRustcX64.stackBelow m xmssStackSize).toNat
    rw [hb, NativeRustcX64.XmssVerifier.xmssStackSize_eq]; omega

/-- Every hypothesis of `verify_refines` holds, jointly, at `startXmssVerify` with the all-zero
public key, message and signature and the return address `0x2014b0`, for some model state `σ`. -/
theorem verify_nonvacuous [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ : XState,
      StackOk startXmssVerify.data xmssStackSize ∧
      BytesAt startXmssVerify.data.dmem (NativeRustcX64.rspOf startXmssVerify.data)
        (wordBytes (UInt64.ofBitVec (0x2014b0 : Int64).toBitVec)) ∧
      ReadOnlyBuf startXmssVerify.data.dmem roundConstsAddr roundConstsBytes
        startXmssVerify.data (xmssStackSize + retAddrSize) ∧
      ReadOnlyBuf startXmssVerify.data.dmem (reg startXmssVerify.data .rdi) zeroPk.toList
        startXmssVerify.data (xmssStackSize + retAddrSize) ∧
      ReadOnlyBuf startXmssVerify.data.dmem (reg startXmssVerify.data .rsi) zeroMsg.toList
        startXmssVerify.data (xmssStackSize + retAddrSize) ∧
      ReadOnlyBuf startXmssVerify.data.dmem (reg startXmssVerify.data .rdx) zeroSig.toList
        startXmssVerify.data (xmssStackSize + retAddrSize) ∧
      GotSlotsOk startXmssVerify.data xmssStackSize ["memcpy", "memset"] ∧
      DomMargin startXmssVerify.data.dmem ∧ Canonical (0x2014b0 : Int64).toBitVec ∧
      R Enc.enc (fun _ => {})
        ⟨startXmssVerify.data, label NativeRustcX64.Xmss.XmssVerify.entryLabel⟩ σ := by
  obtain ⟨σ, hR⟩ := start_R hne startXmssVerify (by simp [starts])
  have hb := start_stackBelow startXmssVerify.data rfl (n := xmssStackSize) (by decide)
  refine ⟨σ, start_stackOk _ rfl rfl (by decide), start_retBytes _ rfl rfl, ?_,
    start_zeroBuf _ rfl rfl (by decide) (by decide),
    start_zeroBuf _ rfl rfl (by decide) (by decide),
    start_zeroBuf _ rfl rfl (by decide) (by decide), start_gotSlotsOk _ rfl rfl,
    startMem990_domMargin, by decide, xmssVerify_start_eq ▸ hR⟩
  have hrc := NativeRustcX64.rcTable_eq
  refine ⟨?_, ?_, Or.inl ?_⟩ <;>
    simp only [NativeRustcX64.XmssVerifier.roundConstsBytes,
      NativeRustcX64.XmssVerifier.roundConstsAddr, hrc, rcBytes_length, rcAddr_eq]
  · exact startMem_rc
  · exact noWrap (by decide)
  · show 0x200190 + 192 ≤ (NativeRustcX64.stackBelow startXmssVerify.data xmssStackSize).toNat
    rw [hb]; decide

/-- `verify_model` from that configuration: the model returns to `0x2014b0` with leanXMSS's
verdict on the all-zero inputs in RAX. -/
theorem verify_reached [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.enc (fun _ => {}) startXmssVerify σ ∧
      ∃ n σ', runN n σ = some σ' ∧
        σ'.regs.get? .rip = some 0x2014b0 ∧
        gprGet? σ'.regs .rax =
          some (if LeanXmss.verifyWithKeccak ⟨zeroPk⟩ ⟨zeroMsg⟩ ⟨zeroSig⟩ then 1 else 0) := by
  obtain ⟨σ, h1, h2, h3, h4, h5, h6, h7, h8, h9, hR⟩ := verify_nonvacuous hne
  obtain ⟨n, σ', hrun, hrip, hrax, -⟩ :=
    verify_model zeroPk zeroMsg zeroSig _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 hR
  exact ⟨σ, xmssVerify_start_eq ▸ hR, n, σ', hrun, hrip, hrax⟩

end

end KrakenCompose
