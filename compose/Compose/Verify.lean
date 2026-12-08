import Compose.Programs
import Compose.Spec

/-!
# leanVM's `verify_correct`, on the x86isa model

`verify_refines` composes leanVM's `NativeRustcX64.XmssVerifier.verify_correct` (lean_sig_asm at
3a2085219b) with `headline_990_ret`. leanVM's theorem is stated for every Kraken `Host` in which
xmss_verify and its five callees are `Placed`; here the host is `verifyHost`, the six functions at
the addresses of the ELF that leanVM's own link recipe builds, and the six `Placed` hypotheses are
discharged by the kernel (`Compose.Programs`). The host's `ProgIn S_xmss3a20` and `Encodable` are
proved in `KrakenRefinement` (`verifyHost_progIn`, `verify_encodable`), so issue I-2 does not
arise and neither is a hypothesis here.

Every other hypothesis of `verify_correct` is kept verbatim (items 2 to 5 below). The lift adds
two, on the start state: `DomMargin initState.dmem` and a canonical return address. The
conclusion is `verify_correct`'s postcondition, on a Kraken state `s'` that is `R`-related to the
model state `σ'` the model reaches in `n` steps without fault.

`verify_model` reads the conclusion off the model's own state through `R`: RIP is the return
address, RAX is leanXMSS's verdict, RSP is 8 above its entry value, the callee-saved registers
have their entry values, and every model byte at a mapped address outside the `xmssStackSize`
bytes below the entry RSP is unchanged (the model's bytes at unmapped addresses are unchanged
by `Frame`).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open NativeRustc NativeRustc.Keccak Native.Keccak LeanVM.Protocol.KeccakHash
open NativeRustcX64.XmssVerifier (pkSize msgSize sigSize xmssStackSize retAddrSize roundConstsAddr
  roundConstsBytes ReadOnlyBuf GotSlotsOk stackBottomAddr CalleeSavedAndMemKept)
open NativeRustcX64 (StackOk BytesAt SameOutside InRange reg calleeSaved)
open KrakenRefinement KrakenRefinement.Lift KrakenRefinement.Programs3a20

namespace KrakenCompose

section
attribute [local instance] verifyHost

/-- **The rustc-compiled leanXMSS verifier is correct on the x86isa model** (x86-64, at the
leanVM-built ELF layout). Hypotheses 2 to 5 are `verify_correct`'s; the lift adds the margin and a
canonical return address; `R` relates the model state to Kraken's at `xmss_verify`'s entry. -/
theorem verify_refines [SailChoice]
    -- 2. Byte inputs (32 B pk, 32 B msg, 1556 B sig).
    (pkBytes : Vector UInt8 pkSize)
    (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize)
    -- 3. Initial CPU state, return address at entry RSP, and ABI stack.
    (initState : MachineData)
    (retAddr : Int64)
    (hStackOk : StackOk initState xmssStackSize)
    (hRetAddr : BytesAt initState.dmem (NativeRustcX64.rspOf initState)
      (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    -- 4. Read-only program data (.rodata) and caller input buffers (rdi, rsi, rdx).
    (hRoundConsts : ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes
      initState (xmssStackSize + retAddrSize))
    (hPkBuf : ReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList
      initState (xmssStackSize + retAddrSize))
    (hMsgBuf : ReadOnlyBuf initState.dmem (reg initState .rsi) msgBytes.toList
      initState (xmssStackSize + retAddrSize))
    (hSigBuf : ReadOnlyBuf initState.dmem (reg initState .rdx) sigBytes.toList
      initState (xmssStackSize + retAddrSize))
    -- 5. Loader-populated GOT slots for memcpy and memset.
    (hGotSlots : GotSlotsOk initState xmssStackSize ["memcpy", "memset"])
    -- The lift: the address-space margin and a canonical return address.
    (hm : DomMargin initState.dmem) (hr : Canonical retAddr.toBitVec)
    -- The model state, `R`-related to Kraken's at `xmss_verify`'s entry.
    {σ : XState}
    (hR : R Enc.enc (fun _ => {})
      ⟨initState, label NativeRustcX64.Xmss.XmssVerify.entryLabel⟩ σ) :
    ∃ n σ' s', runN n σ = some σ' ∧
      (s'.pc = retAddr ∧
        NativeRustcX64.rspOf s'.data = NativeRustcX64.rspOf initState + 8#64 ∧
        reg s'.data .rax =
          (if LeanXmss.verifyWithKeccak ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
        SameOutside initState.dmem s'.data.dmem
          (InRange (stackBottomAddr initState xmssStackSize) xmssStackSize) ∧
        CalleeSavedAndMemKept initState s'.data ∧
        s'.data.zmms = initState.zmms ∧
        s'.data.df = initState.df) ∧
      R Enc.enc (fun _ => {}) s' σ' ∧
      Frame ⟨initState, label NativeRustcX64.Xmss.XmssVerify.entryLabel⟩ σ σ' ∧
      SameDom ⟨initState, label NativeRustcX64.Xmss.XmssVerify.entryLabel⟩ s' :=
  headline_990_ret (Q := fun d =>
      reg d .rax = (if LeanXmss.verifyWithKeccak ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
      SameOutside initState.dmem d.dmem
        (InRange (stackBottomAddr initState xmssStackSize) xmssStackSize) ∧
      CalleeSavedAndMemKept initState d ∧ d.zmms = initState.zmms ∧ d.df = initState.df)
    verifyHost_progIn verify_encodable stack_verifyHost hm
    (rsp_mem_of_stackOk hStackOk) hr hR
    (NativeRustcX64.XmssVerifier.verify_correct xmssVerify_placed memcpy_placed memset_placed
      keccakF_placed update_placed finalize_placed pkBytes msgBytes sigBytes initState retAddr
      hStackOk hRetAddr hRoundConsts hPkBuf hMsgBuf hSigBuf hGotSlots)

/-- `verify_refines` read off the model's state: RIP is the return address, RAX is leanXMSS's
verdict, RSP is 8 above the entry RSP, the callee-saved registers keep their entry values, and the
model's byte at every mapped address outside the `xmssStackSize` bytes below the entry RSP is
unchanged. Unmapped addresses, the other registers and the flags are not stated here; they are in
`verify_refines` (`Frame`, `SameDom`). -/
theorem verify_model [SailChoice]
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize) (initState : MachineData) (retAddr : Int64)
    (hStackOk : StackOk initState xmssStackSize)
    (hRetAddr : BytesAt initState.dmem (NativeRustcX64.rspOf initState)
      (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (hRoundConsts : ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes
      initState (xmssStackSize + retAddrSize))
    (hPkBuf : ReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList
      initState (xmssStackSize + retAddrSize))
    (hMsgBuf : ReadOnlyBuf initState.dmem (reg initState .rsi) msgBytes.toList
      initState (xmssStackSize + retAddrSize))
    (hSigBuf : ReadOnlyBuf initState.dmem (reg initState .rdx) sigBytes.toList
      initState (xmssStackSize + retAddrSize))
    (hGotSlots : GotSlotsOk initState xmssStackSize ["memcpy", "memset"])
    (hm : DomMargin initState.dmem) (hr : Canonical retAddr.toBitVec) {σ : XState}
    (hR : R Enc.enc (fun _ => {})
      ⟨initState, label NativeRustcX64.Xmss.XmssVerify.entryLabel⟩ σ) :
    ∃ n σ', runN n σ = some σ' ∧
      σ'.regs.get? .rip = some retAddr.toBitVec ∧
      gprGet? σ'.regs .rax =
        some (if LeanXmss.verifyWithKeccak ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
      gprGet? σ'.regs .rsp = some (NativeRustcX64.rspOf initState + 8#64) ∧
      (∀ r, calleeSaved r = true → gprGet? σ'.regs r = gprGet? σ.regs r) ∧
      (∀ a ∈ initState.dmem,
        ¬ InRange (stackBottomAddr initState xmssStackSize) xmssStackSize a →
          σ'.mem[memKey a]? = σ.mem[memKey a]?) := by
  obtain ⟨n, σ', s', hrun, ⟨hpc, hsp, hrax, hsame, ⟨hsaved, -⟩, -, -⟩, hR', -, -⟩ :=
    verify_refines pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr hRoundConsts
      hPkBuf hMsgBuf hSigBuf hGotSlots hm hr hR
  refine ⟨n, σ', hrun, ?_, ?_, ?_, fun r hr => ?_, fun a ha hout => ?_⟩
  · rw [hR'.pc.1, hpc]
  · rw [hR'.regs.1 .rax]
    exact congrArg some hrax
  · rw [hR'.regs.1 .rsp]
    exact congrArg some hsp
  · rw [hR'.regs.1 r, hR.regs.1 r]
    exact congrArg some (hsaved r hr)
  · obtain ⟨v, hv⟩ :=
      Option.isSome_iff_exists.mp (Std.ExtHashMap.mem_iff_isSome_getElem?.mp ha)
    have hv' : s'.data.dmem[a]? = some v := by
      have := hsame a hout
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?] at this
      rw [this, hv]
    rw [(hR'.dmem a v hv').2, (hR.dmem a v hv).2]

end

end KrakenCompose
