import Kraken.X64.OmniSemantics
import Kraken.X64.WP.Host
import Out.Step

/-!
# Vocabulary of the refinement statement (DESIGN.md §2.1, §3.1, §3.3)

Kraken (`scaraven/kraken@f714b538`: upstream main 5b3a3cbd plus PR #274) is the spec under
test; the regenerated x86isa model (`vendor/x86isa`, generic over `Out.SailChoice`) is the
reference. This file defines the
relation `R` between a Kraken `MachineState` and a model `SequentialState`, the frame condition,
and the provisional strengthening `step1C` of Kraken's `step1`.

The statement is not frozen: it rests on these provisional choices (the defaults of DESIGN.md
§8; D-A and D-D await a user decision), each marked `PROVISIONAL` below:
* D-A (a): `step1C` adds `CanonSucc` (canonical pc and rsp in every successor).
* D-E: `Frame` adopted.
* D-F: `UserMode64` pins the literal `userInitVal` at CPL 3.
* D-D (2): the statements are parametric in an instruction set `S` (see `Main.lean`).

The encoder is an `Encoder` parameter of the statements; the headline (`Headline.lean`)
instantiates it with the concrete encoder `Enc.enc` (`Encoder/Core.lean`, §4.3), whose bytes the
step-simulation proofs check against the model.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open Kraken (Labels label? gotSlot? label! gotSlot!)

namespace KrakenRefinement

/-! ## The model side -/

section Model
variable [SailChoice]

/-- A state of the x86isa model, for the ambient choice source. -/
abbrev XState := SequentialState RegisterType SailChoice.src

/-- One successful x86isa step. It calls `x86_fetch_decode_execute` directly, never
`x86_run_halt`, because only the latter catches exceptions (vendor `Out/Main.lean:107`). -/
def xstep (σ : XState) : Option XState :=
  match (Out.Functions.x86_fetch_decode_execute ()).run σ with
  | .ok () σ' => some σ'
  | .error _ _ => none

/-- `n` successful model steps. -/
def runN : Nat → XState → Option XState
  | 0, σ => some σ
  | n + 1, σ => (xstep σ).bind (runN n)

end Model

/-! ## Addresses -/

/-- App-view memory key of a linear address: its low 48 bits (`Prelude.lean:1057-1106`). -/
def memKey (a : BitVec 64) : Nat := a.toNat % 2 ^ 48

/-- A canonical 64-bit address: bits 63..47 are all equal. -/
def Canonical (a : BitVec 64) : Prop := (a.setWidth 48).signExtend 64 = a

instance : DecidablePred Canonical := fun _ => inferInstanceAs (Decidable (_ = _))

/-- Kraken's stack pointer. -/
def rspOf (d : MachineData) : BitVec 64 := d.regs.get64 .rsp

/-! ## The Kraken side: the strengthened step and the instruction-set hypothesis -/

/-- PROVISIONAL (D-A option (a)): the Kraken successor has a canonical pc and rsp. Kraken itself
never checks this (issue I-1), while x86isa faults or model-errors. -/
def CanonSucc (s' : MachineState) : Prop :=
  Canonical s'.pc.toBitVec ∧ Canonical (rspOf s'.data)

instance (s' : MachineState) : Decidable (CanonSucc s') := inferInstanceAs (Decidable (_ ∧ _))

/-- The two states have the same data-memory domain. -/
def SameDom (s s' : MachineState) : Prop := ∀ a, a ∈ s'.data.dmem ↔ a ∈ s.data.dmem

/-- `pop` into (a sub-register of) `rsp`. Excluded from every statement: the model checks the
intermediate `rsp + w`, which `CanonSucc` cannot see, so `step_sim` is false for this form
(review r2-E A-1; Kraken side `Witness.popRsp_step1C`, model side executed). -/
def PopToRsp : Instr → Prop
  | .regular _ _ (.pop (.reg r)) => r.base = .rsp
  | _ => False

/-- Every instruction of `p` is in `S` and is not an excluded form. -/
def ProgIn (S : Instr → Prop) (p : Program) : Prop :=
  ∀ (k : Nat) (i : Instr), p[k]? = some (.instr i : Directive) → S i ∧ ¬ PopToRsp i

section HostSection
variable [Host]

/-- PROVISIONAL (D-A (a)): Kraken's step under `Host`, strengthened by `CanonSucc`. -/
def step1C (s : MachineState) (Q : MachineState → Prop) : Prop :=
  step1 Host.exe Host.gotSlot s (fun s' => Q s' ∧ CanonSucc s')

end HostSection

/-! ## The encoder interface -/

/-- What the encoder may look at for directive `k`. `size` is checked, never used to pick a
form. Labels and GOT slots come from the `Labels` instance that `Host` fixes. -/
structure EncCtx (Hint : Type) where
  addr : Int64
  size : Nat
  hint : Hint

/-- The encoder interface (DESIGN §4.3). The statements are parametric in it; the headline uses
the concrete `Enc.enc`. `Hint` selects among equivalent encodings (LLVM MC's choices). -/
structure Encoder where
  Hint : Type
  encode : Labels → EncCtx Hint → Instr → Option (List UInt8)

section Code
variable [Host] (E : Encoder) (hints : Nat → E.Hint)

/-- The encoder context of directive `k`. -/
def ctxAt (k : Nat) : EncCtx E.Hint :=
  ⟨Host.addrOf k, Host.layout.instrSize k, hints k⟩

/-- The bytes of directive `k`: its encoding if it is an instruction, otherwise none. -/
def codeBytes (k : Nat) : List UInt8 :=
  match Host.prog[k]? with
  | some (.instr i : Directive) => (E.encode inferInstance (ctxAt E hints k) i).getD []
  | _ => []

/-- Address of byte `j` of directive `k` (wrapping, as Kraken's `addrOf`). -/
def byteAddr (k j : Nat) : BitVec 64 := (Host.addrOf k + .ofNat j).toBitVec

/-- Every address from the first byte of an instruction to one past its last is canonical. -/
def CodeFits : Prop :=
  ∀ (k : Nat) (i : Instr), Host.prog[k]? = some (.instr i : Directive) →
    ∀ j ≤ Host.layout.instrSize k, Canonical (byteAddr k j)

/-- Every instruction encodes, to exactly its layout size, and the code fits in canonical space. -/
def Encodable : Prop :=
  (∀ (k : Nat) (i : Instr), Host.prog[k]? = some (.instr i : Directive) →
    ∃ bs, E.encode inferInstance (ctxAt E hints k) i = some bs ∧
      bs.length = Host.layout.instrSize k) ∧
  CodeFits

/-- Code bytes never collide: two instruction bytes at one address agree (review r2-E E-5;
needed by `R_total` only). -/
def CodeConsistent : Prop :=
  ∀ k j k' j', j < (codeBytes E hints k).length → j' < (codeBytes E hints k').length →
    byteAddr k j = byteAddr k' j' → (codeBytes E hints k)[j]? = (codeBytes E hints k')[j']?

/-- Code bytes are outside the data memory (accepted choice 2: no self-modifying code). -/
def CodeDisjoint (m : DataMem) : Prop :=
  ∀ k j, j < (codeBytes E hints k).length → byteAddr k j ∉ m

end Code

/-! ## Registers -/

/-- The model register that holds Kraken's GPR `r`. -/
def gpr : Reg64 → Register
  | .rax => .rax | .rbx => .rbx | .rcx => .rcx | .rdx => .rdx
  | .rsi => .rsi | .rdi => .rdi | .rsp => .rsp | .rbp => .rbp
  | .r8 => .r8 | .r9 => .r9 | .r10 => .r10 | .r11 => .r11
  | .r12 => .r12 | .r13 => .r13 | .r14 => .r14 | .r15 => .r15

/-- GPR `r` of a model register file, at its type `BitVec 64`. Stated per constructor because
`RegisterType (gpr r)` does not reduce for a variable `r` (review r2-E E-6). -/
def gprGet? (m : Std.ExtDHashMap Register RegisterType) : Reg64 → Option (BitVec 64)
  | .rax => m.get? .rax | .rbx => m.get? .rbx | .rcx => m.get? .rcx | .rdx => m.get? .rdx
  | .rsi => m.get? .rsi | .rdi => m.get? .rdi | .rsp => m.get? .rsp | .rbp => m.get? .rbp
  | .r8 => m.get? .r8 | .r9 => m.get? .r9 | .r10 => m.get? .r10 | .r11 => m.get? .r11
  | .r12 => m.get? .r12 | .r13 => m.get? .r13 | .r14 => m.get? .r14 | .r15 => m.get? .r15

/-- Kraken's 32 vector registers as the model's `zmms` vector (index i = `zmm i`). -/
def zmmVec (z : RegZmms) : Vector (BitVec 512) 32 :=
  #v[z.zmm0, z.zmm1, z.zmm2, z.zmm3, z.zmm4, z.zmm5, z.zmm6, z.zmm7,
     z.zmm8, z.zmm9, z.zmm10, z.zmm11, z.zmm12, z.zmm13, z.zmm14, z.zmm15,
     z.zmm16, z.zmm17, z.zmm18, z.zmm19, z.zmm20, z.zmm21, z.zmm22, z.zmm23,
     z.zmm24, z.zmm25, z.zmm26, z.zmm27, z.zmm28, z.zmm29, z.zmm30, z.zmm31]

/-- The registers `R` tracks. Everything else is pinned by `UserMode64` or kept by `Frame`. -/
def tracked : Register → Bool
  | .rax | .rbx | .rcx | .rdx | .rsi | .rdi | .rsp | .rbp | .r8 | .r9 | .r10 | .r11
  | .r12 | .r13 | .r14 | .r15 | .rip | .rflags | .zmms => true
  | _ => false

/-- The registers `R` tracks, as a predicate. -/
abbrev Tracked (r : Register) : Prop := tracked r = true

/-- The rflags bits `R` tracks: 0, 2, 4, 6, 7, 10, 11 (CF PF AF ZF SF DF OF). -/
def flagMask : BitVec 32 := 0x0000_0CD5

/-! ## The initial control state (PROVISIONAL, D-F) -/

/-- CS attributes: readable code (r, type msb), S, DPL 3, present, L = 1 (64-bit), D = 0. Built
with the model's own field updaters. -/
def csAttr : BitVec 16 :=
  open Out.Functions in
  _update_code_segment_descriptor_attributesbits_l
    (_update_code_segment_descriptor_attributesbits_p
      (_update_code_segment_descriptor_attributesbits_dpl
        (_update_code_segment_descriptor_attributesbits_s
          (_update_code_segment_descriptor_attributesbits_msb_of_type
            (_update_code_segment_descriptor_attributesbits_r 0 1#1) 1#1) 1#1) 3#2) 1#1) 1#1

/-- PROVISIONAL (D-F, DESIGN §3.3): the literal register file of a 64-bit user process. Values
of tracked registers are irrelevant to `UserMode64` (they are placeholders for witnesses). -/
def userInitVal : (r : Register) → RegisterType r
  | .haltAddrReg => 0
  | .ssr_hidden_attrs => #v[0, 0]
  | .ssr_hidden_limits => #v[0, 0]
  | .ssr_hidden_bases => #v[0, 0]
  | .ssr_visibles => #v[0, 0]
  | .strs => #v[0, 0]
  | .zmms => Vector.replicate 32 0
  | .seg_hidden_limits => #v[0, 0, 0, 0, 0, 0]
  | .seg_hidden_bases => #v[0, 0, 0, 0, 0, 0]
  | .seg_hidden_attrs => #v[0, csAttr, 0, 0, 0, 0]
  | .r15 => 0 | .r14 => 0 | .r13 => 0 | .r12 => 0 | .r11 => 0 | .r10 => 0 | .r9 => 0
  | .r8 => 0 | .rbp => 0 | .rsp => 0 | .rdi => 0 | .rsi => 0 | .rdx => 0 | .rcx => 0
  | .rbx => 0 | .rax => 0
  -- EFER = SCE | LME | LMA | NXE
  | .msrs => #v[0xD01, 0, 0, 0, 0, 0, 0]
  -- ES CS SS DS FS GS; CS RPL = 3, so CPL 3
  | .seg_visibles => #v[0, 0x33, 0x2B, 0, 0, 0]
  | .rflags => 0x202
  -- CR0 = PE MP ET NE WP AM PG; CR4 = PAE OSFXSR OSXMMEXCPT OSXSAVE; ctrs[16] = XCR0 = 0x2E7
  -- (x87 SSE AVX opmask ZMM_Hi256 Hi16_ZMM PKRU: `xgetbv` on the reference host, DESIGN §3.3)
  | .ctrs => #v[0x8005_0033, 0, 0, 0, 0x4_0620, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x2E7]
  | .fault_reg => false
  | .ms_reg => false
  | .log_register_writes => false
  | .handle_exceptions => false
  | .enable_peripherals => false
  | .inhibit_interrupts_one_instruction => false
  | .implicit_supervisor_access => false
  | .marking_view => false
  | .app_view => true
  | .rip => 0

/-- The registers pinned exactly to `userInitVal`. `msrs` (all but EFER) and the FS/GS bases are
free (DESIGN §3.4). -/
def Pinned (r : Register) : Prop := ¬ Tracked r ∧ r ≠ .msrs ∧ r ≠ .seg_hidden_bases

section State
variable [SailChoice]

/-- PROVISIONAL (D-F): 64-bit user mode, app view. Every register is present: tracked ones by
`R`, the rest here. -/
def UserMode64 (σ : XState) : Prop :=
  (∀ r, Pinned r → σ.regs.get? r = some (userInitVal r)) ∧
  (∃ m : Vector (BitVec 64) 7, σ.regs.get? .msrs = some m ∧ m[0] = 0xD01) ∧
  (∃ b : Vector (BitVec 64) 6, σ.regs.get? .seg_hidden_bases = some b ∧
    b[0] = 0 ∧ b[1] = 0 ∧ b[2] = 0 ∧ b[3] = 0) ∧
  (∃ f : BitVec 32, σ.regs.get? .rflags = some f ∧ f[1] = true ∧ f[8] = false ∧ f[18] = false)

/-! ## The relation, clause by clause -/

/-- The 16 GPRs and the 32 vector registers agree. -/
def RegsAgree (d : MachineData) (σ : XState) : Prop :=
  (∀ r, gprGet? σ.regs r = some (d.regs.get64 r)) ∧ σ.regs.get? .zmms = some (zmmVec d.zmms)

/-- rflags bits 0, 2, 4, 6, 7, 11 are Kraken's status flags; bit 10 is `df`. -/
def FlagsAgree (d : MachineData) (σ : XState) : Prop :=
  ∃ f : BitVec 32, σ.regs.get? .rflags = some f ∧
    f[0] = d.status.cf ∧ f[2] = d.status.pf ∧ f[4] = d.status.af ∧
    f[6] = d.status.zf ∧ f[7] = d.status.sf ∧ f[11] = d.status.of ∧ f[10] = d.df

/-- rip is Kraken's pc, and it is canonical. -/
def PcAgree (s : MachineState) (σ : XState) : Prop :=
  σ.regs.get? .rip = some s.pc.toBitVec ∧ Canonical s.pc.toBitVec

/-- Every data byte is at a canonical address and sits at its app-view key in the model. The
model may own more memory. -/
def MemAgree (m : DataMem) (xm : Std.ExtHashMap Nat (BitVec 8)) : Prop :=
  ∀ a v, m[a]? = some v → Canonical a ∧ xm[memKey a]? = some v.toBitVec

section Code
variable [Host] (E : Encoder) (hints : Nat → E.Hint)

/-- The model memory holds every instruction byte at its app-view key. -/
def CodeAt (σ : XState) : Prop :=
  ∀ k j (h : j < (codeBytes E hints k).length),
    σ.mem[memKey (byteAddr k j)]? = some ((codeBytes E hints k)[j]).toBitVec

/-- The refinement relation between a Kraken state and a model state. -/
structure R (s : MachineState) (σ : XState) : Prop where
  regs : RegsAgree s.data σ
  flags : FlagsAgree s.data σ
  pc : PcAgree s σ
  dmem : MemAgree s.data.dmem σ.mem
  code : CodeAt E hints σ
  disj : CodeDisjoint E hints s.data.dmem
  mode : UserMode64 σ

end Code

/-- PROVISIONAL (D-E): what a model run from `σ` to `σ'` may change, given the Kraken state `s`:
only memory at keys of `dmem`, the tracked registers, and the tracked rflags bits. -/
def Frame (s : MachineState) (σ σ' : XState) : Prop :=
  (∀ k, (∀ a ∈ s.data.dmem, k ≠ memKey a) → σ'.mem[k]? = σ.mem[k]?) ∧
  (∀ r, ¬ Tracked r → σ'.regs.get? r = σ.regs.get? r) ∧
  (∃ f f' : BitVec 32, σ.regs.get? .rflags = some f ∧ σ'.regs.get? .rflags = some f' ∧
    f &&& ~~~flagMask = f' &&& ~~~flagMask)

end State

end KrakenRefinement
