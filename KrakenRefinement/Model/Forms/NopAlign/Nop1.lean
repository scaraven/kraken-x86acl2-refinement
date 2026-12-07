import KrakenRefinement.Model.Forms.NopAlign.Step
import KrakenRefinement.Model.Forms.NopAlign.Prefix
import KrakenRefinement.Encoder.Nops

/-!
# B6 `NopAlign`, model side: one step of every NOP `Enc.nop1 n`, `1 ≤ n ≤ 11`

`nop1_step`: with the bytes of `Enc.nop1 n` at `pc` (and `pc .. pc + n` canonical), one model
step only moves `rip` to `pc + n`. The memory forms of `0F 1F` address `[rax]`,
`[rax + 0]`, `[rax + rax*1 + 0]` (8- or 32-bit displacement); the model reads `rax` and the
displacement bytes for the effective address, so `rax` must be present in the register file.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model.NopAlign

variable [SailChoice]

/-! ## Effective addresses of the five ModRM/SIB shapes -/

section EA
variable {σ : XState} {v : BitVec 64} (hrax : gprGet? σ.regs .rax = some v)
include hrax

theorem ea00 (x : BitVec 64) : ∃ a, (x86_effective_addr .Mode_64bit false (x.setWidth 48) 0#8
    (_get_modr_m_r_m 0x00#8) (_get_modr_m_mod 0x00#8) 0#8 0#3).run σ = .ok (a, ((0 : Nat) : Int)) σ :=
  ⟨_, effaddr_disp0_run x 0#8 0#3 (by decide) (by decide) 0#8 hrax⟩

theorem ea40 (h : UserMode64 σ) {r : BitVec 64} (hrip : σ.regs.get? .rip = some r) {x : BitVec 64}
    (hx : Canonical x) (hd : σ.mem[memKey x]? = some 0#8) :
    ∃ a, (x86_effective_addr .Mode_64bit false (x.setWidth 48) 0#8
      (_get_modr_m_r_m 0x40#8) (_get_modr_m_mod 0x40#8) 0#8 0#3).run σ =
        .ok (a, ((1 : Nat) : Int)) σ :=
  ⟨_, effaddr_disp8_run h hrip hx hd 0#8 0#3 (by decide) 0#8 hrax⟩

theorem ea44 (h : UserMode64 σ) {r : BitVec 64} (hrip : σ.regs.get? .rip = some r) {x : BitVec 64}
    (hx : Canonical x) (hd : σ.mem[memKey x]? = some 0#8) :
    ∃ a, (x86_effective_addr .Mode_64bit false (x.setWidth 48) 0#8
      (_get_modr_m_r_m 0x44#8) (_get_modr_m_mod 0x44#8) 0#8 0#3).run σ =
        .ok (a, ((1 : Nat) : Int)) σ :=
  ⟨_, effaddr_sib_disp8_run h hrip hx hd 0#8 0#8 hrax (.inr ⟨by decide, hrax⟩)⟩

theorem ea80 (h : UserMode64 σ) {r : BitVec 64} (hrip : σ.regs.get? .rip = some r) {x : BitVec 64}
    (hx : ∀ k ≤ 3, Canonical (x + BitVec.ofNat 64 k))
    (hd : ∀ k < 4, σ.mem[memKey (x + BitVec.ofNat 64 k)]? = some 0#8) :
    ∃ a, (x86_effective_addr .Mode_64bit false (x.setWidth 48) 0#8
      (_get_modr_m_r_m 0x80#8) (_get_modr_m_mod 0x80#8) 0#8 0#3).run σ =
        .ok (a, ((4 : Nat) : Int)) σ :=
  ⟨_, effaddr_disp32_run h hrip hx (fun _ => 0#8) hd 0#8 0#3 (by decide) 0#8 hrax⟩

theorem ea84 (h : UserMode64 σ) {r : BitVec 64} (hrip : σ.regs.get? .rip = some r) {x : BitVec 64}
    (hx : ∀ k ≤ 3, Canonical (x + BitVec.ofNat 64 k))
    (hd : ∀ k < 4, σ.mem[memKey (x + BitVec.ofNat 64 k)]? = some 0#8) :
    ∃ a, (x86_effective_addr .Mode_64bit false (x.setWidth 48) 0#8
      (_get_modr_m_r_m 0x84#8) (_get_modr_m_mod 0x84#8) 0#8 0#3).run σ =
        .ok (a, ((4 : Nat) : Int)) σ :=
  ⟨_, effaddr_sib_disp32_run h hrip hx (fun _ => 0#8) hd 0#8 0#8 hrax (.inr ⟨by decide, hrax⟩)⟩

end EA

/-! ## The NOP bytes in model memory -/

/-- The bytes of `Enc.nop1 n` at `pc`, as the model reads them. -/
def NopBytes (σ : XState) (pc : BitVec 64) (n : Nat) : Prop :=
  ∀ j < n, σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some ((Enc.nop1 n)[j]?.getD 0).toBitVec

theorem NopBytes.at {σ : XState} {pc : BitVec 64} {n : Nat} (hb : NopBytes σ pc n) (j : Nat)
    (hj : j < n) {b : BitVec 8} (hv : ((Enc.nop1 n)[j]?.getD 0).toBitVec = b) :
    σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some b := hv ▸ hb j hj

theorem NopBytes.at0 {σ : XState} {pc : BitVec 64} {n : Nat} (hb : NopBytes σ pc n) (hn : 0 < n)
    {b : BitVec 8} (hv : ((Enc.nop1 n)[0]?.getD 0).toBitVec = b) : σ.mem[memKey pc]? = some b := by
  have := hb.at 0 hn hv
  rwa [show pc + BitVec.ofNat 64 0 = pc from BitVec.add_zero pc] at this

/-- Four zero displacement bytes at `pc + T`. -/
theorem NopBytes.disp32 {σ : XState} {pc : BitVec 64} {n : Nat} (hb : NopBytes σ pc n) (T : Nat)
    (hT : T + 4 ≤ n) (hz : ∀ k < 4, ((Enc.nop1 n)[T + k]?.getD 0).toBitVec = 0#8) :
    ∀ k < 4, σ.mem[memKey (pc + BitVec.ofNat 64 T + BitVec.ofNat 64 k)]? = some 0#8 := by
  intro k hk
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hb.at _ (by omega) (hz k hk)

omit [SailChoice] in
theorem canonical_disp32 {pc : BitVec 64} {n : Nat} (hc : ∀ k ≤ n, Canonical (pc + BitVec.ofNat 64 k))
    (T : Nat) (hT : T + 3 ≤ n) : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 T + BitVec.ofNat 64 k) := by
  intro k hk
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hc _ (by omega)

/-! ## One step per NOP length -/

section Step
variable {σ : XState} (h : UserMode64 σ) {pc : BitVec 64} (hrip : σ.regs.get? .rip = some pc)
  {v : BitVec 64} (hrax : gprGet? σ.regs .rax = some v)
include h hrip

/-- The model step of a NOP of length `n`. -/
abbrev NopStep (σ : XState) (pc : BitVec 64) (n : Nat) : Prop :=
  (x86_fetch_decode_execute ()).run σ = .ok () { σ with regs := σ.regs.insert .rip (pc + BitVec.ofNat 64 n) }

theorem nop1_step_1 (hc : ∀ k ≤ 1, Canonical (pc + BitVec.ofNat 64 k)) (hb : NopBytes σ pc 1) :
    NopStep σ pc 1 := by
  unfold NopStep
  rw [fde_plain_run (op := 0x90#8) h hrip hc (hb.at0 (by decide) (by decide)) (by decide)
    (by decide) (by decide) (by decide) (by decide)]
  exact nop90_exec_run h _ (hc 1 (by omega)) (pfOf_lck _ _)

theorem nop1_step_2 (hc : ∀ k ≤ 2, Canonical (pc + BitVec.ofNat 64 k)) (hb : NopBytes σ pc 2) :
    NopStep σ pc 2 := by
  unfold NopStep
  rw [fde_legacy_plain_run (op := 0x90#8) h hrip 1 (by decide) hc
    (pre1_run (op := 0x90#8) h hrip (fun k hk => hc k (by omega)) (hb.at0 (by decide) (by decide))
      (hb.at 1 (by decide) (by decide)) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact nop90_exec_run h _ (hc 2 (by omega)) (by decide)

include hrax

theorem nop1_step_3 (hc : ∀ k ≤ 3, Canonical (pc + BitVec.ofNat 64 k)) (hb : NopBytes σ pc 3) :
    NopStep σ pc 3 := by
  unfold NopStep
  rw [fde_plain_run (op := 0x0F#8) h hrip (fun k hk => hc k (by omega))
    (hb.at0 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide),
    dispatch_0F]
  obtain ⟨a, hea⟩ := ea00 hrax (pc + BitVec.ofNat 64 (1 + 2))
  exact nop0F1F_exec_run h hrip 1 0 (by decide) (by decide) hc (hb.at 1 (by decide) (by decide))
    (hb.at 2 (by decide) (by decide)) (pfOf_lck _ _) (pfOf_adr _ _) (by decide) (by decide)
    (by decide) hea

theorem nop1_step_4 (hc : ∀ k ≤ 4, Canonical (pc + BitVec.ofNat 64 k)) (hb : NopBytes σ pc 4) :
    NopStep σ pc 4 := by
  unfold NopStep
  rw [fde_plain_run (op := 0x0F#8) h hrip (fun k hk => hc k (by omega))
    (hb.at0 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide),
    dispatch_0F]
  obtain ⟨a, hea⟩ := ea40 hrax h hrip (hc (1 + 2) (by omega)) (hb.at 3 (by decide) (by decide))
  exact nop0F1F_exec_run h hrip 1 1 (by decide) (by decide) hc (hb.at 1 (by decide) (by decide))
    (hb.at 2 (by decide) (by decide)) (pfOf_lck _ _) (pfOf_adr _ _) (by decide) (by decide)
    (by decide) hea

theorem nop1_step_5 (hc : ∀ k ≤ 5, Canonical (pc + BitVec.ofNat 64 k)) (hb : NopBytes σ pc 5) :
    NopStep σ pc 5 := by
  unfold NopStep
  rw [fde_plain_run (op := 0x0F#8) h hrip (fun k hk => hc k (by omega))
    (hb.at0 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide),
    dispatch_0F]
  obtain ⟨a, hea⟩ := ea44 hrax h hrip (hc (1 + 3) (by omega)) (hb.at 4 (by decide) (by decide))
  exact nop0F1F_sib_exec_run h hrip 1 1 (by decide) (by decide) hc
    (hb.at 1 (by decide) (by decide)) (hb.at 2 (by decide) (by decide))
    (hb.at 3 (by decide) (by decide)) (pfOf_lck _ _) (pfOf_adr _ _) (by decide) (by decide)
    (by decide) hea

theorem nop1_step_6 (hc : ∀ k ≤ 6, Canonical (pc + BitVec.ofNat 64 k)) (hb : NopBytes σ pc 6) :
    NopStep σ pc 6 := by
  unfold NopStep
  rw [fde_legacy_plain_run (op := 0x0F#8) h hrip 1 (by decide) (fun k hk => hc k (by omega))
    (pre1_run (op := 0x0F#8) h hrip (fun k hk => hc k (by omega)) (hb.at0 (by decide) (by decide))
      (hb.at 1 (by decide) (by decide)) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), dispatch_0F]
  obtain ⟨a, hea⟩ := ea44 hrax h hrip (hc (2 + 3) (by omega)) (hb.at 5 (by decide) (by decide))
  exact nop0F1F_sib_exec_run h hrip 2 1 (by decide) (by decide) hc
    (hb.at 2 (by decide) (by decide)) (hb.at 3 (by decide) (by decide))
    (hb.at 4 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    (by decide) hea

theorem nop1_step_7 (hc : ∀ k ≤ 7, Canonical (pc + BitVec.ofNat 64 k)) (hb : NopBytes σ pc 7) :
    NopStep σ pc 7 := by
  unfold NopStep
  rw [fde_plain_run (op := 0x0F#8) h hrip (fun k hk => hc k (by omega))
    (hb.at0 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide),
    dispatch_0F]
  obtain ⟨a, hea⟩ := ea80 hrax h hrip (canonical_disp32 hc (1 + 2) (by omega))
    (hb.disp32 (1 + 2) (by omega) (by decide))
  exact nop0F1F_exec_run h hrip 1 4 (by decide) (by decide) hc (hb.at 1 (by decide) (by decide))
    (hb.at 2 (by decide) (by decide)) (pfOf_lck _ _) (pfOf_adr _ _) (by decide) (by decide)
    (by decide) hea

theorem nop1_step_8 (hc : ∀ k ≤ 8, Canonical (pc + BitVec.ofNat 64 k)) (hb : NopBytes σ pc 8) :
    NopStep σ pc 8 := by
  unfold NopStep
  rw [fde_plain_run (op := 0x0F#8) h hrip (fun k hk => hc k (by omega))
    (hb.at0 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide),
    dispatch_0F]
  obtain ⟨a, hea⟩ := ea84 hrax h hrip (canonical_disp32 hc (1 + 3) (by omega))
    (hb.disp32 (1 + 3) (by omega) (by decide))
  exact nop0F1F_sib_exec_run h hrip 1 4 (by decide) (by decide) hc
    (hb.at 1 (by decide) (by decide)) (hb.at 2 (by decide) (by decide))
    (hb.at 3 (by decide) (by decide)) (pfOf_lck _ _) (pfOf_adr _ _) (by decide) (by decide)
    (by decide) hea

theorem nop1_step_9 (hc : ∀ k ≤ 9, Canonical (pc + BitVec.ofNat 64 k)) (hb : NopBytes σ pc 9) :
    NopStep σ pc 9 := by
  unfold NopStep
  rw [fde_legacy_plain_run (op := 0x0F#8) h hrip 1 (by decide) (fun k hk => hc k (by omega))
    (pre1_run (op := 0x0F#8) h hrip (fun k hk => hc k (by omega)) (hb.at0 (by decide) (by decide))
      (hb.at 1 (by decide) (by decide)) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), dispatch_0F]
  obtain ⟨a, hea⟩ := ea84 hrax h hrip (canonical_disp32 hc (2 + 3) (by omega))
    (hb.disp32 (2 + 3) (by omega) (by decide))
  exact nop0F1F_sib_exec_run h hrip 2 4 (by decide) (by decide) hc
    (hb.at 2 (by decide) (by decide)) (hb.at 3 (by decide) (by decide))
    (hb.at 4 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    (by decide) hea

theorem nop1_step_10 (hc : ∀ k ≤ 10, Canonical (pc + BitVec.ofNat 64 k))
    (hb : NopBytes σ pc 10) : NopStep σ pc 10 := by
  unfold NopStep
  rw [fde_legacy_plain_run (op := 0x0F#8) h hrip 2 (by decide) (fun k hk => hc k (by omega))
    (pre2_run (op := 0x0F#8) h hrip (fun k hk => hc k (by omega)) (hb.at0 (by decide) (by decide))
      (hb.at 1 (by decide) (by decide)) (hb.at 2 (by decide) (by decide)) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), dispatch_0F]
  obtain ⟨a, hea⟩ := ea84 hrax h hrip (canonical_disp32 hc (3 + 3) (by omega))
    (hb.disp32 (3 + 3) (by omega) (by decide))
  exact nop0F1F_sib_exec_run h hrip 3 4 (by decide) (by decide) hc
    (hb.at 3 (by decide) (by decide)) (hb.at 4 (by decide) (by decide))
    (hb.at 5 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    (by decide) hea

theorem nop1_step_11 (hc : ∀ k ≤ 11, Canonical (pc + BitVec.ofNat 64 k))
    (hb : NopBytes σ pc 11) : NopStep σ pc 11 := by
  unfold NopStep
  rw [fde_legacy_plain_run (op := 0x0F#8) h hrip 3 (by decide) (fun k hk => hc k (by omega))
    (pre3_run (op := 0x0F#8) h hrip (fun k hk => hc k (by omega)) (hb.at0 (by decide) (by decide))
      (hb.at 1 (by decide) (by decide)) (hb.at 2 (by decide) (by decide))
      (hb.at 3 (by decide) (by decide)) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), dispatch_0F]
  obtain ⟨a, hea⟩ := ea84 hrax h hrip (canonical_disp32 hc (4 + 3) (by omega))
    (hb.disp32 (4 + 3) (by omega) (by decide))
  exact nop0F1F_sib_exec_run h hrip 4 4 (by decide) (by decide) hc
    (hb.at 4 (by decide) (by decide)) (hb.at 5 (by decide) (by decide))
    (hb.at 6 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    (by decide) hea

/-- **One NOP**: the model step of `Enc.nop1 n` for every length `1 ≤ n ≤ 11`. -/
theorem nop1_step {n : Nat} (hn1 : 1 ≤ n) (hn : n ≤ 11)
    (hc : ∀ k ≤ n, Canonical (pc + BitVec.ofNat 64 k)) (hb : NopBytes σ pc n) :
    NopStep σ pc n := by
  match n, hn1, hn with
  | 1, _, _ => exact nop1_step_1 h hrip hc hb
  | 2, _, _ => exact nop1_step_2 h hrip hc hb
  | 3, _, _ => exact nop1_step_3 h hrip hrax hc hb
  | 4, _, _ => exact nop1_step_4 h hrip hrax hc hb
  | 5, _, _ => exact nop1_step_5 h hrip hrax hc hb
  | 6, _, _ => exact nop1_step_6 h hrip hrax hc hb
  | 7, _, _ => exact nop1_step_7 h hrip hrax hc hb
  | 8, _, _ => exact nop1_step_8 h hrip hrax hc hb
  | 9, _, _ => exact nop1_step_9 h hrip hrax hc hb
  | 10, _, _ => exact nop1_step_10 h hrip hrax hc hb
  | 11, _, _ => exact nop1_step_11 h hrip hrax hc hb

end Step

end KrakenRefinement.Model.NopAlign
