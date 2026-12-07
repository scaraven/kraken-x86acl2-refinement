import KrakenRefinement.Model.Forms.AddFlags
import KrakenRefinement.Model.Forms.Ret
import KrakenRefinement.Model.Forms.Call
import KrakenRefinement.Model.Forms.Jcc
import KrakenRefinement.Model.Forms.MovLoad
import KrakenRefinement.Model.Forms.MovLoadSib
import KrakenRefinement.Model.Forms.MovStore
import KrakenRefinement.Model.Forms.MovStoreSib
import KrakenRefinement.Model.Preserve

/-!
# Non-vacuity of the step lemmas

One instance per form family, on the literal user state `userState c` (all GPRs 0, rip 0,
rflags 0x202) with a small memory holding the instruction bytes at address 0 and, for loads,
eight data bytes at 8..15. Every hypothesis of the step lemma is discharged, so none of them is
contradictory. The second-to-last example derives `UserMode64` of a post-state; the last one
chains two `add rax, rax` steps on a symbolic user state, reading the first post-state's
registers through `gprGet?_insert_of_not_gpr`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Model.Witness

variable [SailChoice]

/-- A memory from a list of (key, byte) pairs. -/
def memOf (l : List (Nat × BitVec 8)) : Std.ExtHashMap Nat (BitVec 8) :=
  l.foldl (fun m p => m.insert p.1 p.2) ∅

/-- `userState c` with memory `l`. -/
def st (c : SailChoice.src.α) (l : List (Nat × BitVec 8)) : XState :=
  { userState c with mem := memOf l }

theorem um (c : SailChoice.src.α) (l : List (Nat × BitVec 8)) : UserMode64 (st c l) :=
  (userMode64_userState c).with_mem _

/-- Eight zero data bytes at keys 8..15. -/
def data : List (Nat × BitVec 8) :=
  [(8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0), (14, 0), (15, 0)]

set_option hygiene false in
/-- Closes membership, canonicity and memory goals on the witness states. -/
macro "wit" : tactic => `(tactic| first
  | decide
  | (intro k hk
     have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
     rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
       first | omega | decide |
         simp [st, memOf, data, memKey, userInitVal, Std.ExtHashMap.getElem?_insert,
           Std.ExtHashMap.getElem_insert])
  | simp [st, memOf, data, memKey, userInitVal, Std.ExtHashMap.getElem?_insert,
           Std.ExtHashMap.getElem_insert])

/-- `add rax, rax` = 48 01 C0. -/
example (c : SailChoice.src.α) :
    ∃ σ', (x86_fetch_decode_execute ()).run (st c [(0, 0x48), (1, 0x01), (2, 0xC0)]) = .ok () σ' :=
  ⟨_, add_rr_step_flags (um c _) (pc := 0) (get?_userInitRegs .rip) (by wit) (rex := 0x48#8)
    (modrm := 0xC0#8) (by wit) (by wit) (by wit) (by decide) (by decide) (by decide)
    (get?_userInitRegs .rflags) (get?_userInitRegs .rax) (get?_userInitRegs .rax)⟩

/-- `mov rax, [rax + 8]` = 48 8B 40 08. -/
example (c : SailChoice.src.α) : ∃ σ', (x86_fetch_decode_execute ()).run
    (st c ([(0, 0x48), (1, 0x8B), (2, 0x40), (3, 0x08)] ++ data)) = .ok () σ' :=
  ⟨_, mov_load_disp8_step (um c _) (pc := 0) (get?_userInitRegs .rip) (by wit) (rex := 0x48#8)
    (modrm := 0x40#8) (d := 0x08#8) (by wit) (by wit) (by wit) (by wit) (by decide) (by decide)
    (by decide) (by decide) (get?_userInitRegs .rax) (by wit) (fun _ => 0) (by wit)⟩

/-- `mov [rax + 8], rax` = 48 89 40 08. -/
example (c : SailChoice.src.α) : ∃ σ', (x86_fetch_decode_execute ()).run
    (st c [(0, 0x48), (1, 0x89), (2, 0x40), (3, 0x08)]) = .ok () σ' :=
  ⟨_, mov_store_disp8_step (um c _) (pc := 0) (get?_userInitRegs .rip) (by wit) (rex := 0x48#8)
    (modrm := 0x40#8) (d := 0x08#8) (by wit) (by wit) (by wit) (by wit) (by decide) (by decide)
    (by decide) (by decide) (get?_userInitRegs .rax) (by wit) (get?_userInitRegs .rax)⟩

/-- `mov rax, [rsp + 8]` = 48 8B 44 24 08 (SIB, no index). -/
example (c : SailChoice.src.α) : ∃ σ', (x86_fetch_decode_execute ()).run
    (st c ([(0, 0x48), (1, 0x8B), (2, 0x44), (3, 0x24), (4, 0x08)] ++ data)) = .ok () σ' :=
  ⟨_, mov_load_sib_disp8_step (um c _) (pc := 0) (get?_userInitRegs .rip) (by wit)
    (rex := 0x48#8) (modrm := 0x44#8) (sib := 0x24#8) (d := 0x08#8) (by wit) (by wit) (by wit)
    (by wit) (by wit) (by decide) (by decide) (by decide) (by decide) (get?_userInitRegs .rsp)
    (Or.inl ⟨by decide, rfl⟩) (by wit) (fun _ => 0) (by wit)⟩

/-- `mov [rsp + 8], rax` = 48 89 44 24 08 (SIB, no index). -/
example (c : SailChoice.src.α) : ∃ σ', (x86_fetch_decode_execute ()).run
    (st c [(0, 0x48), (1, 0x89), (2, 0x44), (3, 0x24), (4, 0x08)]) = .ok () σ' :=
  ⟨_, mov_store_sib_disp8_step (um c _) (pc := 0) (get?_userInitRegs .rip) (by wit)
    (rex := 0x48#8) (modrm := 0x44#8) (sib := 0x24#8) (d := 0x08#8) (by wit) (by wit) (by wit)
    (by wit) (by wit) (by decide) (by decide) (by decide) (by decide) (get?_userInitRegs .rsp)
    (Or.inl ⟨by decide, rfl⟩) (by wit) (get?_userInitRegs .rax)⟩

/-- `je +0` = 0F 84 00 00 00 00 (not taken: ZF = 0 in 0x202). -/
example (c : SailChoice.src.α) : ∃ σ', (x86_fetch_decode_execute ()).run
    (st c [(0, 0x0F), (1, 0x84), (2, 0), (3, 0), (4, 0), (5, 0)]) = .ok () σ' :=
  ⟨_, jcc_step_cc (um c _) (pc := 0) (get?_userInitRegs .rip) (by wit) (by wit) (op := 0x84#8)
    (by wit) (by decide) (by decide) (fun _ => 0) (by wit) (get?_userInitRegs .rflags)
    (fun _ => by decide)⟩

/-- `call +0` = E8 00 00 00 00 with rsp = 0 (pushes at 2^64 - 8, canonical). -/
example (c : SailChoice.src.α) : ∃ σ', (x86_fetch_decode_execute ()).run
    (st c [(0, 0xE8), (1, 0), (2, 0), (3, 0), (4, 0)]) = .ok () σ' :=
  ⟨_, call_step (um c _) (pc := 0) (get?_userInitRegs .rip) (by wit) (by wit) (fun _ => 0)
    (by wit) (by decide) (get?_userInitRegs .rsp) (by wit)⟩

/-- `ret` = C3 with rsp = 0 and a zero return address at 0..7. -/
example (c : SailChoice.src.α) : ∃ σ', (x86_fetch_decode_execute ()).run
    (st c [(0, 0xC3), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0)]) = .ok () σ' :=
  ⟨_, ret_step (um c _) (pc := 0) (get?_userInitRegs .rip) (by wit) (by wit)
    (get?_userInitRegs .rsp) (by wit) (fun k => if k = 0 then 0xC3 else 0) (by wit) (by decide)⟩

/-- Chaining: after `add rax, rax` the post-state is again in user mode. -/
example (c : SailChoice.src.α) : ∃ σ', (x86_fetch_decode_execute ()).run
    (st c [(0, 0x48), (1, 0x01), (2, 0xC0)]) = .ok () σ' ∧ UserMode64 σ' :=
  ⟨_, add_rr_step_flags (um c _) (pc := 0) (get?_userInitRegs .rip) (by wit) (rex := 0x48#8)
    (modrm := 0xC0#8) (by wit) (by wit) (by wit) (by decide) (by decide) (by decide)
    (get?_userInitRegs .rflags) (get?_userInitRegs .rax) (get?_userInitRegs .rax),
   userMode64_gpr_flags_rip (um c [(0, 0x48), (1, 0x01), (2,
       0xC0)]) (regOfIdx (reg_index (_get_modr_m_r_m 0xC0#8) 0x48#8 0#2))
    (userInitVal .rax + userInitVal .rax) (get?_userInitRegs .rflags)
    (addFlags_mask (userInitVal .rax) (userInitVal .rax) _).symm (0 + 3#64) rfl⟩

/-- Chaining on a symbolic state: two `add rax, rax` (48 01 C0) in a row. The second step's
hypotheses are read off the first step's explicit post-state. -/
example {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 6, Canonical (pc + BitVec.ofNat 64 k))
    (hb0 : σ.mem[memKey pc]? = some 0x48#8)
    (hb1 : σ.mem[memKey (pc + BitVec.ofNat 64 1)]? = some 0x01#8)
    (hb2 : σ.mem[memKey (pc + BitVec.ofNat 64 2)]? = some 0xC0#8)
    (hb3 : σ.mem[memKey (pc + BitVec.ofNat 64 3)]? = some 0x48#8)
    (hb4 : σ.mem[memKey (pc + BitVec.ofNat 64 3 + BitVec.ofNat 64 1)]? = some 0x01#8)
    (hb5 : σ.mem[memKey (pc + BitVec.ofNat 64 3 + BitVec.ofNat 64 2)]? = some 0xC0#8)
    {a : BitVec 64} {f : BitVec 32} (hf : σ.regs.get? .rflags = some f)
    (ha : gprGet? σ.regs .rax = some a) :
    ∃ σ1 σ2, (x86_fetch_decode_execute ()).run σ = .ok () σ1 ∧
      (x86_fetch_decode_execute ()).run σ1 = .ok () σ2 ∧ UserMode64 σ2 := by
  have s1 := add_rr_step_flags h hrip (fun k hk => hc k (by omega)) hb0 hb1 hb2 (by decide)
    (by decide) (by decide) hf (a := a) (b := a) ha ha
  generalize hσ1 : ({ σ with regs := ((gprSet σ.regs (regOfIdx (reg_index (_get_modr_m_r_m 0xC0#8)
    0x48#8 0#2)) (a + a)).insert .rflags (addFlags a a f)).insert .rip (pc + BitVec.ofNat 64 3) }
    : XState) = σ1 at s1
  have hr1 : σ1.regs = ((gprSet σ.regs .rax (a + a)).insert .rflags (addFlags a a f)).insert .rip
      (pc + BitVec.ofNat 64 3) := by subst hσ1; rfl
  have hm1 : σ1.mem = σ.mem := by subst hσ1; rfl
  have h1 : UserMode64 σ1 :=
    userMode64_gpr_flags_rip h .rax (a + a) hf (addFlags_mask a a f).symm _ hr1
  have hax : gprGet? σ1.regs .rax = some (a + a) := by
    rw [hr1, gprGet?_insert_of_not_gpr _ _ (fun q => by cases q <;> decide),
      gprGet?_insert_of_not_gpr _ _ (fun q => by cases q <;> decide), gprGet?_gprSet_self]
  have hrip1 : σ1.regs.get? .rip = some (pc + BitVec.ofNat 64 3) := by
    rw [hr1]; exact Std.ExtDHashMap.get?_insert_self
  have hf1 : σ1.regs.get? .rflags = some (addFlags a a f) := by
    rw [hr1, get?_insert_ne (by decide)]; exact Std.ExtDHashMap.get?_insert_self
  have s2 := add_rr_step_flags h1 hrip1 (canonical_offsets_shift hc (by omega)) (rex := 0x48#8)
    (modrm := 0xC0#8) (hm1 ▸ hb3) (hm1 ▸ hb4) (hm1 ▸ hb5) (by decide) (by decide) (by decide)
    hf1 (a := a + a) (b := a + a) hax hax
  exact ⟨σ1, _, s1, s2, userMode64_gpr_flags_rip h1 _ _ hf1 (addFlags_mask _ _ _).symm _ rfl⟩

end KrakenRefinement.Model.Witness
