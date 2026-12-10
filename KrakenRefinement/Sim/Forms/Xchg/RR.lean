import KrakenRefinement.Sim.Forms.Xchg.Enc
import KrakenRefinement.Model.Forms.Xchg.Exec
import KrakenRefinement.Sim.Lib.Pop
import KrakenRefinement.Sim.Forms.AluReg.Cmov

/-!
# Stage T1 (`xchg`): two registers at every width

`instrSim_xchgRR w`: `xchg d, s` with `d`, `s` any registers of width `w` (`ah`..`bh` included),
in every encoding the encoder picks (`enc_xchg_rr`):
* `86`/`87 /r` with `s` in `reg` and `d` in `rm`, or (`swap`) the other way round: the model reads
  both registers and writes `rm` first, `reg` second (`xchg_rr_run`); `xregs_comm` makes the swapped
  order Kraken's;
* `90+r` (widths 16 to 64, one operand the accumulator): the model writes the accumulator first
  (`xchg_acc_run`), which is Kraken's order when `d` is the accumulator and `xregs_comm` otherwise;
* `90` (`xchg %rax, %rax`) and `66 90` (`xchg %ax, %ax`): the model's `nop`, and Kraken's registers
  do not change (`xregs_self`).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.Narrow KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Model.Xchg
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Rmw
open KrakenRefinement.Sim.AluReg

namespace KrakenRefinement.Sim.Xchg

theorem opsz_W (w : Width) : (Enc.opsz w).2 = decide (w = .W64) := by cases w <;> rfl

theorem opsz_pre (w : Width) : (Enc.opsz w).1 = [] ∨ (Enc.opsz w).1 = [0x66] := by
  cases w <;> simp [Enc.opsz]

theorem xOpc_facts (w : Width) :
    OpFacts (xOpc w) ∧ ((xOpc w).toBitVec = 0x86#8 ∨ (xOpc w).toBitVec = 0x87#8) ∧
      ((xOpc w).toBitVec == 0x86#8) = decide (w = .W8) := by
  cases w <;> exact ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by decide, by decide⟩

/-- The low three bits of `90 + n % 8` are `n`'s. -/
theorem accOp_bits (n : Nat) (hn : n < 16) :
    Sail.BitVec.truncate (0x07#8 &&& (UInt8.ofNat (0x90 + n % 8)).toBitVec) 3 = BitVec.ofNat 3 n ∧
      IsAccOp (UInt8.ofNat (0x90 + n % 8)).toBitVec ∧
      ((UInt8.ofNat (0x90 + n % 8)).toBitVec == 0x86#8) = false ∧
      ((UInt8.ofNat (0x90 + n % 8)).toBitVec == 0x90#8) = decide (n % 8 = 0) := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨
      n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> exact ⟨by decide, by unfold IsAccOp; decide, by decide, by decide⟩

theorem regCode_num_lt {w : Width} (r : Reg w) : (Enc.regCode r).num < 16 := by
  cases r with
  | low b w => cases w <;> cases b <;> decide
  | _ => decide

variable [SailChoice]

/-- The model's operand size for `86`/`87` and `90+r` (`op == 86` is the byte flag). -/
theorem xsize {w : Width} {op : BitVec 8} (hb : (op == 0x86#8) = decide (w = .W8)) {rex : BitVec 8}
    (hW : logbitp_bits 3 rex = decide (w = .W64)) {pf : BitVec 52}
    (hopr : _get_prefixes_opr pf = if (Enc.opsz w).1 = [] then 0#8 else 0x66#8) (σ : XState) :
    (select_operand_size .Mode_64bit (op == 0x86#8) rex false pf false false false).run σ =
      .ok ((wsz w : Nat) : Int) σ := by
  rw [hb]
  cases w <;> simp only [decide_true, decide_false, reduceCtorEq] at hW <;>
    simp [select_operand_size, in_64bit_mode, hW, hopr, Enc.opsz, wsz] <;> rfl

/-- `rr_decode` (stage E8) at every width (REX.W exactly at `W64`). -/
theorem rr_decode_all {σ : XState} (hm : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {w : Width} (rg rm : Reg w) {opc : UInt8}
    (hfa : OpFacts opc) {rx bs : List UInt8}
    (hrex : Enc.rex (Enc.opsz w).2 (decide (8 ≤ (Enc.regCode rg).num)) false
      (decide (8 ≤ (Enc.regCode rm).num)) ((Enc.regCode rg).needRex || (Enc.regCode rm).needRex)
      ((Enc.regCode rg).noRex || (Enc.regCode rm).noRex) = some rx)
    (hbs : bs = (Enc.opsz w).1 ++ rx ++ [opc] ++
      [Enc.modrm 3 (Enc.regCode rg).num (Enc.regCode rm).num])
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) :
    ∃ pf, (x86_fetch_decode_execute ()).run σ =
      (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 bs.length).setWidth 48) pf (rxv rx) opc.toBitVec
        (Enc.modrm 3 (Enc.regCode rg).num (Enc.regCode rm).num).toBitVec 0#8).run σ ∧
      _get_prefixes_lck pf = 0 ∧ _get_prefixes_adr pf = 0 ∧ _get_prefixes_seg pf = 0 ∧
      _get_prefixes_opr pf = (if (Enc.opsz w).1 = [] then 0#8 else 0x66#8) ∧
      logbitp_bits 3 (rxv rx) = decide (w = .W64) ∧
      _get_modr_m_mod (Enc.modrm 3 (Enc.regCode rg).num (Enc.regCode rm).num).toBitVec = 3#2 ∧
      NCorr w rg (reg_index (_get_modr_m_reg
        (Enc.modrm 3 (Enc.regCode rg).num (Enc.regCode rm).num).toBitVec) (rxv rx) 2#2) (rxv rx) ∧
      NCorr w rm (reg_index (_get_modr_m_r_m
        (Enc.modrm 3 (Enc.regCode rg).num (Enc.regCode rm).num).toBitVec) (rxv rx) 0#2) (rxv rx) ∧
      bs.length ≤ 15 := by
  obtain ⟨hW, hR, -, hB, hnd, hrx⟩ := rex_rxv hrex
  obtain ⟨hmod, hreg, hrm⟩ := modrm_fields_any 3 (Enc.regCode rg).num (Enc.regCode rm).num
    (by decide)
  have hpre := opsz_pre w
  have hpl : (Enc.opsz w).1.length ≤ 1 := by rcases hpre with h | h <;> simp [h]
  have hrxl : rx.length ≤ 1 := by rcases hrx with rfl | ⟨y, rfl, -⟩ <;> simp
  have hl : bs.length = (Enc.opsz w).1.length + rx.length + 2 := by subst hbs; simp; omega
  have hns : x86_decode_sib_p (Enc.modrm 3 (Enc.regCode rg).num (Enc.regCode rm).num).toBitVec
      false = false := by
    simp [x86_decode_sib_p, hmod]
  have hmb := bytes_getD hbytes ((Enc.opsz w).1 ++ rx ++ [opc]).length (by simp; omega)
  rw [hbs] at hmb
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr⟩ := decode_one hm hrip (pre := (Enc.opsz w).1) hpre hrx
    ⟨[Enc.modrm 3 (Enc.regCode rg).num (Enc.regCode rm).num], by rw [hbs]; simp⟩ hbytes 0
    (by simp; omega) (fun j hj => hcan j (by simp at hj; omega)) hfa.code hfa.nrex hfa.vex
    hfa.evex hfa.mp (by simpa [List.getElem?_append_right] using hmb) (.inl ⟨rfl, hns, rfl⟩)
    bs.length (by simp; omega)
  refine ⟨pf, hfde, hlck, hadr, hseg, hopr, by rw [hW, opsz_W], hmod, ?_, ?_, by omega⟩
  · rw [hreg]
    exact ncorr_enc_all rg (by rw [show BitVec.toNatInt (2#2) = 2 from rfl]; exact hR)
      (fun h => hnd (by simp [h])) (fun h => rex_noforbid hrex (by simp [h]))
  · rw [hrm]
    exact ncorr_enc_all rm (by rw [show BitVec.toNatInt (0#2) = 0 from rfl]; exact hB)
      (fun h => hnd (by simp [h])) (fun h => rex_noforbid hrex (by simp [h]))

/-- Fetch and decode of `pre REX 90+r` (no ModRM). -/
theorem acc_decode_x {σ : XState} (hm : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {pre rx : List UInt8} (hpre : pre = [] ∨ pre = [0x66])
    (hrx : rx = [] ∨ ∃ y, rx = [y] ∧ 0x40 ≤ y.toBitVec.toNat ∧ y.toBitVec.toNat ≤ 0x4F)
    {opc : UInt8} {bs : List UInt8} (hbs : bs = pre ++ rx ++ [opc]) (hop : IsAccOp opc.toBitVec)
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) :
    ∃ pf, (x86_fetch_decode_execute ()).run σ =
      (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
        ((pc + BitVec.ofNat 64 bs.length).setWidth 48) pf (rxv rx) opc.toBitVec 0#8 0#8).run σ ∧
      _get_prefixes_lck pf = 0 ∧ _get_prefixes_adr pf = 0 ∧ _get_prefixes_seg pf = 0 ∧
      _get_prefixes_opr pf = (if pre = [] then 0#8 else 0x66#8) ∧ bs.length ≤ 15 := by
  have hf : get_one_byte_prefix_array_code opc.toBitVec = 0 ∧
      (bits_of_int (ash_int (BitVec.toNatInt opc.toBitVec) (-4)) 4 == 4#4) = false ∧
      (opc.toBitVec == 0xC5#8 || opc.toBitVec == 0xC4#8) = false ∧
      (opc.toBitVec == 0x62#8) = false ∧
      one_byte_opcode_modr_m_p .Mode_64bit opc.toBitVec = false := by
    rcases hop with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  have hpl : pre.length ≤ 1 := by rcases hpre with rfl | rfl <;> simp
  have hrxl : rx.length ≤ 1 := by rcases hrx with rfl | ⟨y, rfl, -⟩ <;> simp
  have hl : bs.length = (pre ++ rx).length + 1 := by subst hbs; simp; omega
  subst hbs
  obtain ⟨pf, hpf, hnum, hnxt, hlck, hadr, hseg, hopr⟩ :=
    pre_scan hm hrip hpre hrx hbytes hcan hf.1 hf.2.1
  refine ⟨pf, ?_, hlck, hadr, hseg, hopr, by rw [hl]; simp; omega⟩
  rw [hl]
  exact fde_pre_plain_run hm hrip (pre ++ rx).length (by simp; omega)
    (fun j hj => hcan j (by rw [hl]; omega)) hpf hnum hnxt hadr hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2

omit [SailChoice] in
theorem isAcc_eq {w : Width} {d s : Reg w} (hd : Enc.isAcc d = true) (hs : Enc.isAcc s = true) :
    d = s := by
  cases d with
  | low b _ => cases s with
    | low c _ => cases b <;> cases c <;> simp [Enc.isAcc] at hd hs ⊢
    | _ => simp [Enc.isAcc] at hs
  | _ => simp [Enc.isAcc] at hd

theorem ncorr_acc0 {w : Width} (hw : w ≠ .W8) (d : Reg w) (h : Enc.isAcc d = true)
    (rex : BitVec 8) : NCorr w d 0#4 rex := by
  cases w with
  | W8 => exact absurd rfl hw
  | W16 => cases d with
    | low b _ => cases b <;> simp [Enc.isAcc] at h; exact ncorr_16 .rax (by decide)
  | W32 => cases d with
    | low b _ => cases b <;> simp [Enc.isAcc] at h; exact ncorr_32 .rax (by decide)
  | W64 => cases d with
    | low b _ => cases b <;> simp [Enc.isAcc] at h; exact ncorr_64 .rax (by decide)

omit [SailChoice] in
/-- The accumulator form's register and the two operands. -/
theorem accReg_some {h : Enc.Hint} {w : Width} {d s r : Reg w} (ha : accReg h d s = some r) :
    w ≠ .W8 ∧ ((Enc.isAcc d = true ∧ r = s) ∨ (Enc.isAcc s = true ∧ r = d)) ∧
      (Enc.isAcc r = true → d = s ∧ w ≠ .W32) := by
  unfold accReg at ha
  split at ha
  · cases ha
  · rename_i hn
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and] at hn
    obtain ⟨⟨hw8, -⟩, h32⟩ := hn
    refine ⟨hw8, ?_, ?_⟩
    · split at ha
      · cases ha; exact .inl ⟨by assumption, rfl⟩
      · split at ha
        · cases ha; exact .inr ⟨by assumption, rfl⟩
        · cases ha
    · intro hr
      split at ha
      · rename_i hd; cases ha
        exact ⟨isAcc_eq hd hr, fun h3 => h32 ⟨h3, hd⟩ hr⟩
      · split at ha
        · rename_i hd hs; cases ha
          exact ⟨(isAcc_eq hs hr).symm, fun h3 => h32 ⟨h3, hr⟩ hs⟩
        · cases ha

omit [SailChoice] in
/-- Reading every GPR after a write of `r` through `nmerge`. -/
theorem gprGet?_nmerge {w : Width} {regs : Std.ExtDHashMap Register RegisterType} {m : Reg64s}
    (hA : ∀ q, gprGet? regs q = some (m.get64 q)) (r : Reg w) (v : BitVec w.bits) (q : Reg64) :
    gprGet? (gprSet regs r.base (nmerge m r v)) q = some ((m.set r v).get64 q) := by
  rw [set_all]
  by_cases hq : r.base = q
  · subst hq; rw [gprGet?_gprSet_self, get64_set64_self]
  · rw [gprGet?_gprSet_ne _ _ hq, get64_set64_ne _ _ hq, hA]

omit [SailChoice] in
theorem log_gprSet (m : Std.ExtDHashMap Register RegisterType) (r : Reg64) (v : BitVec 64) :
    (gprSet m r v).get? .log_register_writes = m.get? .log_register_writes :=
  get?_gprSet_of_not_gpr m r v (fun q => by cases q <;> decide)

omit [SailChoice] in
theorem set_set_all {w : Width} (m : Reg64s) (r1 r2 : Reg w) (v1 v2 : BitVec w.bits) :
    (m.set64 r1.base (nmerge m r1 v1)).set64 r2.base (nmerge (m.set r1 v1) r2 v2) =
      (m.set r1 v1).set r2 v2 := by
  rw [← set_all, ← set_all]

/-- The two register writes of the model, `r1 := v1` then `r2 := v2`, through `NCorr`. -/
theorem write2 {w : Width} {r1 r2 : Reg w} {i1 i2 : BitVec 4} {rex : BitVec 8}
    (h1 : NCorr w r1 i1 rex) (h2 : NCorr w r2 i2 rex) {σ : XState} {m : Reg64s}
    (hlog : σ.regs.get? .log_register_writes = some false)
    (hA : ∀ q, gprGet? σ.regs q = some (m.get64 q)) (v1 v2 : BitVec 64) :
    (write_rgfi_size (bits_of_int ((wsz w : Nat) : Int) 4) i1 v1 rex).run σ =
      .ok () { σ with regs := gprSet σ.regs r1.base (nmerge m r1 (v1.setWidth w.bits)) } ∧
    (write_rgfi_size (bits_of_int ((wsz w : Nat) : Int) 4) i2 v2 rex).run
      { σ with regs := gprSet σ.regs r1.base (nmerge m r1 (v1.setWidth w.bits)) } =
      .ok () { σ with regs := (gprSet (gprSet σ.regs r1.base (nmerge m r1 (v1.setWidth w.bits)))
        r2.base (nmerge (m.set r1 (v1.setWidth w.bits)) r2 (v2.setWidth w.bits))) } :=
  ⟨h1.write σ m v1 hlog (hA _),
    h2.write _ (m.set r1 (v1.setWidth w.bits)) v2 (by rw [log_gprSet]; exact hlog)
      (gprGet?_nmerge hA _ _ _)⟩

/-- The end of every non-`nop` case: the model wrote `r1 := m r2`, then `r2 := m r1`. -/
theorem xchg_finish {E : Encoder} {hints : Nat → E.Hint} [Host] {s : MachineState} {σ : XState}
    {Q : MachineState → Prop} (hR : R E hints s σ) (k : Nat) {w : Width} (r1 r2 : Reg w)
    {σ2 : XState}
    (hσ2 : σ2 = { σ with regs := (gprSet (gprSet σ.regs r1.base
        (nmerge s.data.regs r1 (s.data.regs.get r2))) r2.base
        (nmerge (s.data.regs.set r1 (s.data.regs.get r2)) r2 (s.data.regs.get r1))) })
    (hrun : (x86_fetch_decode_execute ()).run σ =
      (write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64
        (Host.layout.instrSize k)).setWidth 48)).run σ2)
    (hcan : Canonical (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k)))
    (hpc : s.pc = Host.addrOf k) {regs : Reg64s}
    (hregs : regs = (s.data.regs.set r1 (s.data.regs.get r2)).set r2 (s.data.regs.get r1))
    (hstep : Q ⟨{ s.data with regs := regs }, nxt k⟩ ∧ CanonSucc ⟨{ s.data with regs := regs }, nxt k⟩) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' := by
  have hlog := hR.mode.log_register_writes
  subst hσ2
  have hrun2 := hrun.trans (write_iptr_run hcan (by
    rw [log_gprSet, log_gprSet]; exact hlog))
  exact sim_gpr2_rip hR r1.base r2.base hrun2 hstep.1 (by rw [hregs, set_set_all]) rfl rfl rfl rfl
    (by simp [nxt, hpc]) hstep.2.1

/-- The end of the `nop` cases: the model only advanced `rip`. -/
theorem xchg_nop_finish {E : Encoder} {hints : Nat → E.Hint} [Host] {s : MachineState}
    {σ : XState} {Q : MachineState → Prop} (hR : R E hints s σ) (k : Nat)
    (hrun : (x86_fetch_decode_execute ()).run σ =
      (write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64
        (Host.layout.instrSize k)).setWidth 48)).run σ)
    (hcan : Canonical (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k)))
    (hpc : s.pc = Host.addrOf k)
    (hstep : Q ⟨{ s.data with regs := s.data.regs }, nxt k⟩ ∧
      CanonSucc ⟨{ s.data with regs := s.data.regs }, nxt k⟩) :
    ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R E hints s' σ' ∧ Frame s σ σ' ∧ SameDom s s' :=
  sim_rip hR (hrun.trans (write_iptr_run hcan hR.mode.log_register_writes)) hstep.1 rfl
    (by simp [nxt, hpc]) hstep.2.1

omit [SailChoice] in
theorem regCode_zero {w : Width} (q : Reg w) (h : (Enc.regCode q).num = 0) : Enc.isAcc q = true := by
  cases q with
  | low b w => cases w <;> cases b <;> simp_all [Enc.regCode, Enc.regNum, Enc.isAcc]
  | _ => simp_all [Enc.regCode]

omit [SailChoice] in
theorem instrSim_xchgRR (w : Width) : InstrSimFor Enc.enc (XchgRR w) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, d, r, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  dsimp only [Enc.enc] at hbs
  rw [xchg_rr_instrEffect] at hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hlog := hm.log_register_writes
  have hA : ∀ q, gprGet? σ.regs q = some (s.data.regs.get64 q) := hR.regs.1
  have hcanL : Canonical (s.pc.toBitVec + BitVec.ofNat 64 (Host.layout.instrSize k)) := by
    rw [← hlen]; exact hcan _ (Nat.le_refl _)
  obtain ⟨hfa, hopx, hb86⟩ := xOpc_facts w
  rcases enc_xchg_rr hbs with ⟨-, rx, hrex, hbsq⟩ | ⟨-, rx, hrex, hbsq⟩ |
    ⟨q, hacc, hW64, hq, hbsq⟩ | ⟨q, rx, hacc, hz, hrex, hbsq⟩
  · -- `86`/`87`, `r` in `reg`, `d` in `rm`: the model writes `d` first, as Kraken does
    obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, hW, hmod, hcg, hce, hL⟩ :=
      rr_decode_all hm hrip r d hfa hrex hbsq hbytes hcan
    have hw := write2 hce hcg hlog hA ((s.data.regs.get r).setWidth 64)
      ((s.data.regs.get d).setWidth 64)
    rw [setWidth_res_all, setWidth_res_all] at hw
    refine xchg_finish hR k d r rfl ?_ hcanL hpc rfl hstep
    rw [hfde, ← hlen]
    exact xchg_rr_run bs.length hL hcan hopx hlck hseg hadr (wsz w) (xsize hb86 hW hopr) hmod
      (hce.read σ s.data.regs (hA _)) (hcg.read σ s.data.regs (hA _)) hw.1 hw.2
  · -- `swap`: `d` in `reg`, `r` in `rm`: the model writes `r` first
    obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, hW, hmod, hcg, hce, hL⟩ :=
      rr_decode_all hm hrip d r hfa hrex hbsq hbytes hcan
    have hw := write2 hce hcg hlog hA ((s.data.regs.get d).setWidth 64)
      ((s.data.regs.get r).setWidth 64)
    rw [setWidth_res_all, setWidth_res_all] at hw
    refine xchg_finish hR k r d rfl ?_ hcanL hpc (xregs_comm _ d r) hstep
    rw [hfde, ← hlen]
    exact xchg_rr_run bs.length hL hcan hopx hlck hseg hadr (wsz w) (xsize hb86 hW hopr) hmod
      (hce.read σ s.data.regs (hA _)) (hcg.read σ s.data.regs (hA _)) hw.1 hw.2
  · -- `90` (`xchg %rax, %rax`): `nop`
    obtain ⟨hw8, -, hdr⟩ := accReg_some hacc
    obtain ⟨rfl, -⟩ := hdr hq
    have hw64 : w = .W64 := by rw [opsz_W] at hW64; simpa using hW64
    subst hw64
    rw [xregs_self (.inr rfl)] at hstep
    obtain ⟨pf, hfde, hlck, -, -, -, -⟩ := acc_decode_x hm hrip (pre := []) (rx := []) (.inl rfl)
      (.inl rfl) (opc := 0x90) (hbsq.trans rfl) (by unfold IsAccOp; decide) hbytes hcan
    refine xchg_nop_finish hR k ?_ hcanL hpc hstep
    rw [hfde, ← hlen]
    exact xchg_nop_run _ (by decide) hlck
  · -- `pre REX 90+q`
    obtain ⟨hw8, hcase, hdr⟩ := accReg_some hacc
    have hqn := regCode_num_lt q
    obtain ⟨hbits, hisop, hne86, heq90⟩ := accOp_bits _ hqn
    obtain ⟨hW, -, -, hB, hnd, hrx⟩ := rex_rxv hrex
    obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, hL⟩ :=
      acc_decode_x hm hrip (opsz_pre w) hrx hbsq hisop hbytes hcan
    have hb86' : ((UInt8.ofNat (0x90 + (Enc.regCode q).num % 8)).toBitVec == 0x86#8) =
        decide (w = .W8) := by rw [hne86]; simpa using hw8
    have hsz := xsize hb86' (by rw [hW, opsz_W]) hopr
    by_cases hqa : Enc.isAcc q = true
    · -- `66 90` (`xchg %ax, %ax`): `nop`
      obtain ⟨rfl, -⟩ := hdr hqa
      have hn0 : (Enc.regCode q).num = 0 := by
        cases q with
        | low b w' => cases b <;> simp [Enc.isAcc] at hqa; cases w <;> rfl
        | _ => simp [Enc.isAcc] at hqa
      have hw16 : w = .W16 := by
        rw [opsz_W, hqa] at hz
        cases w <;> simp_all
      rw [xregs_self (.inl hw16)] at hstep
      rw [hn0] at hfde hB
      refine xchg_nop_finish hR k ?_ hcanL hpc hstep
      rw [hfde, ← hlen]
      exact xchg_nop_run _ (by simpa using hB) hlck
    · have hnop : ((UInt8.ofNat (0x90 + (Enc.regCode q).num % 8)).toBitVec == 0x90#8 &&
          !logbitp_bits 0 (rxv rx)) = false := by
        rw [heq90, hB]
        cases h8 : decide ((Enc.regCode q).num % 8 = 0) <;> simp at h8 ⊢
        exact Nat.le_of_not_lt fun h => hqa (regCode_zero q (by omega))
      have hcq : NCorr w q (reg_index (Sail.BitVec.truncate
          (0x07#8 &&& (UInt8.ofNat (0x90 + (Enc.regCode q).num % 8)).toBitVec) 3) (rxv rx) 0#2)
          (rxv rx) := by
        rw [hbits]
        exact ncorr_enc_all q (by rw [show BitVec.toNatInt (0#2) = 0 from rfl]; exact hB)
          hnd (fun h => rex_noforbid hrex h)
      rcases hcase with ⟨hda, rfl⟩ | ⟨hra, rfl⟩
      · -- `d` is the accumulator: the model writes `d` first, as Kraken does
        have hca := ncorr_acc0 hw8 d hda (rxv rx)
        have hw := write2 hca hcq hlog hA ((s.data.regs.get q).setWidth 64)
          ((s.data.regs.get d).setWidth 64)
        rw [setWidth_res_all, setWidth_res_all] at hw
        refine xchg_finish hR k d q rfl ?_ hcanL hpc rfl hstep
        rw [hfde, ← hlen]
        exact xchg_acc_run bs.length hL hcan hisop hnop hlck hseg hadr (wsz w) hsz
          (hca.read σ s.data.regs (hA _)) (hcq.read σ s.data.regs (hA _)) hw.1 hw.2
      · -- `r` is the accumulator: the model writes `r` first
        have hca := ncorr_acc0 hw8 r hra (rxv rx)
        have hw := write2 hca hcq hlog hA ((s.data.regs.get q).setWidth 64)
          ((s.data.regs.get r).setWidth 64)
        rw [setWidth_res_all, setWidth_res_all] at hw
        refine xchg_finish hR k r q rfl ?_ hcanL hpc (xregs_comm _ q r) hstep
        rw [hfde, ← hlen]
        exact xchg_acc_run bs.length hL hcan hisop hnop hlck hseg hadr (wsz w) hsz
          (hca.read σ s.data.regs (hA _)) (hcq.read σ s.data.regs (hA _)) hw.1 hw.2

end KrakenRefinement.Sim.Xchg
