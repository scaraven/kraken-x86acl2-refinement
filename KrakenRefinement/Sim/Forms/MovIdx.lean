import KrakenRefinement.Sim.Bridge.MovIdx
import KrakenRefinement.Sim.Forms.MovLoad
import KrakenRefinement.Sim.Forms.MovStore

/-!
# Layer (b) for `mov r64, [b + x*s + e]` and `mov [b + x*s + e], r64`

`MovLoadIdx i` / `MovStoreIdx i`: a 64-bit load into (store from) a 64-bit register at
`[b + x*s + e]`, address size 64, base register `b`, index register `x`, any scale `s`, any
displacement expression `e`. The index `rsp` needs no restriction: the encoder rejects it, so
the obligation's `Encodable` premise excludes it (`enc_mov_load_idx`). Every encoding the hints
allow is covered: mod = 00, 01 or 10, always with a SIB byte (`memOperandIdx`). The model lemmas
are `mov_load_sib_core` and `mov_store_sib_core`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Sim

/-- `mov r64, [b + x*s + e]`. -/
def MovLoadIdx (i : Instr) : Prop :=
  ∃ d b x s e, i = .regular .W64 .W64 (.mov (.reg (.low d .W64))
    (.regOrMem (.mem ⟨some (.reg b), some ⟨x, s⟩, e⟩)))

/-- `mov [b + x*s + e], r64`. -/
def MovStoreIdx (i : Instr) : Prop :=
  ∃ r b x s e, i = .regular .W64 .W64 (.mov (.mem ⟨some (.reg b), some ⟨x, s⟩, e⟩)
    (.regOrMem (.reg (.low r .W64))))

/-! ## Kraken side -/

theorem movLoadIdx_instrEffect [Host] (k : Nat) (d b x : Reg64) (s : Width) (e : ConstExpr)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W64 (.mov (.reg (.low d .W64))
        (.regOrMem (.mem ⟨some (.reg b), some ⟨x, s⟩, e⟩)))) dat).All P ↔
    (dat.load (krAddrIdx dat.regs b x s e
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) .W64
      (fun v d' => .done ⟨{ d' with regs := d'.regs.set64 d v },
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P := Iff.rfl

theorem movStoreIdx_instrEffect [Host] (k : Nat) (r b x : Reg64) (s : Width) (e : ConstExpr)
    (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.regular .W64 .W64 (.mov (.mem ⟨some (.reg b), some ⟨x, s⟩, e⟩)
        (.regOrMem (.reg (.low r .W64))))) dat).All P ↔
    (dat.store (krAddrIdx dat.regs b x s e
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)
      (w := .W64) (dat.regs.get64 r) (fun d' => .done ⟨d',
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩)).All P := by
  rw [← get_low64]; exact Iff.rfl

/-- The prefix and opcode bytes of a `MemShapeIdx`. -/
theorem memShapeIdx_prefix {L : Labels} {a : Int64} {p q : UInt8} {r b x : Reg64} {s : Width}
    {e : ConstExpr} {bs : List UInt8} (h : MemShapeIdx L a [p, q] r b x s e bs) :
    bs[0]? = some p ∧ bs[1]? = some q := by
  simp only [MemShapeIdx] at h
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> simp

/-! ## The obligations -/

theorem instrSim_movLoadIdx : InstrSimFor Enc.enc MovLoadIdx := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, b, x, sc, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hx, -, hshape⟩ := enc_mov_load_idx (h := hints k) hbs
  rw [movLoadIdx_instrEffect, krAddrIdx_eq] at hstep
  obtain ⟨bs8, hl8, hQ, hC⟩ := load64_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hp := memShapeIdx_prefix hshape
  have hb' : ∀ j, j < bs.length →
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some ((bs[j]?.getD 0).toBitVec) :=
    fun j hj => by rw [List.getElem?_eq_getElem hj]; exact hbytes j hj
  have hlen2 : 1 < bs.length := (List.getElem?_eq_some_iff.mp hp.2).1
  have hb0 : σ.mem[memKey s.pc.toBitVec]? = some (rexRXB d x b).toBitVec := by
    have := hb' 0 (by omega); rw [hp.1] at this; simpa using this
  have hb1 : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 1)]? = some 0x8B#8 := by
    have := hb' 1 (by omega); rw [hp.2] at this; exact this
  obtain ⟨hr1, hr2⟩ := rexB_bounds _ _ _
  obtain ⟨hcw, hmb⟩ := MemAgree.load hR.dmem hl8
  rw [← hlen] at hcw hmb
  obtain ⟨md, n, hmd, hn, hl, hb2, hb3, hmod3, hea⟩ :=
    memOperandIdx hm hrip hshape hx hbytes hcan (hR.regs.1 b) (hR.regs.1 x)
  have hv : rbAcc 8 (fun j => (bs8[j]?.getD 0).toBitVec) 8 =
      BitVec.ofInt 64 (Int.ofBytes bs8) := rbAcc8_ofBytes bs8
  obtain ⟨-, hreg, hrm⟩ := modrm4_fields md (Enc.regNum d)
  have hrun := mov_load_sib_core hm hrip hn (fun j hj => hcan j (by omega)) hb0 hb1 hb2 hb3 hr1
    hr2 hmod3 hrm hea (fun j hj => hcw j hj) _ (fun j hj => hmb j hj)
  rw [hreg, regIdx_r, hv, ← hl] at hrun
  refine ⟨1, _, _, runN_one hrun, hQ, ?_, ?_, fun _ => Iff.rfl⟩
  · refine R.of_regs hR ?_ (FlagsAgree.keep hR.flags rfl rfl ?_) ⟨?_, hC.1⟩ rfl rfl ?_
    · refine RegsAgree.set hR.regs d _ rfl rfl (fun q => ?_) ?_
      · simp only [gprGet?_insert_rip]
      · rw [get?_insert_ne (by decide), get?_zmms_gprSet]
    · rw [get?_insert_ne (by decide), rflags_gprSet]
    · simp [hlen, ← hpc]
    · exact userMode64_gpr_rip hm d _ _ rfl
  · refine frame_of_regs rfl (fun q hq => ?_) hf
      (by rw [get?_insert_ne (by decide), rflags_gprSet]; exact hf) rfl
    exact frame_gpr_rip _ d _ _ (gpr_ne_of_not_tracked hq d).symm (Model.not_tracked_ne hq).2

theorem instrSim_movStoreIdx : InstrSimFor Enc.enc MovStoreIdx := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨r, b, x, sc, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hx, -, hshape⟩ := enc_mov_store_idx (h := hints k) hbs
  rw [movStoreIdx_instrEffect, krAddrIdx_eq] at hstep
  obtain ⟨⟨bs8, hl8⟩, hQ, hC⟩ := store64_all hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  have hp := memShapeIdx_prefix hshape
  have hb' : ∀ j, j < bs.length →
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some ((bs[j]?.getD 0).toBitVec) :=
    fun j hj => by rw [List.getElem?_eq_getElem hj]; exact hbytes j hj
  have hlen2 : 1 < bs.length := (List.getElem?_eq_some_iff.mp hp.2).1
  have hb0 : σ.mem[memKey s.pc.toBitVec]? = some (rexRXB r x b).toBitVec := by
    have := hb' 0 (by omega); rw [hp.1] at this; simpa using this
  have hb1 : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 1)]? = some 0x89#8 := by
    have := hb' 1 (by omega); rw [hp.2] at this; exact this
  obtain ⟨hr1, hr2⟩ := rexB_bounds _ _ _
  have hwin := mem_of_loadBytes hl8
  obtain ⟨hcw, -⟩ := MemAgree.load hR.dmem hl8
  rw [← hlen] at hcw hwin hQ hC
  obtain ⟨md, n, hmd, hn, hl, hb2, hb3, hmod3, hea⟩ :=
    memOperandIdx hm hrip hshape hx hbytes hcan (hR.regs.1 b) (hR.regs.1 x)
  obtain ⟨-, hreg, hrm⟩ := modrm4_fields md (Enc.regNum r)
  have hsrc : gprGet? σ.regs (regOfIdx (reg_index (_get_modr_m_reg
      (Enc.modrm md (Enc.regNum r) 4).toBitVec) (rexRXB r x b).toBitVec 2#2)) =
      some (s.data.regs.get64 r) := by
    rw [hreg, regIdx_r]; exact hR.regs.1 r
  have hrun := mov_store_sib_core hm hrip hn (fun j hj => hcan j (by omega)) hb0 hb1 hb2 hb3 hr1
    hr2 hmod3 hrm hea (fun j hj => hcw j hj) hsrc
  rw [← hl] at hrun
  refine ⟨1, _, _, runN_one hrun, hQ, ?_, ?_, sameDom_store hwin rfl⟩
  · refine R.of_store hR he hwin rfl rfl ?_ (FlagsAgree.keep hR.flags rfl rfl ?_) ⟨?_, hC.1⟩ ?_
    · refine RegsAgree.keep hR.regs rfl rfl (fun q => ?_) ?_
      · simp only [gprGet?_insert_rip]
      · rw [get?_insert_ne (by decide)]
    · rw [get?_insert_ne (by decide)]
    · simp [hlen, ← hpc]
    · exact userMode64_rip hm _ rfl
  · exact frame_of_store hwin rfl (fun q hq => frame_rip _ _ (Model.not_tracked_ne hq).2) hf
      (by rw [get?_insert_ne (by decide)]; exact hf) rfl

/-! ## Non-vacuity: both forms have encodable instances

`mov rax, [rbx + rcx*8 + 16]` is `48 8b 44 cb 10`; `mov [r12 + r13*1], r9` (base r12 needs the
SIB byte anyway, index r13 sets REX.X) is `4f 89 0c 2c`. -/

example : MovLoadIdx (.regular .W64 .W64 (.mov (.reg (.low .rax .W64))
      (.regOrMem (.mem ⟨some (.reg .rbx), some ⟨.rcx, .W64⟩, .int64 16⟩)))) ∧
    Enc.encode ⟨fun _ => 0, fun _ => 0⟩ 0x401000 5 {} (.regular .W64 .W64 (.mov
      (.reg (.low .rax .W64)) (.regOrMem (.mem ⟨some (.reg .rbx), some ⟨.rcx, .W64⟩,
        .int64 16⟩)))) = some [0x48, 0x8b, 0x44, 0xcb, 0x10] :=
  ⟨⟨_, _, _, _, _, rfl⟩, by decide +kernel⟩

example : MovStoreIdx (.regular .W64 .W64 (.mov (.mem ⟨some (.reg .r12), some ⟨.r13, .W8⟩,
      .int64 0⟩) (.regOrMem (.reg (.low .r9 .W64))))) ∧
    Enc.encode ⟨fun _ => 0, fun _ => 0⟩ 0x401000 4 {} (.regular .W64 .W64 (.mov
      (.mem ⟨some (.reg .r12), some ⟨.r13, .W8⟩, .int64 0⟩) (.regOrMem (.reg (.low .r9 .W64))))) =
      some [0x4f, 0x89, 0x0c, 0x2c] :=
  ⟨⟨_, _, _, _, _, rfl⟩, by decide +kernel⟩

end KrakenRefinement.Sim
