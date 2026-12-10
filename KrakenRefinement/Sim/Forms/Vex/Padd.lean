import KrakenRefinement.Sim.Forms.Vex.Move
import KrakenRefinement.Model.Forms.Vex.Padd

/-!
# C-3 `vpaddd` between registers (EXTEND-ABC §1.5)

`vpaddd dst, src1, src2` with three xmm registers (VEX.L = 0) or three ymm registers (VEX.L = 1),
under `Enc.encX`: `VEX.66.0F FE /r` with `dst` in ModRM.reg, the first source in VEX.vvvv and the
second in ModRM.rm or, with the hint's `swap`, the two sources exchanged (the same sum), behind a
`C5` or `C4` prefix. Kraken (`setAvx` of `packedBinOp 32 (· + ·)`) and the model (`simd_add_spec`,
register types 2/3) agree by `simd_add_spec_packed` (`Model/Lib/Simd.lean`) and, for the swapped
order, `packedAdd_comm`.

`instrSim_vpadddRow` is the proof at one width; `instrSim_vexPaddRR` the two widths together, for
the predicate `VexPaddRR`. The memory second source (`vpaddd x, x, [m]`) is not here.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Vex
open KrakenRefinement.Model.Simd
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse

namespace KrakenRefinement.Sim.Vex

/-! ## The forms -/

/-- `vpaddd` with three xmm registers or three ymm registers (any address size). -/
def VexPaddRR (i : Instr) : Prop :=
  ∃ (aw : Width) (a b c : RegMm),
    i = .avx aw .W128 (.vpaddd (.avx (.xmm a)) (.avx (.xmm b)) (.avx (.xmm c))) ∨
    i = .avx aw .W256 (.vpaddd (.avx (.ymm a)) (.avx (.ymm b)) (.avx (.ymm c)))

/-! ## Encoding -/

/-- The bytes of `vpaddd a, b, c` at one width: VEX.vvvv holds `v` and ModRM.rm holds `n`, which
are `b` and `c`, or `c` and `b` with the hint's `swap`. -/
theorem encX_vpaddd {w : AvxWidth} {l : Bool} (hl : Enc.vexL w = some l) (ctor : RegMm → AvxReg w)
    (hnum : ∀ r n, Enc.vecNum (ctor r) = some n → n = Enc.mmNum r ∧ n < 16)
    (L : Labels) (c : EncCtx Enc.encX.Hint) (aw : Width) (a b c' : RegMm) (bs : List UInt8)
    (he : Enc.encX.encode L c
      (.avx aw w (.vpaddd (.avx (ctor a)) (.avx (ctor b)) (.avx (ctor c')))) = some bs) :
    Enc.mmNum a < 16 ∧ Enc.mmNum b < 16 ∧ Enc.mmNum c' < 16 ∧
      ∃ v n, ((v = Enc.mmNum b ∧ n = Enc.mmNum c') ∨ (v = Enc.mmNum c' ∧ n = Enc.mmNum b)) ∧
      bs = Enc.vexPrefix c.hint.2.vex3 (decide (8 ≤ Enc.mmNum a)) false (decide (8 ≤ n)) 1 false
        v l 1 ++ [0xfe, Enc.modrm 3 (Enc.mmNum a) n] := by
  have he' := encX_avx he
  cases ha : Enc.vecNum (ctor a) with
  | none => simp [Enc.avxForms, hl, ha] at he'
  | some na =>
    cases hb : Enc.vecNum (ctor b) with
    | none =>
      simp only [Enc.avxForms, ha] at he'
      split at he' <;> simp_all
    | some nb =>
      cases hc : Enc.vecNum (ctor c') with
      | none =>
        simp only [Enc.avxForms, ha] at he'
        split at he' <;> simp_all
      | some nc =>
        obtain ⟨rfl, ha'⟩ := hnum a na ha
        obtain ⟨rfl, hb'⟩ := hnum b nb hb
        obtain ⟨rfl, hc'⟩ := hnum c' nc hc
        refine ⟨ha', hb', hc', ?_⟩
        cases hs : c.hint.1.swap
        · simp only [Enc.avxForms, hs, Bool.false_eq_true, ↓reduceIte, ha, hb, hc, hl,
            Option.bind_eq_bind, Option.bind_some] at he'
          exact ⟨_, _, .inl ⟨rfl, rfl⟩, enc_vexForms_rr he'⟩
        · simp only [Enc.avxForms, hs, ↓reduceIte, ha, hb, hc, hl, Option.bind_eq_bind,
            Option.bind_some] at he'
          exact ⟨_, _, .inr ⟨rfl, rfl⟩, enc_vexForms_rr he'⟩

/-! ## Model-side facts -/

theorem vvvv_index (n : Nat) (hn : n < 16) :
    vex_vvvv_reg_index .Mode_64bit (BitVec.ofNat 4 (15 - n)) = BitVec.ofNat 4 n := by
  obtain ⟨m, rfl⟩ : ∃ m : Fin 16, m.val = n := ⟨⟨n, hn⟩, rfl⟩
  clear hn; revert m; decide

theorem vecAdd_zmmVec [SailChoice] (σ : XState) (z : RegZmms) (a b c : RegMm)
    (ha : Enc.mmNum a < 16) (hb : Enc.mmNum b < 16) (hc : Enc.mmNum c < 16) (B : Nat)
    (x : BitVec 64) :
    vecAdd σ (zmmVec z) (BitVec.ofNat 4 (Enc.mmNum a)) (BitVec.ofNat 4 (Enc.mmNum b))
        (BitVec.ofNat 4 (Enc.mmNum c)) B x =
      { σ with regs := (σ.regs.insert .zmms (zmmVec (z.set512 a ((BitVec.packedBinOp 32 (· + ·)
        ((z.get512 b).take B) ((z.get512 c).take B)).zeroExtend 512)))).insert .rip x } := by
  have ea : (BitVec.ofNat 4 (Enc.mmNum a)).toNat = mmIdx a := by
    rw [mmIdx_eq, BitVec.toNat_ofNat]; omega
  have eb : (BitVec.ofNat 4 (Enc.mmNum b)).toNat = mmIdx b := by
    rw [mmIdx_eq, BitVec.toNat_ofNat]; omega
  have ec : (BitVec.ofNat 4 (Enc.mmNum c)).toNat = mmIdx c := by
    rw [mmIdx_eq, BitVec.toNat_ofNat]; omega
  simp only [vecAdd, zmmVec_set512, ← getElem_zmmVec, take_eq_setWidth, ea, eb, ec,
    Sail.BitVec.zeroExtend]

/-! ## One width -/

/-- The simulation of `vpaddd` with three registers at operand width `B` (VEX.L = `l`), given its
bytes (`henc`) and Kraken's effect (`heff`). -/
theorem instrSim_vpadddRow (I : Width → RegMm → RegMm → RegMm → Instr) (B k : Nat) (l : Bool)
    (hB : l = false ∧ B = 128 ∨ l = true ∧ B = 256) (hk : B = 32 * k)
    (henc : ∀ (L : Labels) (c : EncCtx Enc.encX.Hint) aw a b c' bs,
      Enc.encX.encode L c (I aw a b c') = some bs →
      Enc.mmNum a < 16 ∧ Enc.mmNum b < 16 ∧ Enc.mmNum c' < 16 ∧
      ∃ v n, ((v = Enc.mmNum b ∧ n = Enc.mmNum c') ∨ (v = Enc.mmNum c' ∧ n = Enc.mmNum b)) ∧
      bs = Enc.vexPrefix c.hint.2.vex3 (decide (8 ≤ Enc.mmNum a)) false (decide (8 ≤ n)) 1 false
        v l 1 ++ [0xfe, Enc.modrm 3 (Enc.mmNum a) n])
    (heff : ∀ [Host] (k : Nat) aw a b c' (dat : MachineData) (P : MachineState → Prop),
      (instrEffect k (I aw a b c') dat).All P ↔
      P ⟨{ dat with zmms := dat.zmms.set512 a ((BitVec.packedBinOp 32 (· + ·)
          ((dat.zmms.get512 b).take B) ((dat.zmms.get512 c').take B)).zeroExtend 512) },
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) :
    InstrSimFor Enc.encX (fun i => ∃ (aw : Width) (a b c : RegMm), i = I aw a b c) := by
  intro _ _ hints k i s σ Q hk' hS _ hpc he hR hstep
  obtain ⟨aw, a, b, c', rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk' hpc he hR
  obtain ⟨ha, hb, hc, v, n, hsel, rfl⟩ := henc _ _ aw a b c' bs hbs
  rw [heff, ← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hz := hR.regs.2
  have hv16 : v < 16 := by rcases hsel with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
  have hn16 : n < 16 := by rcases hsel with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
  obtain ⟨hmd3, hregf, hrmf⟩ := modrm_fields_any 3 (Enc.mmNum a) n (by decide)
  obtain ⟨pf, vp, d, hadr, hseg, hlck, hd, hdo, hfde⟩ := decode_vex hm hrip (.inl rfl)
    hv16 (by decide) rfl hbytes hcan (by rw [hmd3]) (by decide)
  obtain ⟨iR, iB⟩ := vex_regIdx hdo.r hdo.b ha hn16 rfl rfl
  have iV : vex_vvvv_reg_index .Mode_64bit d.vvvv = BitVec.ofNat 4 v := by rw [hdo.vvvv, vvvv_index v hv16]
  have hL : (Enc.vexPrefix (ctxAt Enc.encX hints k).hint.2.vex3 (decide (8 ≤ Enc.mmNum a)) false
      (decide (8 ≤ n)) 1 false v l 1 ++ [0xfe, Enc.modrm 3 (Enc.mmNum a) n]).length ≤ 15 := by
    rw [vexPrefix_eq]; split <;> simp
  have hpp : d.pp = 1#2 := by rw [hdo.pp]
  obtain ⟨z', hz'⟩ : ∃ z', z' = s.data.zmms.set512 a ((BitVec.packedBinOp 32 (· + ·)
      ((s.data.zmms.get512 b).take B) ((s.data.zmms.get512 c').take B)).zeroExtend 512) :=
    ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = s.pc.toBitVec + BitVec.ofNat 64
      (Enc.vexPrefix (ctxAt Enc.encX hints k).hint.2.vex3 (decide (8 ≤ Enc.mmNum a)) false
        (decide (8 ≤ n)) 1 false v l 1 ++ [0xfe, Enc.modrm 3 (Enc.mmNum a) n]).length :=
    ⟨_, rfl⟩
  have hpost : (x86_fetch_decode_execute ()).run σ =
      .ok () { σ with regs := (σ.regs.insert .zmms (zmmVec z')).insert .rip x } := by
    rw [hfde, ite_eq_left_of_eq_true _ _ (eq_self 1),
      show (0xfe : UInt8).toBitVec = 0xFE#8 from rfl, dispatch_vpaddd _ _ _ _ _ _ _ _ hd hpp,
      run_bind, Model.Sse.chk_exc_legacy_run hm _ (by decide) _ hlck]
    simp only
    rw [vpaddd_rr_run hm _ hL hcan hadr hseg hd (by rw [hmd3]) hz, hregf, hrmf, iR, iB, iV,
      hdo.l, lBits_bit l B hB, hz', hx]
    rcases hsel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [vecAdd_zmmVec σ _ a b c' ha hb hc]
    · rw [vecAdd_zmmVec σ _ a c' b ha hc hb, packedAdd_comm hk]
  exact sim_zmm_rip hR hpost hQ rfl hz'.symm rfl rfl rfl (by
    rw [hx, hpc]
    generalize (Enc.vexPrefix (ctxAt Enc.encX hints k).hint.2.vex3 (decide (8 ≤ Enc.mmNum a))
      false (decide (8 ≤ n)) 1 false v l 1 ++ [0xfe, Enc.modrm 3 (Enc.mmNum a) n]).length = L
    simp) hC.1

/-! ## The two widths -/

theorem instrSim_vpadddX : InstrSimFor Enc.encX (fun i => ∃ (aw : Width) (a b c : RegMm),
    i = .avx aw .W128 (.vpaddd (.avx (.xmm a)) (.avx (.xmm b)) (.avx (.xmm c)))) :=
  instrSim_vpadddRow _ 128 4 false (.inl ⟨rfl, rfl⟩) rfl
    (encX_vpaddd rfl AvxReg.xmm (fun _ _ => vecNum_xmm))
    (fun _ _ _ _ _ _ _ => Iff.rfl)

theorem instrSim_vpadddY : InstrSimFor Enc.encX (fun i => ∃ (aw : Width) (a b c : RegMm),
    i = .avx aw .W256 (.vpaddd (.avx (.ymm a)) (.avx (.ymm b)) (.avx (.ymm c)))) :=
  instrSim_vpadddRow _ 256 8 true (.inr ⟨rfl, rfl⟩) rfl
    (encX_vpaddd rfl AvxReg.ymm (fun _ _ => vecNum_ymm))
    (fun _ _ _ _ _ _ _ => Iff.rfl)

/-- `vpaddd` with three xmm or three ymm registers. -/
theorem instrSim_vexPaddRR : InstrSimFor Enc.encX VexPaddRR := by
  refine instrSim_mono (fun i hi => ?_) (instrSim_or instrSim_vpadddX instrSim_vpadddY)
  obtain ⟨aw, a, b, c, h | h⟩ := hi
  · exact .inl ⟨aw, a, b, c, h⟩
  · exact .inr ⟨aw, a, b, c, h⟩

end KrakenRefinement.Sim.Vex
