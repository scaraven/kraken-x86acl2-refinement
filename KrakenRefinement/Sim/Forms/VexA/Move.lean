import KrakenRefinement.Sim.Forms.AddrAny.VexMove
import KrakenRefinement.Model.Forms.Vex.MoveA

/-!
# Stage T2: `vmovaps`/`vmovdqa` (VEX), the aligned moves upstream Kraken added

`vmovaps` (`VEX.0F 28`/`29`) and `vmovdqa` (`VEX.66.0F 6F`/`7F`) under `Enc.encX` (encoder arms
of stage S1, `Enc.avxForms`):

* `VexMovARR`: between xmm registers and between ymm registers, any address-size tag, the load
  or the store opcode (`swap`), `C5` or `C4`;
* `VexMovALoadAny`: `xmm ← [m]` (16 bytes) and `ymm ← [m]` (32 bytes), any address-size-64
  operand `mA : AddrExpr` (base register, `rip`, none; any index);
* `VexMovAStoreAny`: `[m] ← xmm` (16 bytes), any address-size-64 operand.

The ymm stores `[m] ← ymm` are not here: the model stores only the low 16 of their 32 bytes
(issue I-7, `Ext/VexI7.lean`).

Alignment. Kraken reads and writes these operands with `checkAlign := true`: at an address that
is not a multiple of 16 (xmm) or 32 (ymm) its step is `gp_unaligned`, which `Effects.All` makes
`False`, so a step exists only at an aligned address; the processor raises #GP there
(`test/hw/t2/vec/run.out`). The model's handlers pass `inst_ac? = true`, which has no effect with
rflags.AC = 0 (I-9). The proofs are E15's and S7's for `vmovups`/`vmovdqu`
(`Sim/Forms/Vex/Move.lean`, `Sim/Forms/AddrAny/VexMove.lean`) with the opcodes, pp and handlers
replaced (`Model/Forms/Vex/MoveA.lean`) and Kraken's alignment fact dropped.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Vex
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse KrakenRefinement.Sim.Vex
open KrakenRefinement.Sim.AddrAny

namespace KrakenRefinement.Sim.VexA

/-! ## The forms -/

/-- `vmovaps` or `vmovdqa` between xmm registers or between ymm registers (any address size). -/
def VexMovARR (i : Instr) : Prop :=
  ∃ (aw : Width) (a b : RegMm),
    i = .avx aw .W128 (.vmovaps (.avx (.xmm a)) (.avx (.xmm b))) ∨
    i = .avx aw .W128 (.vmovdqa (.avx (.xmm a)) (.avx (.xmm b))) ∨
    i = .avx aw .W256 (.vmovaps (.avx (.ymm a)) (.avx (.ymm b))) ∨
    i = .avx aw .W256 (.vmovdqa (.avx (.ymm a)) (.avx (.ymm b)))

/-- `vmovaps` or `vmovdqa` from any address-size-64 memory operand to an xmm or ymm register. -/
def VexMovALoadAny (i : Instr) : Prop :=
  ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W128 (.vmovaps (.avx (.xmm a)) (.mem mA)) ∨
    i = .avx .W64 .W128 (.vmovdqa (.avx (.xmm a)) (.mem mA)) ∨
    i = .avx .W64 .W256 (.vmovaps (.avx (.ymm a)) (.mem mA)) ∨
    i = .avx .W64 .W256 (.vmovdqa (.avx (.ymm a)) (.mem mA))

/-- `vmovaps` or `vmovdqa` from an xmm register to any address-size-64 memory operand. Not the
ymm stores (I-7). -/
def VexMovAStoreAny (i : Instr) : Prop :=
  ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W128 (.vmovaps (.mem mA) (.avx (.xmm a))) ∨
    i = .avx .W64 .W128 (.vmovdqa (.mem mA) (.avx (.xmm a)))

/-! ## Kraken -/

section Kraken
variable [Host] (k : Nat) (a : RegMm) (mA : AddrExpr) (dat : MachineData) (ca : Bool)

/-- Kraken's VEX.128 load of `xmm a` from `mA` with alignment check `ca`: bits 128-511
cleared. -/
abbrev vloadEffXAnyC : Effects :=
  dat.loadAvx (krAddrAny dat.regs mA (rngOf k)) .W128
    (fun v d' => .done ⟨{ d' with zmms := d'.zmms.set512 a (v.zeroExtend 512) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) ca

/-- Kraken's VEX.256 load of `ymm a` from `mA` with alignment check `ca`: bits 256-511
cleared. -/
abbrev vloadEffYAnyC : Effects :=
  dat.loadAvx (krAddrAny dat.regs mA (rngOf k)) .W256
    (fun v d' => .done ⟨{ d' with zmms := d'.zmms.set512 a (v.zeroExtend 512) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) ca

end Kraken

/-- `loadAvx_all256` for either alignment check: a step needs the 32-byte alignment when `ca`. -/
theorem loadAvx_all256C {d : MachineData} {addr : BitVec 64}
    {ret : BitVec 256 → MachineData → Effects} {ca : Bool} {P : MachineState → Prop}
    (h : (d.loadAvx addr .W256 ret ca).All P) :
    (ca = true → isAligned 32 addr = true) ∧ ∃ bs, Mem.loadBytes d.dmem addr 32 = some bs ∧
      (ret (BitVec.ofInt 256 (Int.ofBytes bs)) d).All P := by
  unfold MachineData.loadAvx at h
  by_cases hal : (ca && !isAligned 32 addr) = true
  · simp only [AvxWidth.bytes, hal, ↓reduceIte, Effects.All] at h
  · simp only [AvxWidth.bytes, hal, Bool.false_eq_true, ↓reduceIte,
      Effects.All_require_read_access] at h
    refine ⟨fun hc => by simpa [hc] using hal, ?_⟩
    simp only [Mem.loadInt] at h
    cases hl : Mem.loadBytes d.dmem addr 32 with
    | none => simp [hl, Effects.All] at h
    | some bs => exact ⟨bs, rfl, by simpa [hl] using h⟩

/-! ## Register moves -/

/-- The simulation for one family `I` of aligned VEX moves between registers, at operand width `B`
(VEX.L = `l`), with pp and the load/store opcodes `ld`/`st`, given its bytes (`henc`) and
Kraken's effect (`heff`). -/
theorem instrSim_vmovaRow (I : Width → RegMm → RegMm → Instr) (B : Nat) (l : Bool) (pp : Nat)
    (ld st : UInt8) (hB : l = false ∧ B = 128 ∨ l = true ∧ B = 256)
    (hop : ld = 0x28 ∧ st = 0x29 ∧ pp = 0 ∨ ld = 0x6F ∧ st = 0x7F ∧ pp = 1)
    (henc : ∀ (L : Labels) (c : EncCtx Enc.encX.Hint) aw a b bs,
      Enc.encX.encode L c (I aw a b) = some bs → Enc.mmNum a < 16 ∧ Enc.mmNum b < 16 ∧
      ∃ opc reg n, ((opc = ld ∧ reg = Enc.mmNum a ∧ n = Enc.mmNum b) ∨
        (opc = st ∧ reg = Enc.mmNum b ∧ n = Enc.mmNum a)) ∧
      bs = Enc.vexPrefix c.hint.2.vex3 (decide (8 ≤ reg)) false (decide (8 ≤ n)) 1 false 0 l pp ++
        [opc, Enc.modrm 3 reg n])
    (heff : ∀ [Host] (k : Nat) aw a b (dat : MachineData) (P : MachineState → Prop),
      (instrEffect k (I aw a b) dat).All P ↔
      P ⟨{ dat with zmms := dat.zmms.set512 a (((dat.zmms.get512 b).take B).zeroExtend 512) },
        Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) :
    InstrSimFor Enc.encX (fun i => ∃ (aw : Width) (a b : RegMm), i = I aw a b) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨aw, a, b, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨ha, hb, opc, reg, n, hsel, rfl⟩ := henc _ _ aw a b bs hbs
  rw [heff, ← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hz := hR.regs.2
  have hreg16 : reg < 16 := by rcases hsel with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> assumption
  have hn16 : n < 16 := by rcases hsel with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> assumption
  obtain ⟨hmd3, hregf, hrmf⟩ := modrm_fields_any 3 reg n (by decide)
  have hpp4 : pp < 4 := by rcases hop with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> decide
  have hop77 : opc.toBitVec ≠ 0x77#8 := by
    rcases hsel with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases hop with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
      decide
  obtain ⟨pf, vp, d, hadr, hseg, hlck, hd, hdo, hfde⟩ := decode_vex hm hrip (.inl rfl)
    (by decide) hpp4 rfl hbytes hcan (by rw [hmd3]) hop77
  obtain ⟨iR, iB⟩ := vex_regIdx hdo.r hdo.b hreg16 hn16 rfl rfl
  have hL : (Enc.vexPrefix (ctxAt Enc.encX hints k).hint.2.vex3 (decide (8 ≤ reg)) false
      (decide (8 ≤ n)) 1 false 0 l pp ++ [opc, Enc.modrm 3 reg n]).length ≤ 15 := by
    rw [vexPrefix_eq]; split <;> simp
  have hdisp := dispatch_vmova .Mode_64bit (s.pc.toBitVec.setWidth 48)
    ((s.pc.toBitVec + BitVec.ofNat 64 (Enc.vexPrefix (ctxAt Enc.encX hints k).hint.2.vex3
      (decide (8 ≤ reg)) false (decide (8 ≤ n)) 1 false 0 l pp ++
        [opc, Enc.modrm 3 reg n]).length).setWidth 48) pf 0#8 vp
    (Enc.modrm 3 reg n).toBitVec 0#8 hd hdo.vvvv opc.toBitVec (BitVec.ofNat 2 pp) (by
      rcases hsel with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases hop with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        simp) hdo.pp
  obtain ⟨z', hz'⟩ : ∃ z', z' = s.data.zmms.set512 a
      (((s.data.zmms.get512 b).take B).zeroExtend 512) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = s.pc.toBitVec + BitVec.ofNat 64
      (Enc.vexPrefix (ctxAt Enc.encX hints k).hint.2.vex3
      (decide (8 ≤ reg)) false (decide (8 ≤ n)) 1 false 0 l pp ++
        [opc, Enc.modrm 3 reg n]).length := ⟨_, rfl⟩
  have hpost : (x86_fetch_decode_execute ()).run σ =
      .ok () { σ with regs := (σ.regs.insert .zmms (zmmVec z')).insert .rip x } := by
    rw [hfde, ite_eq_left_of_eq_true _ _ (eq_self 1), hdisp, run_bind,
      Model.Sse.chk_exc_legacy_run hm _ (by decide) _ hlck]
    simp only
    rw [hz', hx, ← vecMove_zmmVec σ _ a b ha hb, ← lBits_bit l B hB, ← hdo.l]
    rcases hsel with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [ite_eq_left_of_eq_true _ _
          (by rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp),
        vmova_a_rr_run hm _ hL hcan hadr hseg hd (by rw [hmd3]) hz, hregf, hrmf, iR, iB]
    · rw [ite_eq_right_of_eq_false _ _
          (by rcases hop with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> decide),
        vmova_b_rr_run hm _ hL hcan hadr hseg hd (by rw [hmd3]) hz, hregf, hrmf, iR, iB]
  exact sim_zmm_rip hR hpost hQ rfl hz'.symm rfl rfl rfl (by
    rw [hx, hpc]
    generalize (Enc.vexPrefix (ctxAt Enc.encX hints k).hint.2.vex3 (decide (8 ≤ reg)) false
      (decide (8 ≤ n)) 1 false 0 l pp ++ [opc, Enc.modrm 3 reg n]).length = L
    simp) hC.1


/-- The bytes of an aligned VEX move between registers of one width. -/
theorem encX_vmova {w : AvxWidth} {l : Bool} (hl : Enc.vexL w = some l) (pp : Nat)
    (ld st : UInt8) (ctor : RegMm → AvxReg w)
    (hnum : ∀ r n, Enc.vecNum (ctor r) = some n → n = Enc.mmNum r ∧ n < 16)
    (mk : AvxRegOrMem w → AvxRegOrMem w → AvxOperation w)
    (hmk : ∀ aw h d s, Enc.avxForms aw h (mk d s) = Enc.vexMove pp ld st aw h d s)
    (L : Labels) (c : EncCtx Enc.encX.Hint) (aw : Width) (a b : RegMm) (bs : List UInt8)
    (he : Enc.encX.encode L c (.avx aw w (mk (.avx (ctor a)) (.avx (ctor b)))) = some bs) :
    Enc.mmNum a < 16 ∧ Enc.mmNum b < 16 ∧
      ∃ opc reg n, ((opc = ld ∧ reg = Enc.mmNum a ∧ n = Enc.mmNum b) ∨
        (opc = st ∧ reg = Enc.mmNum b ∧ n = Enc.mmNum a)) ∧
      bs = Enc.vexPrefix c.hint.2.vex3 (decide (8 ≤ reg)) false (decide (8 ≤ n)) 1 false 0 l pp ++
        [opc, Enc.modrm 3 reg n] :=
  encX_vmov hl pp ld st ctor hnum mk hmk L c aw a b bs he

theorem instrSim_vmovapsX : InstrSimFor Enc.encX (fun i => ∃ (aw : Width) (a b : RegMm),
    i = .avx aw .W128 (.vmovaps (.avx (.xmm a)) (.avx (.xmm b)))) :=
  instrSim_vmovaRow _ 128 false 0 0x28 0x29 (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl, rfl⟩)
    (encX_vmova rfl 0 0x28 0x29 AvxReg.xmm (fun _ _ => vecNum_xmm) _ (fun _ _ _ _ => rfl))
    (fun _ _ _ _ _ _ => Iff.rfl)

theorem instrSim_vmovdqaX : InstrSimFor Enc.encX (fun i => ∃ (aw : Width) (a b : RegMm),
    i = .avx aw .W128 (.vmovdqa (.avx (.xmm a)) (.avx (.xmm b)))) :=
  instrSim_vmovaRow _ 128 false 1 0x6F 0x7F (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl, rfl⟩)
    (encX_vmova rfl 1 0x6F 0x7F AvxReg.xmm (fun _ _ => vecNum_xmm) _ (fun _ _ _ _ => rfl))
    (fun _ _ _ _ _ _ => Iff.rfl)

theorem instrSim_vmovapsY : InstrSimFor Enc.encX (fun i => ∃ (aw : Width) (a b : RegMm),
    i = .avx aw .W256 (.vmovaps (.avx (.ymm a)) (.avx (.ymm b)))) :=
  instrSim_vmovaRow _ 256 true 0 0x28 0x29 (.inr ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl, rfl⟩)
    (encX_vmova rfl 0 0x28 0x29 AvxReg.ymm (fun _ _ => vecNum_ymm) _ (fun _ _ _ _ => rfl))
    (fun _ _ _ _ _ _ => Iff.rfl)

theorem instrSim_vmovdqaY : InstrSimFor Enc.encX (fun i => ∃ (aw : Width) (a b : RegMm),
    i = .avx aw .W256 (.vmovdqa (.avx (.ymm a)) (.avx (.ymm b)))) :=
  instrSim_vmovaRow _ 256 true 1 0x6F 0x7F (.inr ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl, rfl⟩)
    (encX_vmova rfl 1 0x6F 0x7F AvxReg.ymm (fun _ _ => vecNum_ymm) _ (fun _ _ _ _ => rfl))
    (fun _ _ _ _ _ _ => Iff.rfl)

/-- `vmovaps`/`vmovdqa` between xmm or ymm registers. -/
theorem instrSim_vexMovARR : InstrSimFor Enc.encX VexMovARR := by
  refine instrSim_mono (fun i hi => ?_) (instrSim_or instrSim_vmovapsX (instrSim_or
    instrSim_vmovdqaX (instrSim_or instrSim_vmovapsY instrSim_vmovdqaY)))
  obtain ⟨aw, a, b, h | h | h | h⟩ := hi
  · exact .inl ⟨aw, a, b, h⟩
  · exact .inr (.inl ⟨aw, a, b, h⟩)
  · exact .inr (.inr (.inl ⟨aw, a, b, h⟩))
  · exact .inr (.inr (.inr ⟨aw, a, b, h⟩))

/-! ## Memory operands -/

section Common
variable [SailChoice]

/-- Fetch, decode, dispatch and exception check of an aligned VEX move (`28`/`29` with pp = 0,
`6F`/`7F` with pp = 1; map 1, W = 0, vvvv = 0) with the memory operand `A` and the register `reg`
in ModRM.reg, up to the handler (load for `28`/`6F`, store for `29`/`7F`). -/
theorem vexMovA_mem_frontAny {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {L : Labels} {ad : Int64} {vex3 : Bool} {l : Bool}
    {pp : Nat} {opc : UInt8} {reg : Nat} {A : AddrExpr}
    {bs : List UInt8} (hop : opc = 0x28 ∧ pp = 0 ∨ opc = 0x29 ∧ pp = 0 ∨ opc = 0x6F ∧ pp = 1 ∨
      opc = 0x7F ∧ pp = 1) (hreg : reg < 16) (hok : AOk A)
    (hsh : GShape L ad (Enc.vexPrefix vex3 (decide (8 ≤ reg)) (ixX A.idx)
      (baseB A) 1 false 0 l pp ++ [opc]) reg A [] bs) (hpa : ad.toBitVec = pc)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) {kr : Reg64s}
    (hregs : ∀ q, gprGet? σ.regs q = some (kr.get64 q)) :
    ∃ M n pf vp d modrm sb, n ≤ 4 ∧ M + n = bs.length ∧ M + n ≤ 15 ∧
      _get_prefixes_adr pf = 0 ∧ _get_prefixes_seg pf = 0 ∧
      d.Holds vp ∧ DecOf d (decide (8 ≤ reg)) (ixX A.idx) (baseB A) false 0 l pp ∧
      _get_modr_m_mod modrm ≠ 3#2 ∧
      reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2 = BitVec.ofNat 4 reg ∧
      (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 M).setWidth 48)
        (bits_of_int d.rex 8) (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sb 0#3).run σ =
        .ok (@krAddrAny L kr A ⟨ad, ad + Int64.ofNat bs.length⟩, (n : Int)) σ ∧
      (x86_fetch_decode_execute ()).run σ =
        ((if opc = 0x28 ∨ opc = 0x6F then x86_vmovaps_vmovapd_vmovdqa_vex_a
          else x86_vmovaps_vmovapd_vmovdqa_vex_b) .Mode_64bit (pc.setWidth 48)
          ((pc + BitVec.ofNat 64 M).setWidth 48) pf 0#8 vp opc.toBitVec modrm sb).run σ := by
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hsh
  have hpp4 : pp < 4 := by
    rcases hop with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have hop77 : opc.toBitVec ≠ 0x77#8 := by
    rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have hPl : (Enc.vexPrefix vex3 (decide (8 ≤ reg)) (ixX A.idx) (baseB A) 1 false
      0 l pp ++ [opc]).length ≤ 4 := by
    rw [vexPrefix_eq]; split <;> simp
  have hbl : (Enc.vexPrefix vex3 (decide (8 ≤ reg)) (ixX A.idx) (baseB A) 1 false
      0 l pp ++ [opc]).length ≤ bs.length := by rw [ht]; simp
  obtain ⟨pf, vp, d, hadr, hseg, hlck, hd, hdo, hdec⟩ := decode_vex_m h hrip (.inl rfl)
    (by decide : 0 < 16) hpp4 ⟨t, by rw [ht]⟩ hb (fun j hj => hc j (by omega)) hop77
  obtain ⟨-, hR2, hX1, hB0⟩ := rex_bits d
  have hB : logbitp_bits 0 (bits_of_int d.rex 8) = baseB A := by
    rw [hB0, hdo.b, vbit_not_beq]
  have hX : logbitp_bits 1 (bits_of_int d.rex 8) = ixX A.idx := by
    rw [hX1, hdo.x, vbit_not_beq]
  obtain ⟨md, sN, n, sb, -, hn, hmbm, hsib, hmod3, hregf, hl, hea⟩ :=
    operand_any h hrip hpa hsh hb hc (bits_of_int d.rex 8) hB hX hok hregs
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  simp only [List.length_nil, Nat.add_zero] at hl
  have hfde := hdec sN (fun j hj => hc j (by omega)) hmbm hsib
  rw [ite_eq_left_of_eq_true _ _ (eq_self 1), dispatch_vmova .Mode_64bit _ _ pf 0#8 vp _ sb hd hdo.vvvv opc.toBitVec
    (BitVec.ofNat 2 pp) (by
      rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) hdo.pp,
    run_bind, Model.Sse.chk_exc_legacy_run h _ (by decide) _ hlck] at hfde
  refine ⟨_, n, pf, vp, d, _, sb, hn, hl.symm, by omega, hadr, hseg, hd, hdo, hmod3, ?_,
    hea _ 0#3 rfl rfl, ?_⟩
  · rw [hregf]
    exact regIdx_vec reg hreg (by rw [show BitVec.toNatInt (2#2) = 2 from rfl, hR2, hdo.r,
      vbit_not_beq])
  · rw [hfde]
    rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp


end Common

section Rows

/-- The simulation of the xmm load form of one mnemonic `mk` (pp, load opcode `ld`). -/
theorem instrSim_vexALoadRowXAny (mk : AvxRegOrMem .W128 → AvxRegOrMem .W128 → AvxOperation .W128)
    (pp : Nat) (ld st : UInt8) (hop : ld = 0x28 ∧ pp = 0 ∨ ld = 0x6F ∧ pp = 1)
    (henc : ∀ aw h d s, Enc.avxForms aw h (mk d s) = Enc.vexMove pp ld st aw h d s)
    (heff : ∀ [Host] k a mA dat P, (instrEffect k (.avx .W64 .W128
      (mk (.avx (.xmm a)) (.mem mA))) dat).All P ↔ (vloadEffXAnyC k a mA dat true).All P) :
    InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
      i = .avx .W64 .W128 (mk (.avx (.xmm a)) (.mem mA))) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨a, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := encX_avx hbs
  erw [henc] at hbs'
  obtain ⟨ha, hok, hsh⟩ := enc_vexLoadMemAny rfl AvxReg.xmm (fun _ _ => vecNum_xmm) hbs'
  rw [heff] at hstep
  obtain ⟨-, bs1, hl1, hstep⟩ := loadAvx_all hstep
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]] at hl1
  rw [← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hz := hR.regs.2
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨M, n, pf, vp, d, modrm, sb, hn, hMn, hM15, hadr, hseg, hd, hdo, hmod3, hregi, hea,
    hfde⟩ := vexMovA_mem_frontAny hm hrip (opc := ld)
      (by rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) ha hok hsh (by rw [hpc]; rfl) hbytes hcan hR.regs.1
  rw [ite_eq_left_of_eq_true _ _ (by rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp)] at hfde
  have e16 : (if vbit false = 1#1 then 32 else 16 : Nat) = 16 := by decide
  have hrun := vmova_a_mem_run (rex := 0#8) (op := ld.toBitVec) hm M n hn hM15
    (fun j hj => hcan j (by omega)) hadr hseg hd
    hmod3 hea (fun seg hs => by
      rw [hdo.l, e16]
      exact Sse.rme_size16_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs ":R" _) hz
  rw [hregi, hdo.l, lBits_bit false 128 (.inl ⟨rfl, rfl⟩), setWidth_zeroExtend_128,
    rbAccN_ofBytes, vecLoad_zmmVec σ _ a ha, hMn] at hrun
  exact sim_zmm_rip hR (hfde.trans hrun) hQ rfl rfl rfl rfl rfl
    (by rw [hpc]; generalize bs.length = L; simp) hC.1

/-- The simulation of the ymm load form of one mnemonic `mk` (pp, load opcode `ld`). -/
theorem instrSim_vexALoadRowYAny (mk : AvxRegOrMem .W256 → AvxRegOrMem .W256 → AvxOperation .W256)
    (pp : Nat) (ld st : UInt8) (hop : ld = 0x28 ∧ pp = 0 ∨ ld = 0x6F ∧ pp = 1)
    (henc : ∀ aw h d s, Enc.avxForms aw h (mk d s) = Enc.vexMove pp ld st aw h d s)
    (heff : ∀ [Host] k a mA dat P, (instrEffect k (.avx .W64 .W256
      (mk (.avx (.ymm a)) (.mem mA))) dat).All P ↔ (vloadEffYAnyC k a mA dat true).All P) :
    InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
      i = .avx .W64 .W256 (mk (.avx (.ymm a)) (.mem mA))) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨a, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := encX_avx hbs
  erw [henc] at hbs'
  obtain ⟨ha, hok, hsh⟩ := enc_vexLoadMemAny rfl AvxReg.ymm (fun _ _ => vecNum_ymm) hbs'
  rw [heff] at hstep
  obtain ⟨-, bs1, hl1, hstep⟩ := loadAvx_all256C hstep
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]] at hl1
  rw [← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hz := hR.regs.2
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨M, n, pf, vp, d, modrm, sb, hn, hMn, hM15, hadr, hseg, hd, hdo, hmod3, hregi, hea,
    hfde⟩ := vexMovA_mem_frontAny hm hrip (opc := ld)
      (by rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) ha hok hsh (by rw [hpc]; rfl) hbytes hcan hR.regs.1
  rw [ite_eq_left_of_eq_true _ _ (by rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp)] at hfde
  have e32 : (if vbit true = 1#1 then 32 else 16 : Nat) = 32 := by decide
  have hrun := vmova_a_mem_run (rex := 0#8) (op := ld.toBitVec) hm M n hn hM15
    (fun j hj => hcan j (by omega)) hadr hseg hd
    hmod3 hea (fun seg hs => by
      rw [hdo.l, e32]
      exact rme_size32_run hm hrip (fun j hj => hcw j (by omega))
        (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs ":R" _) hz
  rw [hregi, hdo.l, lBits_bit true 256 (.inr ⟨rfl, rfl⟩), BitVec.setWidth_eq,
    rbAccN_ofBytes, vecLoad_zmmVec σ _ a ha, hMn] at hrun
  exact sim_zmm_rip hR (hfde.trans hrun) hQ rfl rfl rfl rfl rfl
    (by rw [hpc]; generalize bs.length = L; simp) hC.1

/-- The simulation of the xmm store form of one mnemonic `mk` (pp, store opcode `st`). -/
theorem instrSim_vexAStoreRowXAny (mk : AvxRegOrMem .W128 → AvxRegOrMem .W128 → AvxOperation .W128)
    (pp : Nat) (ld st : UInt8) (hop : st = 0x29 ∧ pp = 0 ∨ st = 0x7F ∧ pp = 1)
    (henc : ∀ aw h d s, Enc.avxForms aw h (mk d s) = Enc.vexMove pp ld st aw h d s)
    (heff : ∀ [Host] k a mA dat P, (instrEffect k (.avx .W64 .W128
      (mk (.mem mA) (.avx (.xmm a)))) dat).All P ↔ (storeEffAny k a mA dat true).All P) :
    InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
      i = .avx .W64 .W128 (mk (.mem mA) (.avx (.xmm a)))) := by
  intro _ _ hints k i s σ Q hk hS he hpc hE hR hstep
  obtain ⟨a, mA, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc hE hR
  have hbs' := encX_avx hbs
  erw [henc] at hbs'
  obtain ⟨ha, hok, hsh⟩ := enc_vexStoreMemAny rfl AvxReg.xmm (fun _ _ => vecNum_xmm) hbs'
  rw [heff] at hstep
  obtain ⟨-, ⟨bs1, hl1⟩, hstep⟩ := storeAvx_all hstep
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]] at hl1
  rw [← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hz := hR.regs.2
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨M, n, pf, vp, d, modrm, sb, hn, hMn, hM15, hadr, hseg, hd, hdo, hmod3, hregi, hea,
    hfde⟩ := vexMovA_mem_frontAny hm hrip (opc := st)
      (by rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) ha hok hsh (by rw [hpc]; rfl) hbytes hcan hR.regs.1
  rw [ite_eq_right_of_eq_false _ _ (by rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide)] at hfde
  have hrun := vmova_b_mem_run (rex := 0#8) (op := st.toBitVec) hm hrip M n hn hM15
    (fun j hj => hcan j (by omega)) hadr hseg hd
    (by rw [hdo.l]; rfl) hmod3 hea (fun j hj => hcw j (by omega))
    (fun j => (bs1[j]?.getD 0).toBitVec) hmb hz
  rw [hregi, xmmVal_zmmVec _ a ha, hMn] at hrun
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]]
    at hQ hC
  exact sim_store16_rip hR hE (mem_of_loadBytesN hl1) (hfde.trans hrun) hQ rfl rfl rfl
    rfl rfl (by rw [hpc]; generalize bs.length = L; simp) hC.1

end Rows

theorem instrSim_vmovapsLoadXAny : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W128 (.vmovaps (.avx (.xmm a)) (.mem mA))) :=
  instrSim_vexALoadRowXAny .vmovaps 0 0x28 0x29 (.inl ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl)

theorem instrSim_vmovdqaLoadXAny : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W128 (.vmovdqa (.avx (.xmm a)) (.mem mA))) :=
  instrSim_vexALoadRowXAny .vmovdqa 1 0x6F 0x7F (.inr ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl)

theorem instrSim_vmovapsLoadYAny : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W256 (.vmovaps (.avx (.ymm a)) (.mem mA))) :=
  instrSim_vexALoadRowYAny .vmovaps 0 0x28 0x29 (.inl ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl)

theorem instrSim_vmovdqaLoadYAny : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W256 (.vmovdqa (.avx (.ymm a)) (.mem mA))) :=
  instrSim_vexALoadRowYAny .vmovdqa 1 0x6F 0x7F (.inr ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl)

theorem instrSim_vmovapsStoreXAny : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W128 (.vmovaps (.mem mA) (.avx (.xmm a)))) :=
  instrSim_vexAStoreRowXAny .vmovaps 0 0x28 0x29 (.inl ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl)

theorem instrSim_vmovdqaStoreXAny : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (mA : AddrExpr),
    i = .avx .W64 .W128 (.vmovdqa (.mem mA) (.avx (.xmm a)))) :=
  instrSim_vexAStoreRowXAny .vmovdqa 1 0x6F 0x7F (.inr ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => Iff.rfl)

/-- The aligned VEX loads at any address-size-64 operand. -/
theorem instrSim_vexMovALoadAny : InstrSimFor Enc.encX VexMovALoadAny := by
  refine instrSim_mono (fun i hi => ?_) (instrSim_or instrSim_vmovapsLoadXAny (instrSim_or
    instrSim_vmovdqaLoadXAny (instrSim_or instrSim_vmovapsLoadYAny instrSim_vmovdqaLoadYAny)))
  obtain ⟨a, mA, h | h | h | h⟩ := hi
  · exact .inl ⟨a, mA, h⟩
  · exact .inr (.inl ⟨a, mA, h⟩)
  · exact .inr (.inr (.inl ⟨a, mA, h⟩))
  · exact .inr (.inr (.inr ⟨a, mA, h⟩))

/-- The aligned VEX xmm stores at any address-size-64 operand. -/
theorem instrSim_vexMovAStoreAny : InstrSimFor Enc.encX VexMovAStoreAny := by
  refine instrSim_mono (fun i hi => ?_) (instrSim_or instrSim_vmovapsStoreXAny
    instrSim_vmovdqaStoreXAny)
  obtain ⟨a, mA, h | h⟩ := hi
  · exact .inl ⟨a, mA, h⟩
  · exact .inr ⟨a, mA, h⟩

end KrakenRefinement.Sim.VexA
