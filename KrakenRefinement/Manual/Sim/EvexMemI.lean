import KrakenRefinement.Manual.Sim.EvexMemIEnc
import KrakenRefinement.Manual.Sim.EvexMem

/-!
# Stage P3, pass 3: EVEX `vprord`, `vpsrld`, `vpternlogd` with a memory operand over `xstepM`

`vprord xmm1, m, imm8` (`EVEX.66.0F.W0 72 /0 ib`), `vpsrld xmm1, m, imm8` (`72 /2 ib`) and
`vpternlogd xmm1, xmm2, m, imm8` (`EVEX.66.0F3A.W0 25 /r ib`) at 128, 256 and 512 bits, every
register 0-31, any address-size-64 memory operand, under `Enc.encX` (9 cells):
* the encoder's bytes (`encX_evexArith`): `Enc.evexMemHeadV`, stage S7's operand bytes or, after a
  base register, the compressed displacement `disp8*N` (`NShape`), the immediate byte;
* Kraken: `loadAvx` at the width without the alignment check, then the operation on the loaded
  value (and, for `vpternlogd`, the destination and the first source), the destination written
  zero-extended (`evexArith_instrEffect`);
* the model fails, `decodeM` finds no register form, `decodeMemM` the memory form
  (`evexMemI_intercept`);
* `execMemM` loads the bytes at the model's effective address (scaled by `evexEA` for `disp8*N`)
  and applies the SDM function
  (`execMemM_run_evexArith`); Kraken's functions are the SDM's (`prord_eq`, `psrld_eq`,
  `ternaryLogic_eq_pternlogd`, stage U2).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Sim KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse
open KrakenRefinement.Sim.AddrAny

namespace KrakenRefinement.Manual

/-- The three operations. -/
inductive ArithK | prord | psrld | tern
  deriving DecidableEq

/-- `vprord`, `vpsrld` or `vpternlogd` at width `w`: destination `a`, first source `b`
(`vpternlogd` only), memory operand `mA`, immediate `e`. -/
def evexArithOp (o : ArithK) (w : AvxWidth) (a b : RegMm) (mA : AddrExpr) (e : ConstExpr) :
    AvxOperation w :=
  match o with
  | .prord => .vprord (.avx (vregOf w a)) (.mem mA) e
  | .psrld => .vpsrld (.avx (vregOf w a)) (.mem mA) e
  | .tern => .vpternlogd (.avx (vregOf w a)) (.avx (vregOf w b)) (.mem mA) e

/-- The nine forms. -/
def EvexArithMem (i : Instr) : Prop :=
  ∃ (a b : RegMm) (mA : AddrExpr) (e : ConstExpr),
    i = .avx .W64 .W128 (.vprord (.avx (.xmm a)) (.mem mA) e) ∨
    i = .avx .W64 .W256 (.vprord (.avx (.ymm a)) (.mem mA) e) ∨
    i = .avx .W64 .W512 (.vprord (.avx (.zmm a)) (.mem mA) e) ∨
    i = .avx .W64 .W128 (.vpsrld (.avx (.xmm a)) (.mem mA) e) ∨
    i = .avx .W64 .W256 (.vpsrld (.avx (.ymm a)) (.mem mA) e) ∨
    i = .avx .W64 .W512 (.vpsrld (.avx (.zmm a)) (.mem mA) e) ∨
    i = .avx .W64 .W128 (.vpternlogd (.avx (.xmm a)) (.avx (.xmm b)) (.mem mA) e) ∨
    i = .avx .W64 .W256 (.vpternlogd (.avx (.ymm a)) (.avx (.ymm b)) (.mem mA) e) ∨
    i = .avx .W64 .W512 (.vpternlogd (.avx (.zmm a)) (.avx (.zmm b)) (.mem mA) e)

/-! ## Encoding -/

/-- The EVEX map of form `o`: `0F` (1) or `0F3A` (3). -/
def arithMap : ArithK → Nat | .prord => 1 | .psrld => 1 | .tern => 3
/-- The opcode of form `o`. -/
def arithOpc : ArithK → UInt8 | .prord => 0x72 | .psrld => 0x72 | .tern => 0x25
/-- The ModRM.reg field of form `o`: `/0`, `/2`, or the destination. -/
def arithReg : ArithK → RegMm → Nat | .prord, _ => 0 | .psrld, _ => 2 | .tern, a => Enc.mmNum a
/-- The `V̄'vvvv` register of form `o`: the destination, or the first source. -/
def arithV : ArithK → RegMm → RegMm → Nat
  | .prord, a, _ => Enc.mmNum a | .psrld, a, _ => Enc.mmNum a | .tern, _, b => Enc.mmNum b
/-- The decoded operation of form `o`. -/
def arithMOp : ArithK → MOp | .prord => .vprord | .psrld => .vpsrld | .tern => .vpternlogd

theorem encX_evexArith (o : ArithK) (w : AvxWidth) {L : Labels} {c : EncCtx Enc.encX.Hint}
    {a b : RegMm} {mA : AddrExpr} {e : ConstExpr} {bs : List UInt8}
    (he : Enc.encX.encode L c (.avx .W64 w (evexArithOp o w a b mA e)) = some bs) :
    AOk mA ∧ NShape L c.addr (Enc.evexMemHeadV (arithMap o) 1 (Enc.evexLL w) (arithOpc o)
      (arithReg o a) (arithV o a b) (ixX mA.idx) (baseB mA)) (arithReg o a) w.bytes mA
      (Enc.leBytes (Narrow.immV L c.addr bs e) 1) bs := by
  have he' := encX_avx he
  match o with
  | .prord => cases w <;> exact enc_evexMemNI he'
  | .psrld => cases w <;> exact enc_evexMemNI he'
  | .tern => cases w <;> exact enc_evexMemNI he'

theorem arithForm (o : ArithK) (a : RegMm) :
    (arithMap o = 1 ∧ arithOpc o = 0x72 ∧ arithReg o a = 0 ∧ arithMOp o = .vprord) ∨
      (arithMap o = 1 ∧ arithOpc o = 0x72 ∧ arithReg o a = 2 ∧ arithMOp o = .vpsrld) ∨
      (arithMap o = 3 ∧ arithOpc o = 0x25 ∧ arithMOp o = .vpternlogd) := by
  match o with
  | .prord => exact .inl ⟨rfl, rfl, rfl, rfl⟩
  | .psrld => exact .inr (.inl ⟨rfl, rfl, rfl, rfl⟩)
  | .tern => exact .inr (.inr ⟨rfl, rfl, rfl⟩)

theorem arithReg_lt (o : ArithK) (a : RegMm) : arithReg o a < 32 := by
  cases o
  · exact (by decide : 0 < 32)
  · exact (by decide : 2 < 32)
  · exact mmNum_lt a

theorem arithV_lt (o : ArithK) (a b : RegMm) : arithV o a b < 32 := by
  cases o
  · exact mmNum_lt a
  · exact mmNum_lt a
  · exact mmNum_lt b

/-! ## Kraken side -/

/-- Kraken's result of form `o` on the loaded value `v`, with the registers `z`. -/
def krArith (o : ArithK) (w : AvxWidth) (z : RegZmms) (a b : RegMm) (v : w.type) (imm : BitVec 8) :
    w.type :=
  match o with
  | .prord => v.mapLanes 32 (·.rotateRight (imm.toNat % 32))
  | .psrld => v.mapLanes 32 (fun x => if imm.toNat < 32 then x >>> imm.toNat else 0#32)
  | .tern => BitVec.ternaryLogic (z.get (vregOf w a)) (z.get (vregOf w b)) v imm

theorem evexArith_instrEffect [Host] (k : Nat) (o : ArithK) (w : AvxWidth) (a b : RegMm)
    (mA : AddrExpr) (e : ConstExpr) (dat : MachineData) (P : MachineState → Prop) :
    (instrEffect k (.avx .W64 w (evexArithOp o w a b mA e)) dat).All P ↔
    (dat.loadAvx (krAddrAny dat.regs mA (rngOf k)) w (fun v d' => .done ⟨{ d' with
      zmms := d'.zmms.set (vregOf w a) (krArith o w d'.zmms a b v (immByte k e)) },
      Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩) false).All P := by
  match o with
  | .prord => exact Iff.rfl
  | .psrld => exact Iff.rfl
  | .tern => exact Iff.rfl

/-! ## The handler -/

/-- `execMemM`'s register file after one of the three forms, on the loaded value `v` and the
immediate `imm`. -/
def arithMemResult (m : MemDec) (Z : Vector (BitVec 512) 32) (v : BitVec (8 * (4 * m.KL)))
    (imm : BitVec 8) : Vector (BitVec 512) 32 :=
  match m.op with
  | .vprord => setZero Z m.vvvv (prordImm m.KL (v.setWidth (32 * m.KL)) imm)
  | .vpsrld => setZero Z m.vvvv (psrldImm m.KL (v.setWidth (32 * m.KL)) imm)
  | .vpternlogd => setZero Z m.reg (pternlogd m.KL ((zmmAt Z m.reg).extractLsb' 0 (32 * m.KL))
      ((zmmAt Z m.vvvv).extractLsb' 0 (32 * m.KL)) (v.setWidth (32 * m.KL)) imm)
  | _ => Z

variable [SailChoice] in
/-- `execMemM` of an EVEX `vprord`/`vpsrld`/`vpternlogd` memory form under `UserMode64`: `4·KL`
bytes at the effective address `ea` (`evexEA` of the model's `ea0`; no alignment check), their
values `f`, the immediate byte `ib` after the displacement. -/
theorem execMemM_run_evexArith {σ : XState} (hU : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {Z : Vector (BitVec 512) 32}
    (hz : σ.regs.get? .zmms = some Z) (m : MemDec)
    (hop : m.op = .vprord ∨ m.op = .vpsrld ∨ m.op = .vpternlogd)
    (hKL : m.KL = 4 ∨ m.KL = 8 ∨ m.KL = 16) (h1 : m.immLen = 1) {n : Nat} {ea0 ea : BitVec 64}
    (hea : (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 m.M).setWidth 48) m.rex
      (rmOf m.modrm) (modOf m.modrm) m.sib 1#3).run σ = .ok (ea0, (n : Int)) σ)
    (hN : (evexEA pc m ea0).run σ = .ok ea σ)
    (hlen : m.M + n + 1 ≤ 15) (hcn : Canonical (pc + BitVec.ofNat 64 (m.M + n + 1)))
    {ib : BitVec 8} (hib : σ.mem[memKey (pc + BitVec.ofNat 64 (m.M + n))]? = some ib)
    (hcea : ∀ k < 4 * m.KL, Canonical (ea + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < 4 * m.KL, σ.mem[memKey (ea + BitVec.ofNat 64 k)]? = some (f k)) :
    (execMemM pc m).run σ = .ok () { σ with
      regs := (σ.regs.insert .zmms (arithMemResult m Z (rbAcc (4 * m.KL) f (4 * m.KL)) ib)).insert
        .rip (pc + BitVec.ofNat 64 (m.M + n + 1)) } := by
  have h15 : ¬ 15 < m.M + n + 1 := by omega
  have hseg := select_segment_register_pf (pf := 0#52) rfl rfl (modOf m.modrm) (rmOf m.modrm)
    m.sib σ
  have hn : 4 * m.KL = 16 ∨ 4 * m.KL = 32 ∨ 4 * m.KL = 64 := by omega
  simp only [execMemM, h1, run_bind, readReg_run hU.ctrs, faultM_user_ctrs, Bool.false_eq_true,
    ↓reduceIte, hea, Int.toNat_natCast, h15, decide_eq_true hcn, rme08_fetch_run hU hrip _ hib,
    hseg, alignment_checking_enabled_p_run hU]
  rcases hop with h | h | h <;>
  simp only [h, arithMemResult, run_bind, hN,
    load_bytes_runW hU hrip _ hn false (fun h => by cases h)
    hcea f hmem _ (seg_ok _), readReg_run hz, writeReg_run] <;> rfl

/-! ## The cells -/

theorem arithMOp_cases (o : ArithK) :
    arithMOp o = .vprord ∨ arithMOp o = .vpsrld ∨ arithMOp o = .vpternlogd := by
  cases o <;> simp [arithMOp]

theorem arith_bridge (o : ArithK) (w : AvxWidth) (z : RegZmms) (a b : RegMm) (bs1 : List UInt8)
    (imm : BitVec 8) {enc : MEnc} {rex modrm sib : BitVec 8} {M immLen : Nat} :
    arithMemResult ⟨arithMOp o, enc, 4 * 2 ^ Enc.evexLL w, BitVec.ofNat 5 (arithReg o a), rex,
      modrm, sib, M, immLen, BitVec.ofNat 5 (arithV o a b)⟩ (zmmVec z)
      (rbAcc (4 * (4 * 2 ^ Enc.evexLL w)) (fun j => (bs1[j]?.getD 0).toBitVec)
        (4 * (4 * 2 ^ Enc.evexLL w))) imm =
    zmmVec (z.set (vregOf w a) (krArith o w z a b (BitVec.ofInt w.bits (Int.ofBytes bs1)) imm)) := by
  rw [rbAccN_ofBytes]
  cases o <;> cases w <;>
    simp only [arithMemResult, arithMOp, krArith, arithReg, arithV, Enc.evexLL, setZero_zmmVec,
      zmmAt_zmmVec, Nat.reducePow, Nat.reduceMul, BitVec.setWidth_eq]
  all_goals first
    | (rw [← prord_eq]; rfl)
    | (rw [← psrld_eq]; rfl)
    | (rw [← ternaryLogic_eq_pternlogd, ← take_eq_extractLsb', ← take_eq_extractLsb']; rfl)

/-- `vprord`/`vpsrld`/`vpternlogd` with a memory operand, any width, any address-size-64
operand. -/
theorem instrSimM_evexArithM (o : ArithK) (w : AvxWidth) : InstrSimForM Enc.encX
    (fun i => ∃ (a b : RegMm) (mA : AddrExpr) (e : ConstExpr),
      i = .avx .W64 w (evexArithOp o w a b mA e)) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨a, b, mA, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hsh⟩ := encX_evexArith o w hbs
  obtain ⟨m, n, ea0, hxn, hi, him, hop, hKL, h1, hreg, hvv, hMn, h15, hib, hea, hN⟩ :=
    evexMemI_intercept hR hbytes hcan (by rw [hpc]; rfl) (arithReg_lt o a) (arithV_lt o a b)
      (evexLL_lt w) (arithForm o a) (evexLL_bytes w) hok hsh
  rw [evexArith_instrEffect] at hstep
  obtain ⟨-, bs1, hl1, hQ, hC⟩ := loadAvxW_all hstep
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]] at hl1
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  have hnb : 4 * m.KL = w.bytes := by rw [hKL]; cases w <;> rfl
  have hKL' : m.KL = 4 ∨ m.KL = 8 ∨ m.KL = 16 := by rw [hKL]; cases w <;> simp [Enc.evexLL]
  have hrun := execMemM_run_evexArith hR.mode hR.pc.1 hR.regs.2 m
    (hop ▸ arithMOp_cases o) hKL' h1 hea hN (by omega) (by rw [hMn]; exact hcan _ (Nat.le_refl _))
    hib (by rw [hnb]; exact hcw) (fun j => (bs1[j]?.getD 0).toBitVec) (by rw [hnb]; exact hmb)
  have hx2 := xstepM_manualMem hxn hi him hrun
  have himm : BitVec.ofInt 8 (Narrow.immV inferInstance (ctxAt Enc.encX hints k).addr bs e) =
      immByte k e := by
    rw [Narrow.immV, Int64.toInt, ofInt8_toInt_take, hlen]
    rfl
  rw [himm] at hx2
  obtain ⟨op, enc, KL, reg, rex, modrm, sib, M, immLen, vvvv⟩ := m
  simp only at hop hKL hreg hvv hx2 hMn
  subst hop hKL hreg hvv
  rw [arith_bridge o w s.data.zmms a b bs1 (immByte k e)] at hx2
  exact sim_zmm_ripM hR hx2 hQ rfl rfl rfl rfl rfl (by rw [hMn, hlen, hpc]; simp) hC.1

/-- The nine EVEX `vprord`/`vpsrld`/`vpternlogd` memory forms. -/
theorem instrSimM_evexArithMem : InstrSimForM Enc.encX EvexArithMem := by
  refine instrSimM_mono ?_ (instrSimM_or
    (instrSimM_or (instrSimM_evexArithM .prord .W128) (instrSimM_or
      (instrSimM_evexArithM .prord .W256) (instrSimM_evexArithM .prord .W512)))
    (instrSimM_or
      (instrSimM_or (instrSimM_evexArithM .psrld .W128) (instrSimM_or
        (instrSimM_evexArithM .psrld .W256) (instrSimM_evexArithM .psrld .W512)))
      (instrSimM_or (instrSimM_evexArithM .tern .W128) (instrSimM_or
        (instrSimM_evexArithM .tern .W256) (instrSimM_evexArithM .tern .W512)))))
  rintro i ⟨a, b, mA, e, h | h | h | h | h | h | h | h | h⟩ <;> subst h
  · exact .inl (.inl ⟨a, a, mA, e, rfl⟩)
  · exact .inl (.inr (.inl ⟨a, a, mA, e, rfl⟩))
  · exact .inl (.inr (.inr ⟨a, a, mA, e, rfl⟩))
  · exact .inr (.inl (.inl ⟨a, a, mA, e, rfl⟩))
  · exact .inr (.inl (.inr (.inl ⟨a, a, mA, e, rfl⟩)))
  · exact .inr (.inl (.inr (.inr ⟨a, a, mA, e, rfl⟩)))
  · exact .inr (.inr (.inl ⟨a, b, mA, e, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨a, b, mA, e, rfl⟩)))
  · exact .inr (.inr (.inr (.inr ⟨a, b, mA, e, rfl⟩)))

end KrakenRefinement.Manual
