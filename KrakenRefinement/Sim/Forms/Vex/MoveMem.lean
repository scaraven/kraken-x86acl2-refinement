import KrakenRefinement.Sim.Forms.Vex.Move
import KrakenRefinement.Sim.Forms.Vex.DecodeMem
import KrakenRefinement.Sim.Forms.Sse.MoveMem
import KrakenRefinement.Model.Forms.Vex.MoveMem

/-!
# C-1 `vmovups`/`vmovdqu` with a memory operand (EXTEND-ABC §1.5)

`vmovups` (`VEX.0F 10`/`11`) and `vmovdqu` (`VEX.F3.0F 6F`/`7F`) between a vector register and
the bytes at `[b + e]` or `[b + x*s + e]` (address size 64), under `Enc.encX`:

* `VexMovLoad`: `xmm ← [m]` (16 bytes) and `ymm ← [m]` (32 bytes), the load opcode;
* `VexMovStore`: `[m] ← xmm` (16 bytes), the store opcode.

The ymm stores `[m] ← ymm` are not here: until round 4 stage P4 the model stored only the low 16
of their 32 bytes (issue I-7, `Ext/VexI7.lean`); since the translator fix they are the batch
`S_vexStoreY` (`Sim/Forms/VexStoreY.lean`).

Neither side checks alignment: Kraken's `vmovups`/`vmovdqu` call `loadAvx`/`storeAvx` without
`checkAlign`, the model's handlers pass `inst_ac? = false`. Kraken writes a loaded value with
`setAvx` (bits from 128 or 256 up cleared), the model with register type 2/3 (the same). The
model's store first reads its 16 destination bytes; they are in Kraken's data memory (otherwise
`storeAvx` is `unimplemented`, `False`), so `MemAgree` makes that read succeed.

`instrSim_vexLoadRowX`, `instrSim_vexLoadRowY` and `instrSim_vexStoreRowX` are the proofs for
one mnemonic at one width; `instrSim_vexMovLoad`, `instrSim_vexMovStore` the rows together.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Vex
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Sse

namespace KrakenRefinement.Sim.Vex

/-! ## The forms -/

/-- The memory operand `[b + e]` or `[b + x*s + e]`, at any vector width. -/
abbrev memV {w : AvxWidth} (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr) : AvxRegOrMem w :=
  .mem ⟨some (.reg b), ix, e⟩

/-- `vmovups` or `vmovdqu` from memory to an xmm or ymm register (address size 64). -/
def VexMovLoad (i : Instr) : Prop :=
  ∃ (a : RegMm) (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr),
    i = .avx .W64 .W128 (.vmovups (.avx (.xmm a)) (memV b ix e)) ∨
    i = .avx .W64 .W128 (.vmovdqu (.avx (.xmm a)) (memV b ix e)) ∨
    i = .avx .W64 .W256 (.vmovups (.avx (.ymm a)) (memV b ix e)) ∨
    i = .avx .W64 .W256 (.vmovdqu (.avx (.ymm a)) (memV b ix e))

/-- `vmovups` or `vmovdqu` from an xmm register to memory (address size 64). Not the ymm
stores (I-7). -/
def VexMovStore (i : Instr) : Prop :=
  ∃ (a : RegMm) (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr),
    i = .avx .W64 .W128 (.vmovups (memV b ix e) (.avx (.xmm a))) ∨
    i = .avx .W64 .W128 (.vmovdqu (memV b ix e) (.avx (.xmm a)))

/-! ## Encoding -/

/-- The bytes of `VEX.L.pp.0F opc /r` with `reg` in ModRM.reg and the memory operand
`[b + ix + e]`. -/
theorem enc_vexMem {L : Labels} {ad : Int64} {vh : Enc.VexHint} {l : Bool} {pp : Nat}
    {opc : UInt8} {reg : Nat} {ch : Enc.Choice} {b : Reg64} {ix : Option AddrIndex}
    {e : ConstExpr} {bs : List UInt8}
    (he : (Enc.memMod .W64 ch ⟨some (.reg b), ix, e⟩ >>= fun m =>
      some (Enc.vexForms vh 1 false 0 l pp opc reg m)) >>= Enc.firstFit L ad = some bs) :
    IxOk ix ∧ AShape L ad (Enc.vexPrefix vh.vex3 (decide (8 ≤ reg)) (ixX ix)
      (decide (8 ≤ Enc.regNum b)) 1 false 0 l pp ++ [opc]) reg b ix e [] bs := by
  have key : ∀ X, Enc.memMod .W64 ch ⟨some (.reg b), ix, e⟩ =
      some (Enc.Mod.mk X (decide (8 ≤ Enc.regNum b)) false false [] fun r =>
        (Enc.dispCands .W64 ch (Enc.regNum b % 8 != 5) e).map fun y =>
          Enc.Piece.lit (Enc.modrm y.1 r (rmB b ix)) :: (Enc.lits (sibB b ix) ++ y.2)) →
      X = ixX ix → AShape L ad (Enc.vexPrefix vh.vex3 (decide (8 ≤ reg)) (ixX ix)
        (decide (8 ≤ Enc.regNum b)) 1 false 0 l pp ++ [opc]) reg b ix e [] bs := by
    intro X hm hX
    subst hX
    rw [hm] at he
    simp only [Option.bind_eq_bind, Option.bind_some, Enc.vexForms, List.nil_append] at he
    obtain ⟨T, hT, hc⟩ := ff_shape (tl := []) he
    obtain rfl := tail_nil hT
    unfold AShape CShape
    rcases hc with ⟨h1, h2, h3⟩ | hc | hc
    · exact Or.inl ⟨h1, h2, by simpa using h3⟩
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr hc)
  cases ix with
  | none => exact ⟨trivial, key _ (memMod_bd _ _ _) rfl⟩
  | some ai =>
    obtain ⟨x, s⟩ := ai
    by_cases hx : x = .rsp
    · subst hx; simp [Enc.memMod] at he
    · exact ⟨hx, key _ (memMod_bi _ _ _ _ _ hx) rfl⟩

/-- The bytes of a VEX load `ctor a ← [b + ix + e]`. -/
theorem enc_vexLoadMem {L : Labels} {ad : Int64} {pp : Nat} {ld st : UInt8} {w : AvxWidth}
    {l : Bool} (hl : Enc.vexL w = some l) (ctor : RegMm → AvxReg w)
    (hnum : ∀ r n, Enc.vecNum (ctor r) = some n → n = Enc.mmNum r ∧ n < 16)
    {h : Enc.HintX} {a : RegMm} {b : Reg64} {ix : Option AddrIndex} {e : ConstExpr}
    {bs : List UInt8}
    (he : Enc.vexMove pp ld st .W64 h (.avx (ctor a)) (memV b ix e) >>= Enc.firstFit L ad =
      some bs) :
    Enc.mmNum a < 16 ∧ IxOk ix ∧ AShape L ad (Enc.vexPrefix h.2.vex3 (decide (8 ≤ Enc.mmNum a))
      (ixX ix) (decide (8 ≤ Enc.regNum b)) 1 false 0 l pp ++ [ld]) (Enc.mmNum a) b ix e [] bs := by
  simp only [Enc.vexMove, hl, Option.bind_eq_bind, Option.bind_some] at he
  cases hv : Enc.vecNum (ctor a) with
  | none => simp [hv] at he
  | some n =>
    obtain ⟨rfl, h16⟩ := hnum a n hv
    simp only [hv, Option.bind_some] at he
    exact ⟨h16, enc_vexMem he⟩

/-- The bytes of a VEX store `[b + ix + e] ← ctor a`. -/
theorem enc_vexStoreMem {L : Labels} {ad : Int64} {pp : Nat} {ld st : UInt8} {w : AvxWidth}
    {l : Bool} (hl : Enc.vexL w = some l) (ctor : RegMm → AvxReg w)
    (hnum : ∀ r n, Enc.vecNum (ctor r) = some n → n = Enc.mmNum r ∧ n < 16)
    {h : Enc.HintX} {a : RegMm} {b : Reg64} {ix : Option AddrIndex} {e : ConstExpr}
    {bs : List UInt8}
    (he : Enc.vexMove pp ld st .W64 h (memV b ix e) (.avx (ctor a)) >>= Enc.firstFit L ad =
      some bs) :
    Enc.mmNum a < 16 ∧ IxOk ix ∧ AShape L ad (Enc.vexPrefix h.2.vex3 (decide (8 ≤ Enc.mmNum a))
      (ixX ix) (decide (8 ≤ Enc.regNum b)) 1 false 0 l pp ++ [st]) (Enc.mmNum a) b ix e [] bs := by
  simp only [Enc.vexMove, hl, Option.bind_eq_bind, Option.bind_some] at he
  cases hv : Enc.vecNum (ctor a) with
  | none => simp [hv] at he
  | some n =>
    obtain ⟨rfl, h16⟩ := hnum a n hv
    simp only [hv, Option.bind_some] at he
    exact ⟨h16, enc_vexMem he⟩

/-! ## Kraken's 32-byte load -/

theorem loadAvx_all256 {d : MachineData} {addr : BitVec 64}
    {ret : BitVec 256 → MachineData → Effects} {P : MachineState → Prop}
    (h : (d.loadAvx addr .W256 ret false).All P) :
    ∃ bs, Mem.loadBytes d.dmem addr 32 = some bs ∧
      (ret (BitVec.ofInt 256 (Int.ofBytes bs)) d).All P := by
  unfold MachineData.loadAvx at h
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Effects.All_require_read_access] at h
  simp only [Mem.loadInt] at h
  cases hl : Mem.loadBytes d.dmem addr 32 with
  | none => simp [hl, Effects.All] at h
  | some bs => exact ⟨bs, rfl, by simpa [hl] using h⟩

/-- The converse of `loadAvx_all256`, for non-vacuity witnesses. -/
theorem loadAvx_intro256 {d : MachineData} {addr : BitVec 64}
    {ret : BitVec 256 → MachineData → Effects} {P : MachineState → Prop} {bs : List UInt8}
    (hl : Mem.loadBytes d.dmem addr 32 = some bs)
    (h : (ret (BitVec.ofInt 256 (Int.ofBytes bs)) d).All P) :
    (d.loadAvx addr .W256 ret false).All P := by
  unfold MachineData.loadAvx
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Effects.All_require_read_access,
    Mem.loadInt]
  rw [show (32 : Nat) = AvxWidth.W256.bytes from rfl] at hl
  simp only [hl, Option.map_some]
  exact h

/-! ## Kraken's effects -/

section Kraken
variable [Host] (k : Nat) (a : RegMm) (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr)
  (dat : MachineData) (P : MachineState → Prop)

/-- Kraken's VEX.128 load of `xmm a` from `[b + ix + e]`: bits 128-511 cleared. -/
abbrev vloadEffX : Effects :=
  dat.loadAvx (krAddrIx dat.regs b ix e (rngOf k)) .W128
    (fun v d' => .done ⟨{ d' with zmms := d'.zmms.set512 a (v.zeroExtend 512) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) false

/-- Kraken's VEX.256 load of `ymm a` from `[b + ix + e]`: bits 256-511 cleared. -/
abbrev vloadEffY : Effects :=
  dat.loadAvx (krAddrIx dat.regs b ix e (rngOf k)) .W256
    (fun v d' => .done ⟨{ d' with zmms := d'.zmms.set512 a (v.zeroExtend 512) },
      Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩) false

theorem vmovupsLoadX_eff : (instrEffect k (.avx .W64 .W128
    (.vmovups (.avx (.xmm a)) (memV b ix e))) dat).All P ↔ (vloadEffX k a b ix e dat).All P :=
  Iff.rfl
theorem vmovdquLoadX_eff : (instrEffect k (.avx .W64 .W128
    (.vmovdqu (.avx (.xmm a)) (memV b ix e))) dat).All P ↔ (vloadEffX k a b ix e dat).All P :=
  Iff.rfl
theorem vmovupsLoadY_eff : (instrEffect k (.avx .W64 .W256
    (.vmovups (.avx (.ymm a)) (memV b ix e))) dat).All P ↔ (vloadEffY k a b ix e dat).All P :=
  Iff.rfl
theorem vmovdquLoadY_eff : (instrEffect k (.avx .W64 .W256
    (.vmovdqu (.avx (.ymm a)) (memV b ix e))) dat).All P ↔ (vloadEffY k a b ix e dat).All P :=
  Iff.rfl
theorem vmovupsStoreX_eff : (instrEffect k (.avx .W64 .W128
    (.vmovups (memV b ix e) (.avx (.xmm a)))) dat).All P ↔ (storeEff k a b ix e dat false).All P :=
  Iff.rfl
theorem vmovdquStoreX_eff : (instrEffect k (.avx .W64 .W128
    (.vmovdqu (memV b ix e) (.avx (.xmm a)))) dat).All P ↔ (storeEff k a b ix e dat false).All P :=
  Iff.rfl

end Kraken

/-! ## The model's register file after a load -/

theorem vecLoad_zmmVec [SailChoice] (σ : XState) (z : RegZmms) (a : RegMm)
    (ha : Enc.mmNum a < 16) {B : Nat} (v : BitVec B) (x : BitVec 64) :
    vecLoad σ (zmmVec z) (BitVec.ofNat 4 (Enc.mmNum a)) v x =
      { σ with
        regs := (σ.regs.insert .zmms (zmmVec (z.set512 a (v.zeroExtend 512)))).insert .rip x } := by
  have ea : (BitVec.ofNat 4 (Enc.mmNum a)).toNat = mmIdx a := by
    rw [mmIdx_eq, BitVec.toNat_ofNat]; omega
  simp only [vecLoad, zmmVec_set512, ea, Sail.BitVec.zeroExtend]

theorem setWidth_zeroExtend_128 (v : BitVec 128) :
    (Sail.BitVec.zeroExtend v 256).setWidth 128 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Sail.BitVec.zeroExtend, hi]

/-! ## The VEX decode, the dispatch and the exception check of a move with a memory operand -/

section Common
variable [SailChoice]

/-- Fetch, decode, dispatch and exception check of a VEX move (`10`/`11`/`6F`/`7F`, map 1,
W = 0, vvvv = 0) with the memory operand `[b + ix + e]` and the register `reg` in ModRM.reg, up
to the handler `f` (load for `10`/`6F`, store for `11`/`7F`). -/
theorem vexMov_mem_front {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {L : Labels} {ad : Int64} {vex3 : Bool} {l : Bool}
    {pp : Nat} {opc : UInt8} {reg : Nat} {b : Reg64} {ix : Option AddrIndex} {e : ConstExpr}
    {bs : List UInt8} (hop : opc = 0x10 ∧ pp = 0 ∨ opc = 0x11 ∧ pp = 0 ∨ opc = 0x6F ∧ pp = 2 ∨
      opc = 0x7F ∧ pp = 2) (hreg : reg < 16) (hok : IxOk ix)
    (hsh : AShape L ad (Enc.vexPrefix vex3 (decide (8 ≤ reg)) (ixX ix)
      (decide (8 ≤ Enc.regNum b)) 1 false 0 l pp ++ [opc]) reg b ix e [] bs)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) {kr : Reg64s}
    (hregs : ∀ q, gprGet? σ.regs q = some (kr.get64 q)) :
    ∃ M n pf vp d modrm sb, n ≤ 4 ∧ M + n = bs.length ∧ M + n ≤ 15 ∧
      _get_prefixes_adr pf = 0 ∧ _get_prefixes_seg pf = 0 ∧
      d.Holds vp ∧ DecOf d (decide (8 ≤ reg)) (ixX ix) (decide (8 ≤ Enc.regNum b)) false 0 l pp ∧
      _get_modr_m_mod modrm ≠ 3#2 ∧
      reg_index (_get_modr_m_reg modrm) (bits_of_int d.rex 8) 2#2 = BitVec.ofNat 4 reg ∧
      (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 M).setWidth 48)
        (bits_of_int d.rex 8) (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sb 0#3).run σ =
        .ok (@krAddrIx L kr b ix e ⟨ad, ad + Int64.ofNat bs.length⟩, (n : Int)) σ ∧
      (x86_fetch_decode_execute ()).run σ =
        ((if opc = 0x10 ∨ opc = 0x6F then x86_vmovups_vmovupd_vmovdqu_vex_a
          else x86_vmovups_vmovupd_vmovdqu_vex_b) .Mode_64bit (pc.setWidth 48)
          ((pc + BitVec.ofNat 64 M).setWidth 48) pf 0#8 vp opc.toBitVec modrm sb).run σ := by
  obtain ⟨⟨t, ht⟩, -, -⟩ := cshape_split hsh
  have hpp4 : pp < 4 := by
    rcases hop with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have hop77 : opc.toBitVec ≠ 0x77#8 := by
    rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have hPl : (Enc.vexPrefix vex3 (decide (8 ≤ reg)) (ixX ix) (decide (8 ≤ Enc.regNum b)) 1 false
      0 l pp ++ [opc]).length ≤ 4 := by
    rw [vexPrefix_eq]; split <;> simp
  have hbl : (Enc.vexPrefix vex3 (decide (8 ≤ reg)) (ixX ix) (decide (8 ≤ Enc.regNum b)) 1 false
      0 l pp ++ [opc]).length ≤ bs.length := by rw [ht]; simp
  obtain ⟨pf, vp, d, hadr, hseg, hlck, hd, hdo, hdec⟩ := decode_vex_m h hrip (.inl rfl)
    (by decide : 0 < 16) hpp4 ⟨t, by rw [ht]⟩ hb (fun j hj => hc j (by omega)) hop77
  obtain ⟨-, hR2, hX1, hB0⟩ := rex_bits d
  have hB : logbitp_bits 0 (bits_of_int d.rex 8) = decide (8 ≤ Enc.regNum b) := by
    rw [hB0, hdo.b, vbit_not_beq]
  have hX : logbitp_bits 1 (bits_of_int d.rex 8) = ixX ix := by
    rw [hX1, hdo.x, vbit_not_beq]
  obtain ⟨md, sN, n, sb, -, hn, hmbm, hsib, hmod3, -, hregf, hl, hea⟩ :=
    operand_ix h hrip hsh hb hc (bits_of_int d.rex 8) hB hX hok hregs
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  simp only [List.length_nil, Nat.add_zero] at hl
  have hfde := hdec sN (fun j hj => hc j (by omega)) hmbm hsib
  rw [ite_eq_left_of_eq_true _ _ (eq_self 1), dispatch_vmov .Mode_64bit _ _ pf 0#8 vp _ sb hd hdo.vvvv opc.toBitVec
    (BitVec.ofNat 2 pp) (by
      rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) hdo.pp,
    run_bind, Model.Sse.chk_exc_legacy_run h _ (by decide) _ hlck] at hfde
  refine ⟨_, n, pf, vp, d, _, sb, hn, hl.symm, by omega, hadr, hseg, hd, hdo, hmod3, ?_,
    hea _ rfl, ?_⟩
  · rw [hregf]
    exact regIdx_vec reg hreg (by rw [show BitVec.toNatInt (2#2) = 2 from rfl, hR2, hdo.r,
      vbit_not_beq])
  · rw [hfde]
    rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp

end Common

/-! ## One row: a mnemonic at one width in one direction -/

section Rows

/-- The simulation of the xmm load form of one mnemonic `mk` (pp, load opcode `ld`). -/
theorem instrSim_vexLoadRowX (mk : AvxRegOrMem .W128 → AvxRegOrMem .W128 → AvxOperation .W128)
    (pp : Nat) (ld st : UInt8) (hop : ld = 0x10 ∧ pp = 0 ∨ ld = 0x6F ∧ pp = 2)
    (henc : ∀ aw h d s, Enc.avxForms aw h (mk d s) = Enc.vexMove pp ld st aw h d s)
    (heff : ∀ [Host] k a b ix e dat P, (instrEffect k (.avx .W64 .W128
      (mk (.avx (.xmm a)) (memV b ix e))) dat).All P ↔ (vloadEffX k a b ix e dat).All P) :
    InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (b : Reg64) (ix : Option AddrIndex)
      (e : ConstExpr), i = .avx .W64 .W128 (mk (.avx (.xmm a)) (memV b ix e))) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨a, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := encX_avx hbs
  erw [henc] at hbs'
  obtain ⟨ha, hok, hsh⟩ := enc_vexLoadMem rfl AvxReg.xmm (fun _ _ => vecNum_xmm) hbs'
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
    hfde⟩ := vexMov_mem_front hm hrip (opc := ld)
      (by rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) ha hok hsh hbytes hcan hR.regs.1
  rw [ite_eq_left_of_eq_true _ _ (by rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp)] at hfde
  have e16 : (if vbit false = 1#1 then 32 else 16 : Nat) = 16 := by decide
  have hrun := vmov_a_mem_run (rex := 0#8) (op := ld.toBitVec) hm M n hn hM15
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
theorem instrSim_vexLoadRowY (mk : AvxRegOrMem .W256 → AvxRegOrMem .W256 → AvxOperation .W256)
    (pp : Nat) (ld st : UInt8) (hop : ld = 0x10 ∧ pp = 0 ∨ ld = 0x6F ∧ pp = 2)
    (henc : ∀ aw h d s, Enc.avxForms aw h (mk d s) = Enc.vexMove pp ld st aw h d s)
    (heff : ∀ [Host] k a b ix e dat P, (instrEffect k (.avx .W64 .W256
      (mk (.avx (.ymm a)) (memV b ix e))) dat).All P ↔ (vloadEffY k a b ix e dat).All P) :
    InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (b : Reg64) (ix : Option AddrIndex)
      (e : ConstExpr), i = .avx .W64 .W256 (mk (.avx (.ymm a)) (memV b ix e))) := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨a, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  have hbs' := encX_avx hbs
  erw [henc] at hbs'
  obtain ⟨ha, hok, hsh⟩ := enc_vexLoadMem rfl AvxReg.ymm (fun _ _ => vecNum_ymm) hbs'
  rw [heff] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := loadAvx_all256 hstep
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]] at hl1
  rw [← hlen] at hstep
  obtain ⟨hQ, hC⟩ := hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  have hz := hR.regs.2
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  obtain ⟨M, n, pf, vp, d, modrm, sb, hn, hMn, hM15, hadr, hseg, hd, hdo, hmod3, hregi, hea,
    hfde⟩ := vexMov_mem_front hm hrip (opc := ld)
      (by rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) ha hok hsh hbytes hcan hR.regs.1
  rw [ite_eq_left_of_eq_true _ _ (by rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp)] at hfde
  have e32 : (if vbit true = 1#1 then 32 else 16 : Nat) = 32 := by decide
  have hrun := vmov_a_mem_run (rex := 0#8) (op := ld.toBitVec) hm M n hn hM15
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
theorem instrSim_vexStoreRowX (mk : AvxRegOrMem .W128 → AvxRegOrMem .W128 → AvxOperation .W128)
    (pp : Nat) (ld st : UInt8) (hop : st = 0x11 ∧ pp = 0 ∨ st = 0x7F ∧ pp = 2)
    (henc : ∀ aw h d s, Enc.avxForms aw h (mk d s) = Enc.vexMove pp ld st aw h d s)
    (heff : ∀ [Host] k a b ix e dat P, (instrEffect k (.avx .W64 .W128
      (mk (memV b ix e) (.avx (.xmm a)))) dat).All P ↔ (storeEff k a b ix e dat false).All P) :
    InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (b : Reg64) (ix : Option AddrIndex)
      (e : ConstExpr), i = .avx .W64 .W128 (mk (memV b ix e) (.avx (.xmm a)))) := by
  intro _ _ hints k i s σ Q hk hS he hpc hE hR hstep
  obtain ⟨a, b, ix, e, rfl⟩ := hS
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc hE hR
  have hbs' := encX_avx hbs
  erw [henc] at hbs'
  obtain ⟨ha, hok, hsh⟩ := enc_vexStoreMem rfl AvxReg.xmm (fun _ _ => vecNum_xmm) hbs'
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
    hfde⟩ := vexMov_mem_front hm hrip (opc := st)
      (by rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) ha hok hsh hbytes hcan hR.regs.1
  rw [ite_eq_right_of_eq_false _ _ (by rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide)] at hfde
  have hrun := vmov_b_mem_run (rex := 0#8) (op := st.toBitVec) hm hrip M n hn hM15
    (fun j hj => hcan j (by omega)) hadr hseg hd
    (by rw [hdo.l]; rfl) hmod3 hea (fun j hj => hcw j (by omega))
    (fun j => (bs1[j]?.getD 0).toBitVec) hmb hz
  rw [hregi, xmmVal_zmmVec _ a ha, hMn] at hrun
  rw [show rngOf k = ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat bs.length⟩ by rw [hlen]]
    at hQ hC
  exact sim_store16_rip hR hE (mem_of_loadBytesN hl1) (hfde.trans hrun) hQ rfl rfl rfl
    rfl rfl (by rw [hpc]; generalize bs.length = L; simp) hC.1

end Rows

/-! ## The six rows -/

theorem instrSim_vmovupsLoadX : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (b : Reg64)
    (ix : Option AddrIndex) (e : ConstExpr),
      i = .avx .W64 .W128 (.vmovups (.avx (.xmm a)) (memV b ix e))) :=
  instrSim_vexLoadRowX .vmovups 0 0x10 0x11 (.inl ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl)
    (fun k a b ix e dat P => vmovupsLoadX_eff k a b ix e dat P)

theorem instrSim_vmovdquLoadX : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (b : Reg64)
    (ix : Option AddrIndex) (e : ConstExpr),
      i = .avx .W64 .W128 (.vmovdqu (.avx (.xmm a)) (memV b ix e))) :=
  instrSim_vexLoadRowX .vmovdqu 2 0x6F 0x7F (.inr ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl)
    (fun k a b ix e dat P => vmovdquLoadX_eff k a b ix e dat P)

theorem instrSim_vmovupsLoadY : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (b : Reg64)
    (ix : Option AddrIndex) (e : ConstExpr),
      i = .avx .W64 .W256 (.vmovups (.avx (.ymm a)) (memV b ix e))) :=
  instrSim_vexLoadRowY .vmovups 0 0x10 0x11 (.inl ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl)
    (fun k a b ix e dat P => vmovupsLoadY_eff k a b ix e dat P)

theorem instrSim_vmovdquLoadY : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (b : Reg64)
    (ix : Option AddrIndex) (e : ConstExpr),
      i = .avx .W64 .W256 (.vmovdqu (.avx (.ymm a)) (memV b ix e))) :=
  instrSim_vexLoadRowY .vmovdqu 2 0x6F 0x7F (.inr ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl)
    (fun k a b ix e dat P => vmovdquLoadY_eff k a b ix e dat P)

theorem instrSim_vmovupsStoreX : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (b : Reg64)
    (ix : Option AddrIndex) (e : ConstExpr),
      i = .avx .W64 .W128 (.vmovups (memV b ix e) (.avx (.xmm a)))) :=
  instrSim_vexStoreRowX .vmovups 0 0x10 0x11 (.inl ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl)
    (fun k a b ix e dat P => vmovupsStoreX_eff k a b ix e dat P)

theorem instrSim_vmovdquStoreX : InstrSimFor Enc.encX (fun i => ∃ (a : RegMm) (b : Reg64)
    (ix : Option AddrIndex) (e : ConstExpr),
      i = .avx .W64 .W128 (.vmovdqu (memV b ix e) (.avx (.xmm a)))) :=
  instrSim_vexStoreRowX .vmovdqu 2 0x6F 0x7F (.inr ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl)
    (fun k a b ix e dat P => vmovdquStoreX_eff k a b ix e dat P)

/-- The VEX moves from memory to an xmm or ymm register. -/
theorem instrSim_vexMovLoad : InstrSimFor Enc.encX VexMovLoad := by
  refine instrSim_mono (fun i hi => ?_) (instrSim_or instrSim_vmovupsLoadX (instrSim_or
    instrSim_vmovdquLoadX (instrSim_or instrSim_vmovupsLoadY instrSim_vmovdquLoadY)))
  obtain ⟨a, b, ix, e, h | h | h | h⟩ := hi
  · exact .inl ⟨a, b, ix, e, h⟩
  · exact .inr (.inl ⟨a, b, ix, e, h⟩)
  · exact .inr (.inr (.inl ⟨a, b, ix, e, h⟩))
  · exact .inr (.inr (.inr ⟨a, b, ix, e, h⟩))

/-- The VEX moves from an xmm register to memory. -/
theorem instrSim_vexMovStore : InstrSimFor Enc.encX VexMovStore := by
  refine instrSim_mono (fun i hi => ?_) (instrSim_or instrSim_vmovupsStoreX
    instrSim_vmovdquStoreX)
  obtain ⟨a, b, ix, e, h | h⟩ := hi
  · exact .inl ⟨a, b, ix, e, h⟩
  · exact .inr ⟨a, b, ix, e, h⟩

end KrakenRefinement.Sim.Vex
