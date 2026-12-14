import KrakenRefinement.Manual.Sim.Disp8N

/-!
# Stage P3, pass 2: the EVEX memory forms' bytes and their decoding

* `enc_evexMemL`: the bytes of `Enc.evexMemForms` over `Enc.memMod .W64 .long`: stage S7's operand
  bytes (`GShape`) after the head `Enc.evexMemHead`, and ModRM.mod ≠ 01 (a base register always
  takes a 32-bit displacement);
* `enc_evexMemN`: the bytes of `Enc.evexMemForms` over `Enc.memModN N .W64 ch`, the encoder's
  operand (`NShape`: as `enc_evexMemL`, or ModRM.mod = 01 with `disp8*N`);
* `decode_evexMem`: on those bytes `decodeM` finds nothing (ModRM.mod ≠ 11) and `decodeMemM`
  returns the memory form (`decodeEvexMem`): the operation, `KL = 4·2^L'L`, the register number
  (with EVEX.R̄ and R̄'), the REX-layout byte of EVEX.R̄X̄B̄, ModRM, SIB.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Sim KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.AddrAny

namespace KrakenRefinement.Manual

/-! ## Encoding -/

/-- The bytes of `Enc.evexMemForms map pp LL opc reg` over `Enc.memMod .W64 .long A`. -/
theorem enc_evexMemL {L : Labels} {ad : Int64} {map pp LL : Nat} {opc : UInt8} {reg : Nat}
    {A : AddrExpr} {bs : List UInt8}
    (he : (Enc.memMod .W64 .long A >>= fun m =>
      some (Enc.evexMemForms map pp LL opc reg m)) >>= Enc.firstFit L ad = some bs) :
    AOk A ∧ GShape L ad (Enc.evexMemHead map pp LL opc reg (ixX A.idx) (baseB A)) reg A [] bs ∧
      ∃ md rm, md ≠ 1 ∧ md < 4 ∧ bs[5]? = some (Enc.modrm md reg rm) := by
  have hH : ∀ x b, (Enc.evexMemHead map pp LL opc reg x b).length = 5 := fun _ _ => rfl
  obtain ⟨base, ix, e⟩ := A
  match base with
  | some (.reg b) =>
    have key : ∀ X, Enc.memMod .W64 .long ⟨some (.reg b), ix, e⟩ =
        some (Enc.Mod.mk X (decide (8 ≤ Enc.regNum b)) false false [] fun r =>
          (Enc.dispCands .W64 .long (Enc.regNum b % 8 != 5) e).map fun y =>
            Enc.Piece.lit (Enc.modrm y.1 r (rmB b ix)) :: (Enc.lits (sibB b ix) ++ y.2)) →
        X = ixX ix → GShape L ad (Enc.evexMemHead map pp LL opc reg (ixX ix)
          (baseB ⟨some (.reg b), ix, e⟩)) reg ⟨some (.reg b), ix, e⟩ [] bs ∧
          ∃ md rm, md ≠ 1 ∧ md < 4 ∧ bs[5]? = some (Enc.modrm md reg rm) := by
      intro X hm hX
      subst hX
      rw [hm] at he
      simp only [Option.bind_eq_bind, Option.bind_some, Enc.evexMemForms, Enc.dispCands,
        List.map_cons, List.map_nil, List.nil_append] at he
      obtain ⟨T, hT, hs, hv⟩ := ff_one1 (H := Enc.evexMemHead map pp LL opc reg (ixX ix)
        (decide (8 ≤ Enc.regNum b))) (S := sibB b ix) (tl := []) (by simpa using he)
      obtain rfl := tail_nil hT
      refine ⟨Or.inr (Or.inr ⟨hs, by simpa [Enc.dispFits, Enc.dispVal] using hv⟩),
        2, rmB b ix, by decide, by decide, ?_⟩
      rw [hs, List.getElem?_append_right (by rw [hH]; omega), hH]
      rfl
    cases ix with
    | none =>
      obtain ⟨h1, h2⟩ := key _ (memMod_bd _ _ _) rfl
      exact ⟨⟨trivial, fun h => by cases h⟩, h1, h2⟩
    | some ai =>
      obtain ⟨x, s⟩ := ai
      by_cases hx : x = .rsp
      · subst hx; simp [Enc.memMod] at he
      · obtain ⟨h1, h2⟩ := key _ (memMod_bi _ _ _ _ _ hx) rfl
        exact ⟨⟨hx, fun h => by cases h⟩, h1, h2⟩
  | some .rip =>
    cases ix with
    | some ai => simp [Enc.memMod] at he
    | none =>
      rw [memMod_rip] at he
      simp only [Option.bind_eq_bind, Option.bind_some, Enc.evexMemForms, List.map_cons,
        List.map_nil, List.nil_append] at he
      obtain ⟨T, hT, hs, hv⟩ := ff_one1 (H := Enc.evexMemHead map pp LL opc reg false false)
        (S := []) (tl := []) (by simpa [Enc.lits] using he)
      obtain rfl := tail_nil hT
      refine ⟨⟨trivial, fun _ => rfl⟩, by simpa [GShape] using ⟨hs, hv⟩, 0, 5, by decide,
        by decide, ?_⟩
      rw [hs, List.getElem?_append_right (by rw [hH]; omega), hH]
      rfl
  | none =>
    have hok : IxOk ix := by
      cases ix with
      | none => trivial
      | some ai =>
        obtain ⟨x, s⟩ := ai
        by_cases hx : x = .rsp
        · subst hx; simp [Enc.memMod] at he
        · exact hx
    rw [memMod_nobase _ _ _ hok] at he
    simp only [Option.bind_eq_bind, Option.bind_some, Enc.evexMemForms, List.map_cons,
      List.map_nil, List.nil_append] at he
    obtain ⟨T, hT, hs, hv⟩ := ff_one1 (H := Enc.evexMemHead map pp LL opc reg (ixX ix) false)
      (S := [sibN ix]) (tl := []) (by simpa [Enc.lits] using he)
    obtain rfl := tail_nil hT
    refine ⟨⟨hok, fun h => by cases h⟩, ⟨by simpa [baseB] using hs, by
      simpa [Enc.dispFits, Enc.dispVal] using hv⟩, 0, 4, by decide, by decide, ?_⟩
    rw [hs, List.getElem?_append_right (by rw [hH]; omega), hH]
    rfl

/-- The bytes of `Enc.evexMemForms map pp LL opc reg` over `Enc.memModN N .W64 ch A`. -/
theorem enc_evexMemN {L : Labels} {ad : Int64} {map pp LL : Nat} {opc : UInt8} {reg : Nat}
    {N : Nat} {ch : Enc.Choice} {A : AddrExpr} {bs : List UInt8}
    (he : (Enc.memModN N .W64 ch A >>= fun m =>
      some (Enc.evexMemForms map pp LL opc reg m)) >>= Enc.firstFit L ad = some bs) :
    AOk A ∧
      NShape L ad (Enc.evexMemHead map pp LL opc reg (ixX A.idx) (baseB A)) reg N A [] bs := by
  obtain ⟨base, ix, e⟩ := A
  match base with
  | some (.reg b) =>
    have key : ∀ X, Enc.memModN N .W64 ch ⟨some (.reg b), ix, e⟩ =
        some (Enc.Mod.mk X (decide (8 ≤ Enc.regNum b)) false false [] fun r =>
          (Enc.dispCandsN N .W64 ch (Enc.regNum b % 8 != 5) e).map fun y =>
            Enc.Piece.lit (Enc.modrm y.1 r (rmB b ix)) :: (Enc.lits (sibB b ix) ++ y.2)) →
        X = ixX ix → NShape L ad (Enc.evexMemHead map pp LL opc reg (ixX ix)
          (baseB ⟨some (.reg b), ix, e⟩)) reg N ⟨some (.reg b), ix, e⟩ [] bs := by
      intro X hm hX
      subst hX
      rw [hm] at he
      have hf : Enc.firstFit L ad (((Enc.dispCandsN N .W64 ch (Enc.regNum b % 8 != 5) e).map
          fun y => Enc.Piece.lit (Enc.modrm y.1 reg (rmB b ix)) ::
            (Enc.lits (sibB b ix) ++ y.2)).map
            fun body => Enc.lits (Enc.evexMemHead map pp LL opc reg (ixX ix)
              (decide (8 ≤ Enc.regNum b))) ++ body ++ []) = some bs := by
        simpa [Enc.evexMemForms] using he
      obtain ⟨T, hT, hc⟩ := ff_shapeN hf
      obtain rfl := tail_nil hT
      rcases hc with ⟨h1, h2, h3⟩ | ⟨c, hc1, hc2, hv, hbs⟩ | ⟨h1, h2⟩
      · refine Or.inl ⟨Or.inl ⟨h1, h2, by simpa using h3⟩, 0, rmB b ix, by decide, by decide,
          ?_⟩
        rw [h1]
        rfl
      · exact Or.inr ⟨b, c, rfl, hc1, hc2, hv, hbs⟩
      · refine Or.inl ⟨Or.inr (Or.inr ⟨h1, h2⟩), 2, rmB b ix, by decide, by decide, ?_⟩
        rw [h1]
        rfl
    cases ix with
    | none =>
      exact ⟨⟨trivial, fun h => by cases h⟩, key _ (memModN_bd _ _ _ _) rfl⟩
    | some ai =>
      obtain ⟨x, s⟩ := ai
      by_cases hx : x = .rsp
      · subst hx; simp [Enc.memModN] at he
      · exact ⟨⟨hx, fun h => by cases h⟩, key _ (memModN_bi _ _ _ _ _ _ hx) rfl⟩
  | some .rip =>
    rw [memModN_eq_long N ch _ (fun _ h => by cases h)] at he
    obtain ⟨hok, hsh, hmd⟩ := enc_evexMemL he
    exact ⟨hok, Or.inl ⟨hsh, hmd⟩⟩
  | none =>
    rw [memModN_eq_long N ch _ (fun _ h => by cases h)] at he
    obtain ⟨hok, hsh, hmd⟩ := enc_evexMemL he
    exact ⟨hok, Or.inl ⟨hsh, hmd⟩⟩

/-! ## Decoding -/

/-- The register-number byte of `Enc.evexMemHead`'s operand bits, as `Enc.evexRR`'s ModRM.rm. -/
def xbNum (x b : Bool) : Nat := (if x then 16 else 0) + (if b then 8 else 0)

theorem evexMemHead_eq (map pp LL : Nat) (opc : UInt8) (reg : Nat) (x b : Bool) :
    Enc.evexMemHead map pp LL opc reg x b =
      [0x62, evP0 reg (xbNum x b) map, evP1 0 pp, evP2 LL 0, opc] := by
  cases x <;> cases b <;> rfl

theorem evP0_mem (reg : Nat) (hr : reg < 32) (x b : Bool) :
    (evP0 reg (xbNum x b) 1).toBitVec.extractLsb' 2 2 = 0 ∧
    (evP0 reg (xbNum x b) 1).toBitVec.extractLsb' 0 2 = 1 ∧
    (!(evP0 reg (xbNum x b) 1).toBitVec.getLsbD 7) = (reg / 8 % 2 == 1) ∧
    (!(evP0 reg (xbNum x b) 1).toBitVec.getLsbD 6) = x ∧
    (!(evP0 reg (xbNum x b) 1).toBitVec.getLsbD 5) = b ∧
    regNum (!(evP0 reg (xbNum x b) 1).toBitVec.getLsbD 4)
      (!(evP0 reg (xbNum x b) 1).toBitVec.getLsbD 7) (BitVec.ofNat 3 reg) = BitVec.ofNat 5 reg := by
  obtain ⟨a, rfl⟩ : ∃ a : Fin 32, a.val = reg := ⟨⟨reg, hr⟩, rfl⟩
  revert a x b; decide

theorem evP1_mem (pp : Nat) (hp : pp = 1 ∨ pp = 2) :
    (evP1 0 pp).toBitVec.getLsbD 2 = true ∧ (evP1 0 pp).toBitVec.getLsbD 7 = false ∧
    (evP1 0 pp).toBitVec.extractLsb' 3 4 = 0xF ∧
    (evP1 0 pp).toBitVec.extractLsb' 0 2 = BitVec.ofNat 2 pp := by
  rcases hp with rfl | rfl <;> decide

theorem evP2_mem (LL : Nat) (hl : LL < 3) :
    (evP2 LL 0).toBitVec.getLsbD 7 = false ∧ (evP2 LL 0).toBitVec.getLsbD 4 = false ∧
    (evP2 LL 0).toBitVec.extractLsb' 0 3 = 0 ∧ (evP2 LL 0).toBitVec.getLsbD 3 = true ∧
    (evP2 LL 0).toBitVec.extractLsb' 5 2 = BitVec.ofNat 2 LL ∧
    (4 * 2 ^ ((evP2 LL 0).toBitVec.extractLsb' 5 2).toNat) = 4 * 2 ^ LL := by
  obtain ⟨l, rfl⟩ : ∃ l : Fin 3, l.val = LL := ⟨⟨LL, hl⟩, rfl⟩
  revert l; decide

/-- `decodeM` and `decodeMemM` on the bytes `Enc.evexMemHead 1 pp LL opc reg x b`, ModRM
(mod ≠ 11), [SIB], … of the four EVEX move patterns. -/
theorem decode_evexMem {b : Nat → Option (BitVec 8)} {pp LL : Nat} {opc : UInt8} {reg : Nat}
    {x bb : Bool} {op : MOp} {mb sb : BitVec 8} (hr : reg < 32) (hl : LL < 3)
    (hform : (pp = 2 ∧ opc = 0x6F ∧ op = .vmovdqu32 false) ∨
      (pp = 2 ∧ opc = 0x7F ∧ op = .vmovdqu32 true) ∨
      (pp = 1 ∧ opc = 0x6F ∧ op = .vmovdqa32 false) ∨
      (pp = 1 ∧ opc = 0x7F ∧ op = .vmovdqa32 true))
    (h0 : b 0 = some 0x62#8) (h1 : b 1 = some (evP0 reg (xbNum x bb) 1).toBitVec)
    (h2 : b 2 = some (evP1 0 pp).toBitVec) (h3 : b 3 = some (evP2 LL 0).toBitVec)
    (h4 : b 4 = some opc.toBitVec) (hm : b 5 = some mb) (hmod : modOf mb ≠ 3)
    (hreg : regOf mb = BitVec.ofNat 3 reg)
    (hsib : rmOf mb = 4#3 → b 6 = some sb) (hsb0 : ¬ rmOf mb = 4#3 → sb = 0) :
    decodeM b = none ∧ decodeMemM b = some (MemDec.mk op .evex (4 * 2 ^ LL) (BitVec.ofNat 5 reg)
      (rexOf (reg / 8 % 2 == 1) x bb) mb sb (6 + if rmOf mb = 4 then 1 else 0) 0 0) := by
  have hpp : pp = 1 ∨ pp = 2 := by
    rcases hform with h | h | h | h <;> simp [h.1]
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := evP0_mem reg hr x bb
  obtain ⟨q1, q2, q3, q4⟩ := evP1_mem pp hpp
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := evP2_mem LL hl
  have hm3 : (modOf mb != 3) = true := by simpa using hmod
  have hm3' : ¬ modOf mb = 3#2 := hmod
  have hLL : (BitVec.ofNat 2 LL != 3) = true := by
    rcases (by omega : LL = 0 ∨ LL = 1 ∨ LL = 2) with h | h | h <;> subst h <;> decide
  rw [← hreg, p3] at p6
  have hLL' : ¬ BitVec.ofNat 2 LL = 3#2 := by simpa using hLL
  have r1' : (evP2 LL 0).toBitVec[7] = false := by simpa using r1
  have r2' : (evP2 LL 0).toBitVec[4] = false := by simpa using r2
  have r4' : (evP2 LL 0).toBitVec[3] = true := by simpa using r4
  have q1' : (evP1 0 pp).toBitVec[2] = true := by simpa using q1
  have q2' : (evP1 0 pp).toBitVec[7] = false := by simpa using q2
  refine ⟨?_, ?_⟩
  · simp [decodeM, decodeEvex, h0, h1, h2, h3, h4, hm, guard, hm3']
  · simp only [decodeMemM, decodeEvexMem, h0, h1, h2, h3, h4, hm, Option.bind_eq_bind,
      Option.bind_some, p3, p4, p5, p6, r6]
    by_cases h4' : rmOf mb = 4#3
    · have hs := hsib h4'
      rcases hform with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp [guard, hm3', p1, p2, q1', q2', q3, q4, r1', r2', r3, r4', r5, hLL', h4', hs,
        Option.pure_def]
    · have hs := hsb0 h4'
      subst hs
      rcases hform with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp [guard, hm3', p1, p2, q1', q2', q3, q4, r1', r2', r3, r4', r5, hLL', h4',
        Option.pure_def]

/-! ## The model fails, the manual semantics intercepts -/

/-- On the bytes of one of the four EVEX move patterns with a memory operand (`NShape`, `disp8*N`
with `N = 16·2^L'L`): the model fails, `interceptM` finds nothing, and `interceptMemM` returns a
memory form with the operation `op`, the vector length `KL = 4·2^L'L`, the register `reg`, no
immediate; the model's effective address `ea0` of the operand bytes, through `evexEA`, is Kraken's
address. -/
theorem evexMem_intercept [SailChoice] [Host] {hints : Nat → Enc.encX.Hint} {s : MachineState}
    {σ : XState} (hR : R Enc.encX hints s σ) {bs : List UInt8}
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j))
    {L : Labels} {a : Int64} (hpa : a.toBitVec = s.pc.toBitVec) {pp LL : Nat} {opc : UInt8}
    {reg : Nat} {op : MOp} (hr : reg < 32) (hl : LL < 3)
    (hform : (pp = 2 ∧ opc = 0x6F ∧ op = .vmovdqu32 false) ∨
      (pp = 2 ∧ opc = 0x7F ∧ op = .vmovdqu32 true) ∨
      (pp = 1 ∧ opc = 0x6F ∧ op = .vmovdqa32 false) ∨
      (pp = 1 ∧ opc = 0x7F ∧ op = .vmovdqa32 true))
    {N : Nat} (hN : 4 * (4 * 2 ^ LL) = N) {mA : AddrExpr} (hok : AOk mA)
    (hsh : NShape L a (Enc.evexMemHead 1 pp LL opc reg (ixX mA.idx) (baseB mA)) reg N mA [] bs) :
    ∃ (m : MemDec) (n : Nat) (ea0 : BitVec 64), xstep σ = none ∧ interceptM σ = none ∧
      interceptMemM σ = some (s.pc.toBitVec, m) ∧ m.op = op ∧ m.KL = 4 * 2 ^ LL ∧
      m.immLen = 0 ∧ m.reg = BitVec.ofNat 5 reg ∧ m.M + n = bs.length ∧ bs.length ≤ 15 ∧
      (x86_effective_addr .Mode_64bit false ((s.pc.toBitVec + BitVec.ofNat 64 m.M).setWidth 48)
        m.rex (rmOf m.modrm) (modOf m.modrm) m.sib 0#3).run σ = .ok (ea0, (n : Int)) σ ∧
      (evexEA s.pc.toBitVec m ea0).run σ =
        .ok (@krAddrAny L s.data.regs mA ⟨a, a + Int64.ofNat bs.length⟩) σ := by
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨base, ix, e⟩ := mA
  generalize hH : Enc.evexMemHead 1 pp LL opc reg (ixX ix) (baseB ⟨base, ix, e⟩) = H at hsh
  have hHl : H.length = 5 := by rw [← hH]; rfl
  obtain ⟨d, hshd, hcase⟩ := nshape_split hsh
  obtain ⟨hB, hX⟩ := rexOf_bits (reg / 8 % 2 == 1) (ixX ix) (baseB ⟨base, ix, e⟩)
  obtain ⟨md, sN, n, sb, hmd3, hn, hmbm, hsib, hmod3, hreg, hl', hea⟩ :=
    operand_any hm hrip hpa hshd hbytes hcan
      (rexOf (reg / 8 % 2 == 1) (ixX ix) (baseB ⟨base, ix, e⟩))
      hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, -⟩ := gshape_split hshd
  generalize hmbv :
      (Enc.modrm md reg (rmG ⟨base, ix, d⟩)).toBitVec = mb at hmbm hsib hmod3 hreg hea
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  simp only [List.length_nil, Nat.add_zero] at hl'
  rw [hHl] at hl' hmbm hsib hea
  -- the head bytes
  rw [← hH, evexMemHead_eq] at ht
  have hcb := codeByteM_eq hbytes hcan
  have hcbj : ∀ j (hj : j < 5), codeByteM σ s.pc.toBitVec j =
      some (([0x62, evP0 reg (xbNum (ixX ix) (baseB ⟨base, ix, e⟩)) 1, evP1 0 pp, evP2 LL 0,
          opc] :
        List UInt8)[j]'hj).toBitVec := fun j hj => by
    rw [hcb j (by omega)]
    congr 2
    simp only [ht]
    exact List.getElem_append_left (by simpa using hj)
  -- the model fails
  have hx : xstep σ = none := by
    refine xstep_none_evex hm hrip (fun k hk => hcan k (by omega)) ?_ (hbytes 1 (by omega))
    have h0 := hcbj 0 (by omega)
    simp only [codeByteM, hcan 0 (by omega), ↓reduceIte] at h0
    simpa using h0
  -- ModRM
  have hmc : codeByteM σ s.pc.toBitVec 5 = some mb := by
    simp only [codeByteM, hcan _ (show 5 ≤ bs.length by omega), ↓reduceIte]
    exact hmbm
  have hmb5 : ∀ md' rm', bs[5]? = some (Enc.modrm md' reg rm') →
      mb = (Enc.modrm md' reg rm').toBitVec := by
    intro md' rm' hb5
    have h1 := hbytes 5 (by omega)
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hb5
    rw [hb5, hmbm, Option.some.injEq] at h1
    exact h1
  have hmod : modOf mb ≠ 3 := by rw [modOf_get]; exact hmod3
  have hsib4 : sN = (if rmOf mb = 4 then 1 else 0) ∧
      (rmOf mb = 4#3 → codeByteM σ s.pc.toBitVec 6 = some sb) ∧
      (¬ rmOf mb = 4#3 → sb = 0) := by
    rw [sib_p_rmOf hmod3] at hsib
    rcases hsib with ⟨rfl, h4, rfl⟩ | ⟨rfl, h4, hm4⟩
    · have : ¬ rmOf mb = 4#3 := by simpa using h4
      simp [this]
    · have : rmOf mb = 4#3 := by simpa using h4
      refine ⟨by simp [this], fun _ => ?_, fun h => absurd this h⟩
      simp only [codeByteM, hcan _ (show 6 ≤ bs.length by omega), ↓reduceIte]
      exact hm4
  obtain ⟨hsN, hsibb, hsb0⟩ := hsib4
  have hreg' : regOf mb = BitVec.ofNat 3 reg := by rw [regOf_get]; exact hreg
  obtain ⟨hdm, hdmm⟩ := decode_evexMem hr hl hform (hcbj 0 (by omega)) (hcbj 1 (by omega))
    (hcbj 2 (by omega)) (hcbj 3 (by omega)) (hcbj 4 (by omega)) hmc hmod hreg' hsibb hsb0
  obtain ⟨hi, him⟩ := intercept_mem hm hrip hdm hdmm
  refine ⟨_, n, @krAddrAny L s.data.regs ⟨base, ix, d⟩ ⟨a, a + Int64.ofNat bs.length⟩,
    hx, hi,
    him, rfl, rfl, rfl, rfl, ?_, by omega, ?_, ?_⟩
  · simp only [← hsN]; omega
  · have := hea _ 0#3 (by rw [hsN]) rfl
    rw [← rmOf_get, ← modOf_get] at this
    simpa [hsN, Nat.add_comm] using this
  · rcases hcase with ⟨rfl, md', rm', hmd1, hmd4, hb5⟩ |
      ⟨b, c, rfl, hc1, hc2, rfl, hv, hbs⟩
    · refine evexEA_run_ne ?_
      show modOf mb ≠ 1
      rw [hHl] at hb5
      rw [hmb5 md' rm' hb5, modOf_get, (modrm_fields_any md' reg rm' hmd4).1]
      intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.reducePow] at this
      have h1 : (1 : BitVec 2).toNat = 1 := rfl
      omega
    · have hb5 : bs[5]? = some (Enc.modrm 1 reg (rmB b ix)) := by
        rw [hbs, List.getElem?_append_right (by omega), hHl]
        rfl
      exact evexEA_disp8N hm hrip hbytes hHl hc1 hc2 hbs (hmb5 _ _ hb5) rfl hN
        (by have := Nat.two_pow_pos LL; omega)
        s.data.regs e _ hv

end KrakenRefinement.Manual
