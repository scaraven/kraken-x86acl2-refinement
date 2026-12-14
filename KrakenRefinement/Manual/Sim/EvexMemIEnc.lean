import KrakenRefinement.Manual.Sim.EvexMemEnc

/-!
# Stage P3, pass 3: the bytes and the decoding of the EVEX memory forms with an immediate

`vprord` (`EVEX.66.0F.W0 72 /0 ib`), `vpsrld` (`/2 ib`) and `vpternlogd` (`EVEX.66.0F3A.W0 25 /r
ib`) with a memory operand, as `Enc.evexMemFormsI` emits them:
* `enc_evexMemLI`: stage S7's operand bytes (`GShape`) after the head `Enc.evexMemHeadV`, the
  immediate byte as the tail, ModRM.mod ≠ 01 (a base register always takes a 32-bit
  displacement);
* `enc_evexMemNI`: the same over `Enc.memModN N .W64 ch` (`NShape`: as `enc_evexMemLI`, or
  ModRM.mod = 01 with `disp8*N`);
* `decode_evexMemI`: `decodeM` finds nothing (mod ≠ 11), `decodeEvexMem` no move, and
  `decodeEvexMemI` the form: the operation, `KL = 4·2^L'L`, ModRM.reg (with EVEX.R̄ and R̄'),
  `V̄'vvvv`, the REX-layout byte of EVEX.R̄X̄B̄, ModRM, SIB, one immediate byte;
* `evexMemI_intercept`: the model fails and `interceptMemM` returns that form, with the model's
  effective address, through `evexEA`, at Kraken's address and the immediate byte in memory.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Sim KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.AddrAny

namespace KrakenRefinement.Manual

/-! ## Encoding -/

/-- The bytes of `Enc.evexMemFormsI map pp LL opc reg vvvv _ e` over `Enc.memMod .W64 .long A`:
`enc_evexMemL` with the immediate byte as the tail. -/
theorem enc_evexMemLI {L : Labels} {ad : Int64} {map pp LL : Nat} {opc : UInt8} {reg vvvv : Nat}
    {A : AddrExpr} {e : ConstExpr} {bs : List UInt8}
    (he : (Enc.memMod .W64 .long A >>= fun m =>
      some (Enc.evexMemFormsI map pp LL opc reg vvvv m e)) >>= Enc.firstFit L ad = some bs) :
    AOk A ∧ GShape L ad (Enc.evexMemHeadV map pp LL opc reg vvvv (ixX A.idx) (baseB A)) reg A
        (Enc.leBytes (Narrow.immV L ad bs e) 1) bs ∧
      ∃ md rm, md ≠ 1 ∧ md < 4 ∧ bs[5]? = some (Enc.modrm md reg rm) := by
  have hH : ∀ x b, (Enc.evexMemHeadV map pp LL opc reg vvvv x b).length = 5 := fun _ _ => rfl
  obtain ⟨base, ix, ds⟩ := A
  match base with
  | some (.reg b) =>
    have key : ∀ X, Enc.memMod .W64 .long ⟨some (.reg b), ix, ds⟩ =
        some (Enc.Mod.mk X (decide (8 ≤ Enc.regNum b)) false false [] fun r =>
          (Enc.dispCands .W64 .long (Enc.regNum b % 8 != 5) ds).map fun y =>
            Enc.Piece.lit (Enc.modrm y.1 r (rmB b ix)) :: (Enc.lits (sibB b ix) ++ y.2)) →
        X = ixX ix → GShape L ad (Enc.evexMemHeadV map pp LL opc reg vvvv (ixX ix)
          (baseB ⟨some (.reg b), ix, ds⟩)) reg ⟨some (.reg b), ix, ds⟩ (Enc.leBytes (Narrow.immV L ad bs e) 1) bs ∧
          ∃ md rm, md ≠ 1 ∧ md < 4 ∧ bs[5]? = some (Enc.modrm md reg rm) := by
      intro X hm hX
      subst hX
      rw [hm] at he
      simp only [Option.bind_eq_bind, Option.bind_some, Enc.evexMemFormsI, Enc.dispCands,
        List.map_cons, List.map_nil, List.nil_append] at he
      obtain ⟨T, hT, hs, hv⟩ := ff_one1 (H := Enc.evexMemHeadV map pp LL opc reg vvvv (ixX ix)
        (decide (8 ≤ Enc.regNum b))) (S := sibB b ix) (tl := [Enc.imm8 e]) (by simpa using he)
      obtain ⟨rfl, -⟩ := tail_num hT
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
      simp only [Option.bind_eq_bind, Option.bind_some, Enc.evexMemFormsI, List.map_cons,
        List.map_nil, List.nil_append] at he
      obtain ⟨T, hT, hs, hv⟩ := ff_one1 (H := Enc.evexMemHeadV map pp LL opc reg vvvv false false)
        (S := []) (tl := [Enc.imm8 e]) (by simpa [Enc.lits] using he)
      obtain ⟨rfl, -⟩ := tail_num hT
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
    simp only [Option.bind_eq_bind, Option.bind_some, Enc.evexMemFormsI, List.map_cons,
      List.map_nil, List.nil_append] at he
    obtain ⟨T, hT, hs, hv⟩ := ff_one1 (H := Enc.evexMemHeadV map pp LL opc reg vvvv (ixX ix) false)
      (S := [sibN ix]) (tl := [Enc.imm8 e]) (by simpa [Enc.lits] using he)
    obtain ⟨rfl, -⟩ := tail_num hT
    refine ⟨⟨hok, fun h => by cases h⟩, ⟨by simpa [baseB] using hs, by
      simpa [Enc.dispFits, Enc.dispVal] using hv⟩, 0, 4, by decide, by decide, ?_⟩
    rw [hs, List.getElem?_append_right (by rw [hH]; omega), hH]
    rfl

/-- The bytes of `Enc.evexMemFormsI map pp LL opc reg vvvv _ e` over `Enc.memModN N .W64 ch A`. -/
theorem enc_evexMemNI {L : Labels} {ad : Int64} {map pp LL : Nat} {opc : UInt8} {reg vvvv : Nat}
    {N : Nat} {ch : Enc.Choice} {A : AddrExpr} {e : ConstExpr} {bs : List UInt8}
    (he : (Enc.memModN N .W64 ch A >>= fun m =>
      some (Enc.evexMemFormsI map pp LL opc reg vvvv m e)) >>= Enc.firstFit L ad = some bs) :
    AOk A ∧ NShape L ad (Enc.evexMemHeadV map pp LL opc reg vvvv (ixX A.idx) (baseB A)) reg N A
      (Enc.leBytes (Narrow.immV L ad bs e) 1) bs := by
  obtain ⟨base, ix, ds⟩ := A
  match base with
  | some (.reg b) =>
    have key : ∀ X, Enc.memModN N .W64 ch ⟨some (.reg b), ix, ds⟩ =
        some (Enc.Mod.mk X (decide (8 ≤ Enc.regNum b)) false false [] fun r =>
          (Enc.dispCandsN N .W64 ch (Enc.regNum b % 8 != 5) ds).map fun y =>
            Enc.Piece.lit (Enc.modrm y.1 r (rmB b ix)) :: (Enc.lits (sibB b ix) ++ y.2)) →
        X = ixX ix → NShape L ad (Enc.evexMemHeadV map pp LL opc reg vvvv (ixX ix)
          (baseB ⟨some (.reg b), ix, ds⟩)) reg N ⟨some (.reg b), ix, ds⟩
          (Enc.leBytes (Narrow.immV L ad bs e) 1) bs := by
      intro X hm hX
      subst hX
      rw [hm] at he
      have hf : Enc.firstFit L ad (((Enc.dispCandsN N .W64 ch (Enc.regNum b % 8 != 5) ds).map
          fun y => Enc.Piece.lit (Enc.modrm y.1 reg (rmB b ix)) ::
            (Enc.lits (sibB b ix) ++ y.2)).map
            fun body => Enc.lits (Enc.evexMemHeadV map pp LL opc reg vvvv (ixX ix)
              (decide (8 ≤ Enc.regNum b))) ++ body ++ [Enc.imm8 e]) = some bs := by
        simpa [Enc.evexMemFormsI] using he
      obtain ⟨T, hT, hc⟩ := ff_shapeN hf
      obtain ⟨rfl, -⟩ := tail_num hT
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
    obtain ⟨hok, hsh, hmd⟩ := enc_evexMemLI he
    exact ⟨hok, Or.inl ⟨hsh, hmd⟩⟩
  | none =>
    rw [memModN_eq_long N ch _ (fun _ h => by cases h)] at he
    obtain ⟨hok, hsh, hmd⟩ := enc_evexMemLI he
    exact ⟨hok, Or.inl ⟨hsh, hmd⟩⟩

/-! ## Decoding -/

theorem evexMemHeadV_eq (map pp LL : Nat) (opc : UInt8) (reg vvvv : Nat) (x b : Bool) :
    Enc.evexMemHeadV map pp LL opc reg vvvv x b =
      [0x62, evP0 reg (xbNum x b) map, evP1 vvvv pp, evP2 LL vvvv, opc] := by
  cases x <;> cases b <;> rfl

theorem evP0_memI (reg : Nat) (hr : reg < 32) (x b : Bool) (map : Nat) (hmap : map = 1 ∨ map = 3) :
    (evP0 reg (xbNum x b) map).toBitVec.extractLsb' 2 2 = 0 ∧
    (evP0 reg (xbNum x b) map).toBitVec.extractLsb' 0 2 = BitVec.ofNat 2 map ∧
    (!(evP0 reg (xbNum x b) map).toBitVec.getLsbD 7) = (reg / 8 % 2 == 1) ∧
    (!(evP0 reg (xbNum x b) map).toBitVec.getLsbD 6) = x ∧
    (!(evP0 reg (xbNum x b) map).toBitVec.getLsbD 5) = b ∧
    regNum (!(evP0 reg (xbNum x b) map).toBitVec.getLsbD 4)
      (!(evP0 reg (xbNum x b) map).toBitVec.getLsbD 7) (BitVec.ofNat 3 reg) =
        BitVec.ofNat 5 reg := by
  obtain ⟨a, rfl⟩ : ∃ a : Fin 32, a.val = reg := ⟨⟨reg, hr⟩, rfl⟩
  rcases hmap with rfl | rfl <;> revert a x b <;> decide

theorem evP0_memI_R (reg : Nat) (hr : reg < 8) (x b : Bool) (map : Nat) (hmap : map = 1 ∨ map = 3) :
    (evP0 reg (xbNum x b) map).toBitVec.getLsbD 7 = true ∧
      (evP0 reg (xbNum x b) map).toBitVec.getLsbD 4 = true := by
  obtain ⟨a, rfl⟩ : ∃ a : Fin 8, a.val = reg := ⟨⟨reg, hr⟩, rfl⟩
  rcases hmap with rfl | rfl <;> revert a x b <;> decide

theorem evP2_KL (LL vvvv : Nat) (hl : LL < 3) (hv : vvvv < 32) :
    4 * 2 ^ ((evP2 LL vvvv).toNat >>> 5 % 4) = 4 * 2 ^ LL := by
  obtain ⟨c, rfl⟩ : ∃ c : Fin 32, c.val = vvvv := ⟨⟨vvvv, hv⟩, rfl⟩
  obtain ⟨l, rfl⟩ : ∃ l : Fin 3, l.val = LL := ⟨⟨LL, hl⟩, rfl⟩
  revert c l; decide

/-- `decodeM` and `decodeMemM` on the bytes `Enc.evexMemHeadV map 1 LL opc reg vvvv x b`, ModRM
(mod ≠ 11), [SIB], … of the three EVEX patterns with an immediate. -/
theorem decode_evexMemI {b : Nat → Option (BitVec 8)} {map LL : Nat} {opc : UInt8}
    {reg vvvv : Nat} {x bb : Bool} {op : MOp} {mb sb : BitVec 8} (hr : reg < 32) (hv : vvvv < 32)
    (hl : LL < 3)
    (hform : (map = 1 ∧ opc = 0x72 ∧ reg = 0 ∧ op = .vprord) ∨
      (map = 1 ∧ opc = 0x72 ∧ reg = 2 ∧ op = .vpsrld) ∨ (map = 3 ∧ opc = 0x25 ∧ op = .vpternlogd))
    (h0 : b 0 = some 0x62#8) (h1 : b 1 = some (evP0 reg (xbNum x bb) map).toBitVec)
    (h2 : b 2 = some (evP1 vvvv 1).toBitVec) (h3 : b 3 = some (evP2 LL vvvv).toBitVec)
    (h4 : b 4 = some opc.toBitVec) (hm : b 5 = some mb) (hmod : modOf mb ≠ 3)
    (hreg : regOf mb = BitVec.ofNat 3 reg)
    (hsib : rmOf mb = 4#3 → b 6 = some sb) (hsb0 : ¬ rmOf mb = 4#3 → sb = 0) :
    decodeM b = none ∧ decodeMemM b = some (MemDec.mk op .evex (4 * 2 ^ LL) (BitVec.ofNat 5 reg)
      (rexOf (reg / 8 % 2 == 1) x bb) mb sb (6 + if rmOf mb = 4 then 1 else 0) 1
      (BitVec.ofNat 5 vvvv)) := by
  have hmap : map = 1 ∨ map = 3 := by
    rcases hform with h | h | h <;> simp [h.1]
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := evP0_memI reg hr x bb map hmap
  have pR : reg < 8 → (evP0 reg (xbNum x bb) map).toBitVec[7] = true := fun h => by
    simpa using (evP0_memI_R reg h x bb map hmap).1
  have pR' : reg < 8 → (evP0 reg (xbNum x bb) map).toBitVec[4] = true := fun h => by
    simpa using (evP0_memI_R reg h x bb map hmap).2
  obtain ⟨q1, q2, q3, q4⟩ := evP1_dec vvvv 1 hv (by decide)
  obtain ⟨r1, r2, r3, r4, r5⟩ := evP2_dec LL vvvv hl hv
  have hm3' : ¬ modOf mb = 3#2 := hmod
  have hLL' : ¬ BitVec.ofNat 2 LL = 3#2 := by
    rcases (by omega : LL = 0 ∨ LL = 1 ∨ LL = 2) with h | h | h <;> subst h <;> decide
  rw [← hreg, p3] at p6
  have hK2 := evP2_KL LL vvvv hl hv
  have r1' : (evP2 LL vvvv).toBitVec[7] = false := by simpa using r1
  have r2' : (evP2 LL vvvv).toBitVec[4] = false := by simpa using r2
  have q1' : (evP1 vvvv 1).toBitVec[2] = true := by simpa using q1
  have q2' : (evP1 vvvv 1).toBitVec[7] = false := by simpa using q2
  have r5' : ((BitVec.ofBool !(evP2 LL vvvv).toBitVec[3]) ++ ~~~(BitVec.ofNat 4 (15 - vvvv % 16)) :
      BitVec 5) = BitVec.ofNat 5 vvvv := by simpa using r5
  have p3' : (!(evP0 reg (xbNum x bb) map).toBitVec[7]) = (reg / 8 % 2 == 1) := by simpa using p3
  have p4' : (!(evP0 reg (xbNum x bb) map).toBitVec[6]) = x := by simpa using p4
  have p5' : (!(evP0 reg (xbNum x bb) map).toBitVec[5]) = bb := by simpa using p5
  have p6' : regNum (!(evP0 reg (xbNum x bb) map).toBitVec[4]) (reg / 8 % 2 == 1) (regOf mb) =
      BitVec.ofNat 5 reg := by simpa using p6
  refine ⟨?_, ?_⟩
  · simp [decodeM, decodeEvex, h0, h1, h2, h3, h4, hm, guard, hm3']
  · rw [hreg] at p6'
    by_cases h4' : rmOf mb = 4#3
    · have hs := hsib h4'
      rcases hform with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      simp [decodeMemM, decodeEvexMem, decodeEvexMemI, h0, h1, h2, h3, h4, hm, guard, hm3',
        p1, p2, p3', p4', p5', p6', q1', q2', q3, q4, r1', r2', r3, r4, r5', hLL', h4', hs, hreg,
        pR, pR',
        Option.pure_def] <;> simp only [hK2, true_and] <;> simpa [pR, pR'] using p6'
    · have hs := hsb0 h4'
      subst hs
      rcases hform with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      simp [decodeMemM, decodeEvexMem, decodeEvexMemI, h0, h1, h2, h3, h4, hm, guard, hm3',
        p1, p2, p3', p4', p5', p6', q1', q2', q3, q4, r1', r2', r3, r4, r5', hLL', h4', hreg,
        pR, pR', Option.pure_def] <;> simp only [hK2, true_and] <;> simpa [pR, pR'] using p6'

/-! ## The model fails, the manual semantics intercepts -/

/-- On the bytes of one of the three EVEX patterns with a memory operand and an immediate
(`NShape`, `disp8*N` with `N = 16·2^L'L`): the model fails, `interceptM` finds nothing, and
`interceptMemM` returns a memory form with the operation `op`, the vector length `KL = 4·2^L'L`,
the registers `reg` and `vvvv`, one immediate byte (the encoder's) at `M + n`; the model's
effective address `ea0` of the operand bytes, through `evexEA`, is Kraken's address. -/
theorem evexMemI_intercept [SailChoice] [Host] {hints : Nat → Enc.encX.Hint} {s : MachineState}
    {σ : XState} (hR : R Enc.encX hints s σ) {bs : List UInt8}
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j))
    {L : Labels} {a : Int64} (hpa : a.toBitVec = s.pc.toBitVec) {map LL : Nat} {opc : UInt8}
    {reg vvvv : Nat} {op : MOp} (hr : reg < 32) (hv : vvvv < 32) (hl : LL < 3)
    (hform : (map = 1 ∧ opc = 0x72 ∧ reg = 0 ∧ op = .vprord) ∨
      (map = 1 ∧ opc = 0x72 ∧ reg = 2 ∧ op = .vpsrld) ∨ (map = 3 ∧ opc = 0x25 ∧ op = .vpternlogd))
    {N : Nat} (hN : 4 * (4 * 2 ^ LL) = N) {mA : AddrExpr} (hok : AOk mA) {e : ConstExpr}
    (hsh : NShape L a (Enc.evexMemHeadV map 1 LL opc reg vvvv (ixX mA.idx) (baseB mA)) reg N mA
      (Enc.leBytes (Narrow.immV L a bs e) 1) bs) :
    ∃ (m : MemDec) (n : Nat) (ea0 : BitVec 64), xstep σ = none ∧ interceptM σ = none ∧
      interceptMemM σ = some (s.pc.toBitVec, m) ∧ m.op = op ∧ m.KL = 4 * 2 ^ LL ∧
      m.immLen = 1 ∧ m.reg = BitVec.ofNat 5 reg ∧ m.vvvv = BitVec.ofNat 5 vvvv ∧
      m.M + n + 1 = bs.length ∧ bs.length ≤ 15 ∧
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 (m.M + n))]? =
        some (BitVec.ofInt 8 (Narrow.immV L a bs e)) ∧
      (x86_effective_addr .Mode_64bit false ((s.pc.toBitVec + BitVec.ofNat 64 m.M).setWidth 48)
        m.rex (rmOf m.modrm) (modOf m.modrm) m.sib 1#3).run σ = .ok (ea0, (n : Int)) σ ∧
      (evexEA s.pc.toBitVec m ea0).run σ =
        .ok (@krAddrAny L s.data.regs mA ⟨a, a + Int64.ofNat bs.length⟩) σ := by
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨base, ix, ds⟩ := mA
  generalize hH :
      Enc.evexMemHeadV map 1 LL opc reg vvvv (ixX ix) (baseB ⟨base, ix, ds⟩) = H at hsh
  have hHl : H.length = 5 := by rw [← hH]; rfl
  obtain ⟨d, hshd, hcase⟩ := nshape_split hsh
  obtain ⟨hB, hX⟩ := rexOf_bits (reg / 8 % 2 == 1) (ixX ix) (baseB ⟨base, ix, ds⟩)
  obtain ⟨md, sN, n, sb, hmd3, hn, hmbm, hsib, hmod3, hreg, hl', hea⟩ :=
    operand_any hm hrip hpa hshd hbytes hcan
      (rexOf (reg / 8 % 2 == 1) (ixX ix) (baseB ⟨base, ix, ds⟩))
      hB hX hok hR.regs.1
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := gshape_split hshd
  generalize hmbv :
      (Enc.modrm md reg (rmG ⟨base, ix, d⟩)).toBitVec = mb at hmbm hsib hmod3 hreg hea
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  have hT1 : (Enc.leBytes (Narrow.immV L a bs e) 1).length = 1 := by simp [Enc.leBytes]
  rw [hT1] at hl'
  rw [hHl] at hl' hmbm hsib hea
  -- the head bytes
  rw [← hH, evexMemHeadV_eq] at ht
  have hcb := codeByteM_eq hbytes hcan
  have hcbj : ∀ j (hj : j < 5), codeByteM σ s.pc.toBitVec j =
      some (([0x62, evP0 reg (xbNum (ixX ix) (baseB ⟨base, ix, ds⟩)) map, evP1 vvvv 1,
        evP2 LL vvvv, opc] : List UInt8)[j]'hj).toBitVec := fun j hj => by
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
  obtain ⟨hdm, hdmm⟩ := decode_evexMemI hr hv hl hform (hcbj 0 (by omega)) (hcbj 1 (by omega))
    (hcbj 2 (by omega)) (hcbj 3 (by omega)) (hcbj 4 (by omega)) hmc hmod hreg' hsibb hsb0
  obtain ⟨hi, him⟩ := intercept_mem hm hrip hdm hdmm
  have hML : 6 + (if rmOf mb = 4 then 1 else 0) + n + 1 = bs.length := by
    simp only [← hsN]; omega
  refine ⟨_, n, @krAddrAny L s.data.regs ⟨base, ix, d⟩ ⟨a, a + Int64.ofNat bs.length⟩,
    hx, hi,
    him, rfl, rfl, rfl, rfl, rfl, hML, by omega, ?_, ?_, ?_⟩
  · have hXl : X.length = bs.length - 1 := by
      have := congrArg List.length hXT
      rw [List.length_append, hT1] at this; omega
    show σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64
      (6 + (if rmOf mb = 4 then 1 else 0) + n))]? = _
    have h1 : bs[bs.length - 1]? = (Enc.leBytes (Narrow.immV L a bs e) 1)[0]? := by
      have := congrArg (·[bs.length - 1]?) hXT
      rw [this, List.getElem?_append_right (by omega), hXl, Nat.sub_self]
    rw [show 6 + (if rmOf mb = 4 then 1 else 0) + n = bs.length - 1 by omega,
      hbytes _ (by omega), ← leBytes_one, ← h1, List.getElem?_eq_getElem (by omega)]
    rfl
  · have := hea _ 1#3 (by rw [hsN]) (by rw [hT1]; rfl)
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
        (by have := Nat.two_pow_pos LL; omega) s.data.regs ds _ hv

end KrakenRefinement.Manual
