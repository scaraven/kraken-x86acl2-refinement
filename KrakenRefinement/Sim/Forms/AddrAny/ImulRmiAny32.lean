import KrakenRefinement.Sim.Forms.AddrAny.ImulRmi32A
import KrakenRefinement.Sim.Lib.AddrAny32
import KrakenRefinement.Sim.Forms.AddrAny.EncX

/-!
# Stage S7 (pass 4): `imul r, m, imm` at address size 32 with any operand

`ImulRMI64A`, `ImulRMI32A` (`ImulRmi32A.lean`) restated as `…AAny`, with `enc_gshape_imm32` (the
short or long immediate form, `enc_ashape_imm32` for every encodable operand): `[m]` any operand `mA
: AddrExpr` with a base register or none (absolute `[disp32]`, index-only `[x*s + disp32]`), at
address size 32. Each proof is the base-register proof of the source with three swaps:
`enc_gshape32` for `enc_ashape_ix32`, `operand_any32` for `opAt_p4 (operand_ix …)` +
`krAddrIx32_eq`, `gshape_split` for `cshape_split` (`Sim/Lib/AddrAny32.lean`). A `rip` base is in no
predicate here (the base is `Option Reg64`: eip-relative has no encoding, `memMod .W32` refuses it);
an `rsp` index satisfies the predicates and is covered only vacuously through `Encodable`; Kraken's
address is `krAddrAny32`, its own `AddrExpr.interp` at `.W32`, zero-extended.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.AluImm
open KrakenRefinement.Model.Addr32 KrakenRefinement.Model.MemSrc KrakenRefinement.Model.Reg32
open KrakenRefinement.Model.AddrAny KrakenRefinement.Sim.AluImm KrakenRefinement.Sim.NarrowMem
open KrakenRefinement.Sim.Reg32 KrakenRefinement.Sim.MemSrc KrakenRefinement.Sim.Addr32 Sail
open Sail.ConcurrencyInterfaceV1 Out Out.Functions

namespace KrakenRefinement.Sim.AddrAny

/-- `enc_ashape_imm32` for every encodable operand (a base register or none; `rip` and an `rsp`
index are refused): the bytes of the short (`o1`, tail `t1`) or the long (`o2`, `t2`) form are
`67 ++ pre ++ REX ++ opcode` and the address-64 shape of `dispA32 A`. -/
theorem enc_gshape_imm32 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {i : Instr}
    {bs : List UInt8} {pre : List UInt8} {W : Bool} {rc : Enc.RegCode} {o1 o2 : UInt8}
    {t1 t2 : Enc.Piece} {A : AddrExpr}
    (hop : Enc.encodeAt L a h i = (Enc.memMod .W32 h.disp A >>= fun m => do
      let s ← Enc.withModRM pre W rc m [o1] [[t1]]
      let l ← Enc.withModRM pre W rc m [o2] [[t2]]
      Enc.immChoice h.imm (some s) (some l)) >>= Enc.firstFit L a)
    (he : Enc.encode L a n h i = some bs) :
    AOk A ∧ A.base ≠ some .rip ∧ n = bs.length ∧ ∃ rx T,
      Enc.rex W (decide (8 ≤ rc.num)) (ixX A.idx) (baseB A) rc.needRex rc.noRex = some rx ∧
      ((([t1].mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
          GShape L a ([0x67] ++ pre ++ rx ++ [o1]) rc.num
            (dispA32 A (@ConstExpr.interp! L A.disp ⟨a, a + Int64.ofNat bs.length⟩).toInt)
            T bs) ∨
        (([t2].mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
          GShape L a ([0x67] ++ pre ++ rx ++ [o2]) rc.num
            (dispA32 A (@ConstExpr.interp! L A.disp ⟨a, a + Int64.ofNat bs.length⟩).toInt)
            T bs)) := by
  obtain ⟨base, ix, e⟩ := A
  match base with
  | some (.reg b) =>
    obtain ⟨hok, hn, rx, T, hr, hT⟩ := enc_ashape_imm32 hop he
    exact ⟨⟨hok, fun h => by cases h⟩, by simp, hn, rx, T, hr, hT⟩
  | some .rip =>
    cases ix <;>
      simp [Enc.encode, hop, Enc.memMod, show (Width.W32 != Width.W64) = true from rfl] at he
  | none =>
    have hok : IxOk ix := by
      cases ix with
      | none => trivial
      | some ai =>
        obtain ⟨x, s⟩ := ai
        by_cases hx : x = .rsp
        · subst hx; simp [Enc.encode, hop, Enc.memMod] at he
        · exact hx
    rw [memMod32_nobase _ _ _ hok] at hop
    simp only [Enc.encode, hop, Option.bind_eq_bind, Option.bind_some] at he
    cases hr : Enc.rex W (decide (8 ≤ rc.num)) (ixX ix) false rc.needRex rc.noRex with
    | none => simp [Enc.withModRM, hr] at he
    | some rx =>
    simp only [Enc.withModRM, hr, Bool.or_false, List.flatMap_cons,
      List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil] at he
    simp only [Option.bind_eq_bind, Option.bind_some] at he
    cases hb : (Enc.immChoice h.imm
        (some [Enc.lits ([0x67] ++ pre ++ rx ++ [o1]) ++ [Enc.Piece.lit (Enc.modrm 0 rc.num 4),
          .lit (sibN ix), .num e 4 (Enc.dispFits .W32 32)] ++ [t1]])
        (some [Enc.lits ([0x67] ++ pre ++ rx ++ [o2]) ++ [Enc.Piece.lit (Enc.modrm 0 rc.num 4),
          .lit (sibN ix), .num e 4 (Enc.dispFits .W32 32)] ++ [t2]])).bind
        (Enc.firstFit L a) with
    | none => rw [hb] at he; cases he
    | some bs' =>
    rw [hb] at he
    simp only at he
    split at he
    · rename_i hlen
      cases he
      refine ⟨⟨hok, fun h => by cases h⟩, by simp, hlen.symm, rx, ?_⟩
      have conv : ∀ (o : UInt8) (t : Enc.Piece),
          Enc.firstFit L a [Enc.lits ([0x67] ++ pre ++ rx ++ [o]) ++
            (Enc.Piece.lit (Enc.modrm 0 rc.num 4) :: (Enc.lits [sibN ix] ++
              [.num e 4 (Enc.dispFits .W32 32)])) ++ [t]] = some bs →
          ∃ T, ([t].mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩)).map List.flatten =
              some T ∧
            GShape L a ([0x67] ++ pre ++ rx ++ [o]) rc.num
              (dispA32 ⟨none, ix, e⟩
                (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt) T bs := by
        intro o t hf
        obtain ⟨T, hT, hs, hv⟩ := ff_one1 hf
        refine ⟨T, hT, ?_, ?_⟩
        · simp only [dispA32, dispE_toInt, leBytes_dispVal32 _ (show 4 ≤ 4 by omega)]
          simpa using hs
        · simp only [dispA32, dispE_toInt]
          simpa [Enc.dispFits] using hv
      have hpick :
          Enc.firstFit L a [Enc.lits ([0x67] ++ pre ++ rx ++ [o1]) ++
            (Enc.Piece.lit (Enc.modrm 0 rc.num 4) :: (Enc.lits [sibN ix] ++
              [.num e 4 (Enc.dispFits .W32 32)])) ++ [t1]] = some bs ∨
          Enc.firstFit L a [Enc.lits ([0x67] ++ pre ++ rx ++ [o2]) ++
            (Enc.Piece.lit (Enc.modrm 0 rc.num 4) :: (Enc.lits [sibN ix] ++
              [.num e 4 (Enc.dispFits .W32 32)])) ++ [t2]] = some bs := by
        cases hc : h.imm <;> simp only [hc, Enc.immChoice, Option.getD_some,
          Option.bind_some] at hb
        · exact firstFit_append hb
        · exact .inl hb
        · exact .inr hb
      rcases hpick with hf | hf
      · obtain ⟨T, hT, hs⟩ := conv o1 t1 hf
        exact ⟨T, hr, .inl ⟨hT, hs⟩⟩
      · obtain ⟨T, hT, hs⟩ := conv o2 t2 hf
        exact ⟨T, hr, .inr ⟨hT, hs⟩⟩
    · cases he

/-! ## From `Sim/Forms/AddrAny/ImulRmi32A.lean` -/

def ImulRMI64AAny (i : Instr) : Prop :=
  ∃ d bo ix e c, i = .regular .W32 .W64 (.imul (some (.reg (.low d .W64)))
    (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩) (.imm c))

/-- `imul r32, dword [m], imm` at address size 32. -/
def ImulRMI32AAny (i : Instr) : Prop :=
  ∃ d bo ix e c, i = .regular .W32 .W32 (.imul (some (.reg (.low d .W32)))
    (.mem ⟨Option.map RegOrRip.reg bo, ix, e⟩) (.imm c))

theorem enc_imulRMI64AAny {L : Labels} {a : Int64} {h : Enc.Hint} {d : Reg64}
    {mA : AddrExpr} {c : ConstExpr} :
    Enc.encodeAt L a h
        (.regular .W32 .W64 (.imul (some (.reg (.low d .W64))) (.mem mA) (.imm
            c))) =
      (Enc.memMod .W32 h.disp mA >>= fun m => do
        let s ← Enc.withModRM [] true (Enc.regCode (.low d .W64)) m [0x6b] [[Enc.immS8 .W64 c]]
        let l ← Enc.withModRM [] true (Enc.regCode (.low d .W64)) m [0x69] [[Enc.immFull .W64 c]]
        Enc.immChoice h.imm (some s) (some l)) >>= Enc.firstFit L a := by
  simp only [Enc.encodeAt, Enc.operationForms, Enc.imulOp, Enc.rmMod, Enc.opsz]
  rfl

theorem enc_imulRMI32AAny {L : Labels} {a : Int64} {h : Enc.Hint} {d : Reg64}
    {mA : AddrExpr} {c : ConstExpr} :
    Enc.encodeAt L a h
        (.regular .W32 .W32 (.imul (some (.reg (.low d .W32))) (.mem mA) (.imm
            c))) =
      (Enc.memMod .W32 h.disp mA >>= fun m => do
        let s ← Enc.withModRM [] false (Enc.regCode (.low d .W32)) m [0x6b] [[Enc.immS8 .W32 c]]
        let l ← Enc.withModRM [] false (Enc.regCode (.low d .W32)) m [0x69]
          [[Enc.immFull .W32 c]]
        Enc.immChoice h.imm (some s) (some l)) >>= Enc.firstFit L a := by
  simp only [Enc.encodeAt, Enc.operationForms, Enc.imulOp, Enc.rmMod, Enc.opsz]
  rfl

section Kraken
variable [Host] (k : Nat) (d : Reg64) (mA : AddrExpr) (c : ConstExpr)
  (dat : MachineData) (P : MachineState → Prop)

theorem imulRMI64AAny_instrEffect :
    (instrEffect k (.regular .W32 .W64 (.imul (some (.reg (.low d .W64))) (.mem mA)
        (.imm c))) dat).All P ↔
    (dat.load (addrMA32A k mA dat) .W64 (fun v d' =>
      undefined fun sf => undefined fun zf => undefined fun af => undefined fun pf =>
      .done ⟨{ d' with
        regs := d'.regs.set64 d (v * immK k c)
        status := { cf := (v * immK k c).signed != v.signed * (immK k c).signed,
                    pf := pf, af := af, zf := zf, sf := sf,
                    of := (v * immK k c).signed != v.signed * (immK k c).signed } },
       nextPc k⟩)).All P :=
  Iff.rfl

theorem imulRMI32AAny_instrEffect :
    (instrEffect k (.regular .W32 .W32 (.imul (some (.reg (.low d .W32))) (.mem mA)
        (.imm c))) dat).All P ↔
    (dat.load (addrMA32A k mA dat) .W32 (fun v d' =>
      undefined fun sf => undefined fun zf => undefined fun af => undefined fun pf =>
      .done ⟨{ d' with
        regs := d'.regs.set64 d ((v * immK32 k c).zeroExtend 64)
        status := { cf := (v * immK32 k c).signed != v.signed * (immK32 k c).signed,
                    pf := pf, af := af, zf := zf, sf := sf,
                    of := (v * immK32 k c).signed != v.signed * (immK32 k c).signed } },
       nextPc k⟩)).All P :=
  Iff.rfl

end Kraken

theorem instrSim_imulRMI64AAny : InstrSimFor Enc.enc ImulRMI64AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, bo, ix, e, c, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hnrip, -, rx, T, hrex, hsh2⟩ := enc_gshape_imm32 enc_imulRMI64AAny hbs
  generalize hvv : (@ConstExpr.interp! _ c ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩) = xv at hsh2
  have hK : immK k c = BitVec.ofInt 64 xv.toInt := by
    unfold immK
    rw [← hvv, ← hlen, BitVec.truncate_eq_setWidth, BitVec.setWidth_eq, Int64.toInt,
      BitVec.ofInt_toInt]
    rfl
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [imulRMI64AAny_instrEffect, hK] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load64_all hstep
  simp only [addrMA32A, nextPc] at hl1 hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  have hrd := (regIdx_bit (k := 2#2) d hRb).1
  have post : ∀ (o : UInt8) (isz : Nat), (o = 0x69 ∨ o = 0x6B) →
      (if (o.toBitVec == 0x6B#8) = true then (1 : Int) else if ((8 : Int) == 2) = true then 2
        else 4) = (isz : Int) → isz ≤ 4 → 1 ≤ isz → T.length = isz →
      GShape inferInstance (ctxAt Enc.enc hints k).addr ([0x67] ++ [] ++ rx ++ [o]) (Enc.regNum d)
        (dispA32 mA (@ConstExpr.interp! _ mA.disp ⟨(ctxAt Enc.enc hints k).addr,
          (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩).toInt) T bs →
      (∀ x : BitVec 64, (∀ j < isz, σ.mem[memKey (x + BitVec.ofNat 64 j)]? =
          some ((T[j]?.getD 0).toBitVec)) → (∀ j < isz, Canonical (x + BitVec.ofNat 64 j)) →
        ∃ (imm : BitVec 256) (z : Int),
          (rme_size .Mode_64bit isz x 1 ":X" false { mem_ptr? := false }).run σ = .ok imm σ ∧
          (∀ σ', (binary_logext (8 *i (isz : Int))
            (BitVec.toNatInt (Sail.BitVec.truncate imm 32))).run σ' = .ok z σ') ∧
          bits_of_int (loghead_int (8 *i 8) z) 64 = BitVec.ofInt 64 xv.toInt) →
      ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧
        SameDom s s' := by
    intro o isz hop hisz hi4 hi1 hTl hsh himm
    have hcd : get_one_byte_prefix_array_code o.toBitVec = 0 ∧
        (bits_of_int (ash_int (BitVec.toNatInt o.toBitVec) (-4)) 4 == 4#4) = false ∧
        (o.toBitVec == 0xC5#8 || o.toBitVec == 0xC4#8) = false ∧
        (o.toBitVec == 0x62#8) = false ∧
        one_byte_opcode_modr_m_p .Mode_64bit o.toBitVec = true ∧
        (o.toBitVec = 0x69#8 ∨ o.toBitVec = 0x6B#8) := by
      rcases hop with rfl | rfl <;> decide
    obtain ⟨hcode, hnrex, hvex, hevex, hmp, hop'⟩ := hcd
    obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
      operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
    obtain ⟨⟨t, ht⟩, X, hXT⟩ := gshape_split hsh
    have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
    obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
    have hXl : X.length = M + n := by
      have := congrArg List.length hXT; simp at this hl; omega
    have hl' : bs.length = M + n + isz := by simp at hl; omega
    obtain ⟨pf, hfde, hlck, hadr, hseg, -, -⟩ := decode_one32 hm hrip (pre := []) (Or.inl rfl)
      hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
      (fun j hj => hcan j (by simp at hj; omega)) hcode hnrex hvex hevex hmp hmbm hsib M
      (by simp; omega)
    obtain ⟨imm, z, hread, hz, hb⟩ := himm (s.pc.toBitVec + BitVec.ofNat 64 (M + n))
      (fun j hj => by
        have := bytes_tail hXT hbytes j (by omega); rw [hXl] at this; exact this)
      (fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hcan _ (by omega))
    obtain ⟨p, a, zz, sg, cs, hexec⟩ := imul_rmi64_67_exec_run hm M n isz hn hi4 hi1 (by omega)
      (fun j hj => hcan j (by omega)) hlck hadr hseg hW hop' hisz
      (fun seg hs => operand_mem67_run_nib hm 8 seg true _ hmod3 hnr _ (hea M (by simp; omega))
        (rme_size8_run hm hrip (fun j hj => hcw j (by omega))
          (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _ _)) (zx_mem64_self _) hread hz hb hf
    rw [hreg, hrd, rbAcc8_ofBytes] at hexec
    have hrun := hfde.trans hexec
    rw [← hl'] at hrun
    generalize BitVec.ofInt 64 (Int.ofBytes bs1) = A at hstep hrun
    rw [← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a,
      ← bool_to_bits_getLsbD zz, ← bool_to_bits_getLsbD sg] at hrun
    obtain ⟨hQ, hC⟩ := hstep (sg.getLsbD 0) (zz.getLsbD 0) (a.getLsbD 0) (p.getLsbD 0)
    exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl
      (by simp [hlen, ← hpc]) hC.1
  rcases hsh2 with ⟨hT, hsh⟩ | ⟨hT, hsh⟩
  · simp only [Enc.immS8] at hT
    obtain ⟨hTe, hin⟩ := tail_num hT
    rw [hvv] at hTe hin
    change GShape _ _ ([0x67] ++ [] ++ rx ++ [0x6b]) (Enc.regNum d) _ T bs at hsh
    refine post 0x6B 1 (.inr rfl) rfl (by decide) (by decide) (by rw [hTe]; simp [Enc.leBytes])
      hsh fun x hx hcx => ⟨_, _, rme_size1_run hm hrip (by simpa using hcx 0 (by decide))
        (fun j => ((T[j]?.getD 0).toBitVec)) (by simpa using hx 0 (by decide)) 1 (by decide)
        _ _ _, fun σ' => by
          rw [show (8 *i ((1 : Nat) : Int)) = ash_left_int ((1 : Nat) : Int) 3 from rfl]
          exact logext8 _ σ', ?_⟩
    rw [show (8 *i (8 : Int)) = ash_left_int 8 3 from rfl, bits_loghead64, hTe, rbAcc_leBytes]
    exact signExtend_ofInt8 _ (by simpa [show (Width.W64 != Width.W64) = false from rfl] using hin)
  · simp only [Enc.immFull] at hT
    obtain ⟨hTe, hin⟩ := tail_num hT
    rw [hvv] at hTe hin
    change GShape _ _ ([0x67] ++ [] ++ rx ++ [0x69]) (Enc.regNum d) _ T bs at hsh
    refine post 0x69 4 (.inl rfl) rfl (by decide) (by decide) (by rw [hTe]; simp [Enc.leBytes])
      hsh fun x hx hcx => ⟨_, _, rme_size4_run hm hrip (fun j hj => hcx j (by omega))
        (fun j => ((T[j]?.getD 0).toBitVec)) hx 1 (by decide) _, fun σ' => by
          rw [show (8 *i ((4 : Nat) : Int)) = ash_left_int ((4 : Nat) : Int) 3 from rfl]
          exact logext32 _ σ', ?_⟩
    rw [show (8 *i (8 : Int)) = ash_left_int 8 3 from rfl, bits_loghead64, hTe, rbAcc_leBytes]
    exact signExtend_ofInt32 _ hin

theorem instrSim_imulRMI32AAny : InstrSimFor Enc.enc ImulRMI32AAny := by
  intro _ _ hints k i s σ Q hk hS _ hpc he hR hstep
  obtain ⟨d, bo, ix, e, c, rfl⟩ := hS
  generalize (⟨Option.map RegOrRip.reg bo, ix, e⟩ : AddrExpr) = mA at *
  obtain ⟨bs, hbs, hlen, hbytes, hcan⟩ := fetch hk hpc he hR
  obtain ⟨hok, hnrip, -, rx, T, hrex, hsh2⟩ := enc_gshape_imm32 enc_imulRMI32AAny hbs
  generalize hvv : (@ConstExpr.interp! _ c ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩) = xv at hsh2
  have hK : immK32 k c = BitVec.ofInt 32 xv.toInt := by
    unfold immK32
    rw [← hvv, ← hlen, BitVec.truncate_eq_setWidth, Int64.toInt, AluImm.ofInt32_toInt]
    rfl
  have hrxl := rx_len hrex
  obtain ⟨hW, hRb, hX, hB, -, hrx⟩ := rex_rxv hrex
  rw [imulRMI32AAny_instrEffect, hK] at hstep
  obtain ⟨bs1, hl1, hstep⟩ := load32_all hstep
  simp only [addrMA32A, nextPc] at hl1 hstep
  rw [← hlen] at hl1 hstep
  have hm := hR.mode
  have hrip := hR.pc.1
  obtain ⟨f, hf, -⟩ := hR.flags
  obtain ⟨hcw, hmb⟩ := MemAgree.loadN hR.dmem hl1
  have hrd := (regIdx_bit (k := 2#2) d hRb).1
  have post : ∀ (o : UInt8) (isz : Nat), (o = 0x69 ∨ o = 0x6B) →
      (if (o.toBitVec == 0x6B#8) = true then (1 : Int) else if ((4 : Int) == 2) = true then 2
        else 4) = (isz : Int) → isz ≤ 4 → 1 ≤ isz → T.length = isz →
      GShape inferInstance (ctxAt Enc.enc hints k).addr ([0x67] ++ [] ++ rx ++ [o]) (Enc.regNum d)
        (dispA32 mA (@ConstExpr.interp! _ mA.disp ⟨(ctxAt Enc.enc hints k).addr,
          (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩).toInt) T bs →
      (∀ x : BitVec 64, (∀ j < isz, σ.mem[memKey (x + BitVec.ofNat 64 j)]? =
          some ((T[j]?.getD 0).toBitVec)) → (∀ j < isz, Canonical (x + BitVec.ofNat 64 j)) →
        ∃ (imm : BitVec 256) (z : Int),
          (rme_size .Mode_64bit isz x 1 ":X" false { mem_ptr? := false }).run σ = .ok imm σ ∧
          (∀ σ', (binary_logext (8 *i (isz : Int))
            (BitVec.toNatInt (Sail.BitVec.truncate imm 32))).run σ' = .ok z σ') ∧
          bits_of_int (loghead_int (8 *i 4) z) 64 = (BitVec.ofInt 32 xv.toInt).setWidth 64) →
      ∃ n σ' s', runN n σ = some σ' ∧ Q s' ∧ R Enc.enc hints s' σ' ∧ Frame s σ σ' ∧
        SameDom s s' := by
    intro o isz hop hisz hi4 hi1 hTl hsh himm
    have hcd : get_one_byte_prefix_array_code o.toBitVec = 0 ∧
        (bits_of_int (ash_int (BitVec.toNatInt o.toBitVec) (-4)) 4 == 4#4) = false ∧
        (o.toBitVec == 0xC5#8 || o.toBitVec == 0xC4#8) = false ∧
        (o.toBitVec == 0x62#8) = false ∧
        one_byte_opcode_modr_m_p .Mode_64bit o.toBitVec = true ∧
        (o.toBitVec = 0x69#8 ∨ o.toBitVec = 0x6B#8) := by
      rcases hop with rfl | rfl <;> decide
    obtain ⟨hcode, hnrex, hvex, hevex, hmp, hop'⟩ := hcd
    obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hnr, hreg, hl, hea⟩ :=
      operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnrip hR.regs.1
    obtain ⟨⟨t, ht⟩, X, hXT⟩ := gshape_split hsh
    have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
    obtain ⟨M, hM⟩ : ∃ M, M = rx.length + 3 + sN := ⟨_, rfl⟩
    have hXl : X.length = M + n := by
      have := congrArg List.length hXT; simp at this hl; omega
    have hl' : bs.length = M + n + isz := by simp at hl; omega
    obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, -⟩ :=
      decode_one32 hm hrip (pre := []) (Or.inl rfl)
      hrx ⟨t, by simp [ht]⟩ hbytes sN (by simp; omega)
      (fun j hj => hcan j (by simp at hj; omega)) hcode hnrex hvex hevex hmp hmbm hsib M
      (by simp; omega)
    obtain ⟨imm, z, hread, hz, hb⟩ := himm (s.pc.toBitVec + BitVec.ofNat 64 (M + n))
      (fun j hj => by
        have := bytes_tail hXT hbytes j (by omega); rw [hXl] at this; exact this)
      (fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hcan _ (by omega))
    obtain ⟨p, a, zz, sg, cs, hexec⟩ := imul_rmi32_67_exec_run hm M n isz hn hi4 hi1 (by omega)
      (fun j hj => hcan j (by omega)) hlck hadr hseg (by simpa using hopr) hW hop' hisz
      (fun seg hs => operand_mem67_run_nib hm 4 seg true _ hmod3 hnr _ (hea M (by simp; omega))
        (rme_size4_run hm hrip (fun j hj => hcw j (by omega))
          (fun j => (bs1[j]?.getD 0).toBitVec) hmb seg hs _)) (zx_mem64 (by decide) _) hread hz
      hb hf
    rw [hreg, hrd, sw32_zx64, rbAccN_ofBytes] at hexec
    have hrun := hfde.trans hexec
    rw [← hl'] at hrun
    generalize BitVec.ofInt (8 * 4) (Int.ofBytes bs1) = A at hstep hrun
    rw [← bool_to_bits_getLsbD p, ← bool_to_bits_getLsbD a,
      ← bool_to_bits_getLsbD zz, ← bool_to_bits_getLsbD sg] at hrun
    obtain ⟨hQ, hC⟩ := hstep (sg.getLsbD 0) (zz.getLsbD 0) (a.getLsbD 0) (p.getLsbD 0)
    exact sim_gpr_flags_rip hR d hf _ _ _ _ _ _ cs hrun hQ rfl rfl rfl rfl rfl
      (by simp [hlen, ← hpc]) hC.1
  rcases hsh2 with ⟨hT, hsh⟩ | ⟨hT, hsh⟩
  · simp only [Enc.immS8] at hT
    obtain ⟨hTe, hin⟩ := tail_num hT
    rw [hvv] at hTe hin
    change GShape _ _ ([0x67] ++ [] ++ rx ++ [0x6b]) (Enc.regNum d) _ T bs at hsh
    refine post 0x6B 1 (.inr rfl) rfl (by decide) (by decide) (by rw [hTe]; simp [Enc.leBytes])
      hsh fun x hx hcx => ⟨_, _, rme_size1_run hm hrip (by simpa using hcx 0 (by decide))
        (fun j => ((T[j]?.getD 0).toBitVec)) (by simpa using hx 0 (by decide)) 1 (by decide)
        _ _ _, fun σ' => by
          rw [show (8 *i ((1 : Nat) : Int)) = ash_left_int ((1 : Nat) : Int) 3 from rfl]
          exact logext8 _ σ', ?_⟩
    rw [show (8 *i (4 : Int)) = ash_left_int 4 3 from rfl, bits_loghead32, hTe, rbAcc_leBytes,
      imm8_32 _ (by simpa [show (Width.W32 != Width.W64) = true from rfl] using hin)]
  · simp only [Enc.immFull] at hT
    obtain ⟨hTe, hin⟩ := tail_num hT
    rw [hvv] at hTe hin
    change GShape _ _ ([0x67] ++ [] ++ rx ++ [0x69]) (Enc.regNum d) _ T bs at hsh
    refine post 0x69 4 (.inl rfl) rfl (by decide) (by decide) (by rw [hTe]; simp [Enc.leBytes])
      hsh fun x hx hcx => ⟨_, _, rme_size4_run hm hrip (fun j hj => hcx j (by omega))
        (fun j => ((T[j]?.getD 0).toBitVec)) hx 1 (by decide) _, fun σ' => by
          rw [show (8 *i ((4 : Nat) : Int)) = ash_left_int ((4 : Nat) : Int) 3 from rfl]
          exact logext32 _ σ', ?_⟩
    rw [show (8 *i (4 : Int)) = ash_left_int 4 3 from rfl, bits_loghead32, hTe, rbAcc_leBytes,
      BitVec.ofInt_toInt]

end KrakenRefinement.Sim.AddrAny
