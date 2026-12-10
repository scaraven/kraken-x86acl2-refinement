import KrakenRefinement.Sim.Forms.Rmw.Decode
import KrakenRefinement.Sim.Forms.Rmw.EncMI
import KrakenRefinement.Sim.Lib.AddrAnyImm

/-!
# Stage T5: fetch and decode of a one-byte-opcode memory form at any address-size-64 operand

`mem_decode_any` is S4's `mem_decode` (`Sim/Forms/Rmw/Decode.lean`) for every operand `A` the
encoder emits (`GShape`, S7): the same decoded facts, without the no-rip clause, and with the
effective address stated for the model's immediate count `k` whenever `k` is the tail's length
(S7's `OpAtG`): rip-relative, the address is relative to the end of the instruction.
`ff_gshape` is S4's `ff_ashape_ix` (the encoder's candidate list resolved by `firstFit`) for
every operand.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.AddrAny

namespace KrakenRefinement.Sim.Rmw

/-- `ff_ashape_ix` for every address-size-64 operand: a one-candidate-per-operand ModRM form
resolved by `firstFit` has the bytes `GShape`. -/
theorem ff_gshape {L : Labels} {a : Int64} {ch : Enc.Choice} {bs : List UInt8}
    {pre opc : List UInt8} {W : Bool} {rc : Enc.RegCode} {tl : List Enc.Piece} {A : AddrExpr}
    (hff : (Enc.memMod .W64 ch A >>= fun m =>
      Enc.withModRM pre W rc m opc [tl]) >>= Enc.firstFit L a = some bs) :
    AOk A ∧ ∃ rx T,
      Enc.rex W (decide (8 ≤ rc.num)) (ixX A.idx) (baseB A) rc.needRex rc.noRex = some rx ∧
      (tl.mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
      GShape L a (pre ++ rx ++ opc) rc.num A T bs := by
  obtain ⟨base, ix, e⟩ := A
  match base with
  | some (.reg b) =>
    obtain ⟨hok, rx, T, hr, hT, hs⟩ := ff_ashape_ix hff
    exact ⟨⟨hok, fun h => by cases h⟩, rx, T, hr, hT, hs⟩
  | some .rip =>
    cases ix with
    | some ai => simp [Enc.memMod] at hff
    | none =>
      rw [memMod_rip] at hff
      simp only [Option.bind_eq_bind, Option.bind_some] at hff
      cases hw : Enc.withModRM pre W rc _ opc [tl] with
      | none => rw [hw] at hff; cases hff
      | some cs =>
        rw [hw] at hff
        obtain ⟨rx, T, hr, hT, hs, hv⟩ := ff_one (S := []) ⟨rfl, rfl, rfl⟩ rfl hw hff
        exact ⟨⟨trivial, fun _ => rfl⟩, rx, T, hr, hT, by simpa [GShape] using hs, hv⟩
  | none =>
    have hok : IxOk ix := by
      cases ix with
      | none => trivial
      | some ai =>
        obtain ⟨x, s⟩ := ai
        by_cases hx : x = .rsp
        · subst hx; simp [Enc.memMod] at hff
        · exact hx
    rw [memMod_nobase _ _ _ hok] at hff
    simp only [Option.bind_eq_bind, Option.bind_some] at hff
    cases hw : Enc.withModRM pre W rc _ opc [tl] with
    | none => rw [hw] at hff; cases hff
    | some cs =>
      rw [hw] at hff
      obtain ⟨rx, T, hr, hT, hs, hv⟩ := ff_one (S := [sibN ix]) ⟨rfl, rfl, rfl⟩ rfl hw hff
      refine ⟨⟨hok, fun h => by cases h⟩, rx, T, hr, hT, by simpa [GShape] using hs, ?_⟩
      simpa [Enc.dispFits, Enc.dispVal] using hv

variable [SailChoice]

/-- `mem_decode` for every address-size-64 operand `A` (`GShape`). -/
theorem mem_decode_any {σ : XState} (hm : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {w : Width} {rc : Enc.RegCode} {opc : UInt8}
    (hfa : OpFacts opc) {L : Labels} {a : Int64} (hpa : a.toBitVec = pc) {A : AddrExpr}
    {rx T bs : List UInt8} (hT4 : T.length ≤ 4)
    (hrex : Enc.rex (Enc.opsz w).2 (decide (8 ≤ rc.num)) (ixX A.idx) (baseB A)
      rc.needRex rc.noRex = some rx)
    (hsh : GShape L a ((Enc.opsz w).1 ++ rx ++ [opc]) rc.num A T bs) (hok : AOk A)
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) {kr : Reg64s}
    (hregs : ∀ q, gprGet? σ.regs q = some (kr.get64 q)) :
    ∃ pf M d modrm sib,
      (x86_fetch_decode_execute ()).run σ =
        (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
          ((pc + BitVec.ofNat 64 M).setWidth 48) pf (rxv rx) opc.toBitVec modrm sib).run σ ∧
      _get_prefixes_lck pf = 0 ∧ _get_prefixes_adr pf = 0 ∧ _get_prefixes_seg pf = 0 ∧
      _get_prefixes_opr pf = (if (Enc.opsz w).1 = [] then 0#8 else 0x66#8) ∧
      logbitp_bits 3 (rxv rx) = decide (w = .W64) ∧
      logbitp_bits 2 (rxv rx) = decide (8 ≤ rc.num) ∧
      (rc.needRex = true → rxv rx ≠ 0#8) ∧ (rc.noRex = true → rxv rx = 0#8) ∧
      _get_modr_m_mod modrm ≠ 3#2 ∧
      _get_modr_m_reg modrm = BitVec.ofNat 3 rc.num ∧ d ≤ 4 ∧
      bs.length = M + d + T.length ∧ bs.length ≤ 15 ∧
      (∀ k : BitVec 3, k.toNat = T.length →
        (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 M).setWidth 48) (rxv rx)
          (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib k).run σ =
          .ok (@krAddrAny L kr A ⟨a, a + Int64.ofNat bs.length⟩, (d : Int)) σ) ∧
      ∀ j < T.length, σ.mem[memKey (pc + BitVec.ofNat 64 (M + d) + BitVec.ofNat 64 j)]? =
        some ((T[j]?.getD 0).toBitVec) := by
  have hrxl := rx_len hrex
  obtain ⟨hW, hR, hX, hB, hnd, hrx⟩ := rex_rxv hrex
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hreg, hl, hea⟩ :=
    operand_any hm hrip hpa hsh hbytes hcan (rxv rx) hB hX hok hregs
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  have hpl : (Enc.opsz w).1.length ≤ 1 := by rcases opsz_pre w with h | h <;> simp [h]
  have hPl : ((Enc.opsz w).1 ++ rx ++ [opc]).length ≤ 3 := by simp; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr⟩ := decode_one hm hrip (pre := (Enc.opsz w).1)
    (opsz_pre w) hrx ⟨t, by simp [ht]⟩ hbytes sN (by omega)
    (fun j hj => hcan j (by omega)) hfa.code hfa.nrex hfa.vex hfa.evex hfa.mp hmbm hsib
    (((Enc.opsz w).1 ++ rx ++ [opc]).length + 1 + sN) rfl
  refine ⟨pf, ((Enc.opsz w).1 ++ rx ++ [opc]).length + 1 + sN, n, _, sb, hfde, hlck, hadr, hseg,
    hopr, by rw [hW, opsz_W], hR, fun h => hnd h, fun h => rex_noforbid hrex h, hmod3, hreg,
    hn, by omega, by omega, fun k hk => hea _ k rfl hk, ?_⟩
  intro j hj
  have hXl : X.length = ((Enc.opsz w).1 ++ rx ++ [opc]).length + 1 + sN + n := by
    have := congrArg List.length hXT; simp at this hl ⊢; omega
  have := bytes_tail hXT hbytes j hj
  rwa [hXl] at this

end KrakenRefinement.Sim.Rmw
