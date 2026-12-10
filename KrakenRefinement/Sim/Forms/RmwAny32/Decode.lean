import KrakenRefinement.Sim.Forms.RmwAny.Decode
import KrakenRefinement.Sim.Forms.RmwAny32.Kraken

/-!
# Stage T5 (pass 2): fetch and decode of a one-byte-opcode memory form at address size 32

* `ff_gshape32`: `ff_gshape` (`RmwAny/Decode.lean`) at address size 32, S7's `enc_gshape32` from
  the candidate list instead of the encoder: the bytes are `67 ++ pre ++ REX ++ opc` and the
  `GShape` of the operand with its address-size-32 displacement literal (`dispA32`); a `rip`
  base has no encoding;
* `mem_decode_any32`: `mem_decode_any` after `67`: the decoded facts with `adr = 67`, and the
  model's effective address at `p4 = true`, for every immediate count `k` (the operand is never
  rip-relative, so the count does not matter, `effaddr_imm_irrel`), equal to Kraken's
  `krAddrAny32`;
* `kAny32_ctx`: Kraken's address over directive `k` is the one over the encoder's range.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Sim.Narrow KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.AddrAny
open KrakenRefinement.Sim.Addr32

namespace KrakenRefinement.Sim.Rmw

/-- `ff_one` with the address-size prefix `67`. -/
theorem ff_one67 {L : Labels} {a : Int64} {pre opc : List UInt8} {W : Bool} {rc : Enc.RegCode}
    {tl : List Enc.Piece} {m : Enc.Mod} {mb : UInt8} {S : List UInt8} {e : ConstExpr}
    {ok : Int → Bool} {cs : List (List Enc.Piece)} {bs : List UInt8}
    (hm : m.addrPre = [0x67] ∧ m.needRex = false ∧ m.noRex = false)
    (hbody : m.body rc.num = [Enc.Piece.lit mb :: (Enc.lits S ++ [.num e 4 ok])])
    (hw : Enc.withModRM pre W rc m opc [tl] = some cs) (hf : Enc.firstFit L a cs = some bs) :
    ∃ rx T, Enc.rex W (decide (8 ≤ rc.num)) m.x m.b rc.needRex rc.noRex = some rx ∧
      (tl.mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
      let v := (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
      bs = ([0x67] ++ pre ++ rx ++ opc) ++ mb :: (S ++ (Enc.leBytes v 4 ++ T)) ∧
        ok v = true := by
  obtain ⟨h1, h2, h3⟩ := hm
  cases hr : Enc.rex W (decide (8 ≤ rc.num)) m.x m.b rc.needRex rc.noRex with
  | none => simp [Enc.withModRM, hr, h2, h3] at hw
  | some rx =>
    simp only [Enc.withModRM, h2, h3, Bool.or_false, hr, h1, hbody,
      Option.bind_eq_bind, Option.bind_some, List.flatMap_cons, List.flatMap_nil, List.map_cons,
      List.map_nil, List.append_nil, Option.some.injEq] at hw
    subst hw
    obtain ⟨c, hc, hres⟩ := firstFit_mem hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    obtain ⟨D, T, hD, hT, hbs⟩ := resolve_form hres
    refine ⟨rx, T, rfl, hT, ?_⟩
    intro v
    simp only [List.mapM_cons, List.mapM_nil, pieceRes] at hD
    split at hD
    · simp at hD; subst hD; exact ⟨by simpa using hbs, by assumption⟩
    · simp at hD

/-- `ff_gshape` at address size 32: a one-candidate-per-operand ModRM form resolved by
`firstFit` has the bytes `67 ++ pre ++ REX ++ opc` and the `GShape` of `dispA32 A`. -/
theorem ff_gshape32 {L : Labels} {a : Int64} {ch : Enc.Choice} {bs : List UInt8}
    {pre opc : List UInt8} {W : Bool} {rc : Enc.RegCode} {tl : List Enc.Piece} {A : AddrExpr}
    (hff : (Enc.memMod .W32 ch A >>= fun m =>
      Enc.withModRM pre W rc m opc [tl]) >>= Enc.firstFit L a = some bs) :
    AOk A ∧ A.base ≠ some .rip ∧ ∃ rx T,
      Enc.rex W (decide (8 ≤ rc.num)) (ixX A.idx) (baseB A) rc.needRex rc.noRex = some rx ∧
      (tl.mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
      GShape L a ([0x67] ++ pre ++ rx ++ opc) rc.num
        (dispA32 A (@ConstExpr.interp! L A.disp ⟨a, a + Int64.ofNat bs.length⟩).toInt) T bs := by
  obtain ⟨base, ix, e⟩ := A
  match base with
  | some (.reg b) =>
    have key : ∀ {X : Bool}, (Enc.memMod .W32 ch ⟨some (.reg b), ix, e⟩ =
        some (Enc.Mod.mk X (decide (8 ≤ Enc.regNum b)) false false [0x67] fun reg =>
          (Enc.dispCands .W32 ch (Enc.regNum b % 8 != 5) e).map fun y =>
            Enc.Piece.lit (Enc.modrm y.1 reg (rmB b ix)) :: (Enc.lits (sibB b ix) ++ y.2))) →
        ∃ rx T, Enc.rex W (decide (8 ≤ rc.num)) X (decide (8 ≤ Enc.regNum b)) rc.needRex
            rc.noRex = some rx ∧
          (tl.mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
          AShape L a ([0x67] ++ pre ++ rx ++ opc) rc.num b ix
            (dispE (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt) T bs := by
      intro X hm
      rw [hm] at hff
      cases hr : Enc.rex W (decide (8 ≤ rc.num)) X (decide (8 ≤ Enc.regNum b)) rc.needRex
        rc.noRex with
      | none => simp [Enc.withModRM, hr] at hff
      | some rx =>
        simp only [Enc.withModRM, hr, Bool.or_false, Option.bind_eq_bind,
          Option.bind_some] at hff
        refine ⟨rx, ?_⟩
        obtain ⟨T, hT, hc⟩ := ff_shape32 (H := [0x67] ++ pre ++ rx ++ opc) hff
        refine ⟨T, rfl, hT, ?_⟩
        unfold AShape CShape
        simp only [dispE_toInt]
        rcases hc with ⟨h1, h2, h3⟩ | hc | hc
        · exact Or.inl ⟨h1, h2, by simpa using h3⟩
        · exact Or.inr (Or.inl hc)
        · exact Or.inr (Or.inr hc)
    cases ix with
    | none => exact ⟨⟨trivial, fun h => by cases h⟩, by simp, key (memMod32_bd _ _ _)⟩
    | some ai =>
      obtain ⟨x, s⟩ := ai
      by_cases hx : x = .rsp
      · subst hx; simp [Enc.memMod] at hff
      · exact ⟨⟨hx, fun h => by cases h⟩, by simp, key (memMod32_bi _ _ _ _ _ hx)⟩
  | some .rip =>
    cases ix <;> simp [Enc.memMod, show (Width.W32 != Width.W64) = true from rfl] at hff
  | none =>
    have hok : IxOk ix := by
      cases ix with
      | none => trivial
      | some ai =>
        obtain ⟨x, s⟩ := ai
        by_cases hx : x = .rsp
        · subst hx; simp [Enc.memMod] at hff
        · exact hx
    rw [memMod32_nobase _ _ _ hok] at hff
    simp only [Option.bind_eq_bind, Option.bind_some] at hff
    cases hw : Enc.withModRM pre W rc _ opc [tl] with
    | none => rw [hw] at hff; cases hff
    | some cs =>
      rw [hw] at hff
      obtain ⟨rx, T, hr, hT, hs, hv⟩ := ff_one67 (S := [sibN ix]) ⟨rfl, rfl, rfl⟩ rfl hw hff
      refine ⟨⟨hok, fun h => by cases h⟩, by simp, rx, T, hr, hT, ?_⟩
      refine ⟨?_, ?_⟩
      · simp only [dispA32, dispE_toInt, leBytes_dispVal32 _ (show 4 ≤ 4 by omega)]
        simpa using hs
      · simp only [dispA32, dispE_toInt]
        simpa [Enc.dispFits] using hv

theorem kAny32_ctx {hints : Nat → Enc.enc.Hint} [Host] (k : Nat) (regs : Reg64s)
    (mA : AddrExpr) {bs : List UInt8} (hlen : bs.length = Host.layout.instrSize k) :
    kAny32 k regs mA = krAddrAny32 regs mA
      ⟨(ctxAt Enc.enc hints k).addr, (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩ := by
  simp only [kAny32, nxt, ctxAt, hlen]

variable [SailChoice]

/-- `mem_decode_any` at address size 32 (`67`), for every operand `A` the encoder emits there
(`GShape` of `dispA32 A`, never rip-relative). -/
theorem mem_decode_any32 {σ : XState} (hm : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {w : Width} {rc : Enc.RegCode} {opc : UInt8}
    (hfa : OpFacts opc) {L : Labels} {a : Int64} {A : AddrExpr}
    {rx T bs : List UInt8} (hT4 : T.length ≤ 4)
    (hrex : Enc.rex (Enc.opsz w).2 (decide (8 ≤ rc.num)) (ixX A.idx) (baseB A)
      rc.needRex rc.noRex = some rx)
    (hsh : GShape L a ([0x67] ++ (Enc.opsz w).1 ++ rx ++ [opc]) rc.num
      (dispA32 A (@ConstExpr.interp! L A.disp ⟨a, a + Int64.ofNat bs.length⟩).toInt) T bs)
    (hok : AOk A) (hnr : A.base ≠ some .rip)
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) {kr : Reg64s}
    (hregs : ∀ q, gprGet? σ.regs q = some (kr.get64 q)) :
    ∃ pf M d modrm sib,
      (x86_fetch_decode_execute ()).run σ =
        (one_byte_opcode_execute .Mode_64bit (pc.setWidth 48)
          ((pc + BitVec.ofNat 64 M).setWidth 48) pf (rxv rx) opc.toBitVec modrm sib).run σ ∧
      _get_prefixes_lck pf = 0 ∧ _get_prefixes_adr pf = 0x67#8 ∧ _get_prefixes_seg pf = 0 ∧
      _get_prefixes_opr pf = (if (Enc.opsz w).1 = [] then 0#8 else 0x66#8) ∧
      logbitp_bits 3 (rxv rx) = decide (w = .W64) ∧
      logbitp_bits 2 (rxv rx) = decide (8 ≤ rc.num) ∧
      (rc.needRex = true → rxv rx ≠ 0#8) ∧ (rc.noRex = true → rxv rx = 0#8) ∧
      _get_modr_m_mod modrm ≠ 3#2 ∧
      _get_modr_m_reg modrm = BitVec.ofNat 3 rc.num ∧ d ≤ 4 ∧
      bs.length = M + d + T.length ∧ bs.length ≤ 15 ∧
      (∀ k : BitVec 3, k.toNat = T.length →
        (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 M).setWidth 48) (rxv rx)
          (_get_modr_m_r_m modrm) (_get_modr_m_mod modrm) sib k).run σ =
          .ok (@krAddrAny32 L kr A ⟨a, a + Int64.ofNat bs.length⟩, (d : Int)) σ) ∧
      ∀ j < T.length, σ.mem[memKey (pc + BitVec.ofNat 64 (M + d) + BitVec.ofNat 64 j)]? =
        some ((T[j]?.getD 0).toBitVec) := by
  have hrxl := rx_len hrex
  obtain ⟨hW, hR, hX, hB, hnd, hrx⟩ := rex_rxv hrex
  obtain ⟨md, sN, n, sb, hmd, hn, hmbm, hsib, hmod3, hn5, hreg, hl, hea⟩ :=
    operand_any32 hm hrip hsh hbytes hcan (rxv rx) hB hX hok hnr hregs
  obtain ⟨⟨t, ht⟩, X, hXT⟩ := gshape_split hsh
  have hs1 : sN ≤ 1 := by rcases hsib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  have hpl : (Enc.opsz w).1.length ≤ 1 := by rcases opsz_pre w with h | h <;> simp [h]
  have hPl : ([0x67] ++ (Enc.opsz w).1 ++ rx ++ [opc]).length ≤ 4 := by simp; omega
  obtain ⟨pf, hfde, hlck, hadr, hseg, hopr, -⟩ := decode_one32 hm hrip (pre := (Enc.opsz w).1)
    (opsz_pre w) hrx ⟨t, by simp [ht]⟩ hbytes sN (by omega)
    (fun j hj => hcan j (by omega)) hfa.code hfa.nrex hfa.vex hfa.evex hfa.mp hmbm hsib
    (([0x67] ++ (Enc.opsz w).1 ++ rx ++ [opc]).length + 1 + sN) rfl
  refine ⟨pf, ([0x67] ++ (Enc.opsz w).1 ++ rx ++ [opc]).length + 1 + sN, n,
    (Enc.modrm md rc.num (rmG A)).toBitVec, sb, ?_, hlck, hadr, hseg, hopr, ?_, hR,
    fun h => hnd h, fun h => rex_noforbid hrex h, hmod3, hreg, hn, ?_, ?_, ?_, ?_⟩
  · exact hfde
  · rw [hW, opsz_W]
  · omega
  · omega
  · intro k _
    rw [effaddr_imm_irrel _ _ _ _ _ _ _ hn5]; exact hea _ rfl
  intro j hj
  have hXl : X.length = ([0x67] ++ (Enc.opsz w).1 ++ rx ++ [opc]).length + 1 + sN + n := by
    have := congrArg List.length hXT
    rw [List.length_append] at this
    omega
  have := bytes_tail hXT hbytes j hj
  rwa [hXl] at this

end KrakenRefinement.Sim.Rmw
