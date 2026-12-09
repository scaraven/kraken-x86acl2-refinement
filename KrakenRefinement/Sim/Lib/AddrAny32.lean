import KrakenRefinement.Sim.Lib.AddrAny
import KrakenRefinement.Sim.Forms.Addr32.Decode

/-!
# Stage S7 (pass 4): the address bridge at address size 32, every encodable operand

At address size 32 (`Instr.regular .W32 …`) the encoder (`Enc.memMod .W32`) emits `67` and then
the bytes of the address-size-64 operand, with the displacement chosen by its value modulo `2^32`
(`Enc.dispVal .W32`); it refuses a `rip` base (eip-relative has no Kraken encoding). Two shapes:
* a base register (with or without an index): E5's `enc_ashape_ix32`;
* no base: ModRM mod = 00, r/m = 100, a SIB byte with base field 101 (`sibN`), disp32; never
  ModRM 00/101, which is (e)ip-relative in 64-bit mode.

Kraken's address (`krAddrAny32`, `AddrExpr.interp` at `.W32`) is the 32-bit sum, zero-extended;
the model's effective address at `p4 = true` is the address-size-64 one truncated to 32 bits and
zero-extended (`effaddr_p4_run`). So both sides reduce to the address-size-64 bridge of
`Sim/Lib/AddrAny.lean` with the displacement replaced by its address-size-32 literal (`dispA32`):

* `enc_gshape32`: the bytes of any encodable operand are `67 ++ pre ++ REX ++ opc` and the
  `GShape` of `dispA32 A` (rip refused);
* `krAddrAny32_eq`: Kraken's address is the truncated address-64 address of `dispA32 A`;
* `operand_any32`: the operand facts in the shape of `opAt_p4`, with Kraken's address.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem KrakenRefinement.Model.Addr32
open KrakenRefinement.Sim.NarrowMem KrakenRefinement.Sim.Addr32

namespace KrakenRefinement.Sim.AddrAny

/-- The operand with its displacement replaced by the literal of its address-size-32 value. -/
def dispA32 (A : AddrExpr) (v : Int) : AddrExpr := ⟨A.base, A.idx, dispE v⟩

/-- Kraken's address of any operand at address size 32, zero-extended to 64 bits. -/
def krAddrAny32 [Labels] (regs : Reg64s) (A : AddrExpr) (p : Std.Rco Int64) : BitVec 64 :=
  (@AddrExpr.interp _ ⟨.W32⟩ A regs p).zeroExtend 64

/-- The address-size-32 address of the operand `mA` over the instruction range of directive `k`. -/
abbrev addrMA32A [Host] (k : Nat) (mA : AddrExpr) (dat : MachineData) : BitVec 64 :=
  krAddrAny32 dat.regs mA ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩

theorem krAddrAny32_reg [Labels] (regs : Reg64s) (b : Reg64) (ix : Option AddrIndex)
    (e : ConstExpr) (p : Std.Rco Int64) :
    krAddrAny32 regs ⟨some (.reg b), ix, e⟩ p = krAddrIx32 regs b ix e p := rfl

theorem krAddrAny32_setWidth [Labels] (regs : Reg64s) (A : AddrExpr) (p : Std.Rco Int64) :
    ((krAddrAny32 regs A p).setWidth 32).setWidth 64 = krAddrAny32 regs A p := by
  apply BitVec.eq_of_toNat_eq
  simp only [krAddrAny32, BitVec.toNat_setWidth, BitVec.zeroExtend_eq_setWidth]
  have := (@AddrExpr.interp _ ⟨.W32⟩ A regs p).isLt
  simp only [Width.bits] at this
  omega

/-- Kraken's address-32 address of a base-less operand: the truncated address-64 address with the
substituted displacement, over any range `q` for the literal. -/
theorem krAddrAny32_none [Labels] (regs : Reg64s) (ix : Option AddrIndex) (e : ConstExpr)
    (p q : Std.Rco Int64) :
    krAddrAny32 regs ⟨none, ix, e⟩ p =
      ((krAddrAny regs ⟨none, ix, dispE (e.interp! p).toInt⟩ q).setWidth 32).setWidth 64 := by
  have hd := dispVal32_emod (e.interp! p).toInt
  have he : BitVec.ofInt 32 ((dispE (e.interp! p).toInt).interp! q).toInt =
      BitVec.ofInt 32 (e.interp! p).toInt := by
    rw [dispE_toInt]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt]; omega
  have hx : ∀ r : BitVec 64, BitVec.extractLsb' 0 32 r = r.setWidth 32 := by
    intro r; apply BitVec.eq_of_toNat_eq; simp
  simp only [krAddrAny32, krAddrAny, AddrExpr.interp, BitVec.zeroExtend_eq_setWidth,
    BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by omega)]
  simp only [Width.bits, setWidth32_ofInt]
  cases ix with
  | none => simp only [Int.zero_add, Int.add_zero, he]
  | some ai =>
    obtain ⟨x, s⟩ := ai
    simp only [Int.zero_add, BitVec.ofInt_add, BitVec.ofInt_mul, he, BitVec.toAddressSize,
      BitVec.signed, BitVec.take, BitVec.ofInt_toInt, ofInt32_toInt, Width.bits]
    simp [hx]

/-- Kraken's address-32 address of any operand but `rip` is the truncated address-64 address of
`dispA32 A`. -/
theorem krAddrAny32_eq [Labels] (regs : Reg64s) (A : AddrExpr) (hA : A.base ≠ some .rip)
    (p q : Std.Rco Int64) :
    krAddrAny32 regs A p =
      ((krAddrAny regs (dispA32 A (A.disp.interp! p).toInt) q).setWidth 32).setWidth 64 := by
  obtain ⟨base, ix, e⟩ := A
  match base, hA with
  | some (.reg b), _ => exact krAddrIx32_eq regs b ix e p q
  | none, _ => exact krAddrAny32_none regs ix e p q

/-! ## Encoder side -/

theorem memMod32_nobase (ch : Enc.Choice) (ix : Option AddrIndex) (e : ConstExpr)
    (hix : IxOk ix) :
    Enc.memMod .W32 ch ⟨none, ix, e⟩ =
      some { x := ixX ix, addrPre := [0x67],
             body := fun reg => [[.lit (Enc.modrm 0 reg 4), .lit (sibN ix),
               .num e 4 (Enc.dispFits .W32 32)]] } := by
  cases ix with
  | none => rfl
  | some ai =>
    obtain ⟨x, s⟩ := ai
    simp only [IxOk] at hix
    simp only [Enc.memMod, hix, ↓reduceIte, ixX, sibN, sibIdx]
    rfl

/-- `enc_one` with the address-size prefix `67`. -/
theorem enc_one67 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {i : Instr}
    {bs : List UInt8} {pre opc : List UInt8} {W : Bool} {rc : Enc.RegCode} {tl : List Enc.Piece}
    {m : Enc.Mod} {mb : UInt8} {S : List UInt8} {e : ConstExpr} {ok : Int → Bool}
    (hm : m.addrPre = [0x67] ∧ m.needRex = false ∧ m.noRex = false)
    (hbody : m.body rc.num = [Enc.Piece.lit mb :: (Enc.lits S ++ [.num e 4 ok])])
    (hop : Enc.encodeAt L a h i = (some m >>= fun m =>
      Enc.withModRM pre W rc m opc [tl]) >>= Enc.firstFit L a)
    (he : Enc.encode L a n h i = some bs) :
    n = bs.length ∧ ∃ rx T,
      Enc.rex W (decide (8 ≤ rc.num)) m.x m.b rc.needRex rc.noRex = some rx ∧
      (tl.mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
      let v := (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
      bs = ([0x67] ++ pre ++ rx ++ opc) ++ mb :: (S ++ (Enc.leBytes v 4 ++ T)) ∧
        ok v = true := by
  obtain ⟨h1, h2, h3⟩ := hm
  simp only [Enc.encode, hop] at he
  cases hr : Enc.rex W (decide (8 ≤ rc.num)) m.x m.b rc.needRex rc.noRex with
  | none => simp [Enc.withModRM, hr, h2, h3] at he
  | some rx =>
    simp only [Option.bind_eq_bind, Option.bind_some, Enc.withModRM, h2, h3, Bool.or_false,
      hr, h1, hbody, List.flatMap_cons, List.flatMap_nil, List.map_cons,
      List.map_nil, List.append_nil] at he
    split at he
    · rename_i bs' hbs'
      split at he
      · rename_i hl
        cases he
        refine ⟨hl.symm, rx, ?_⟩
        obtain ⟨c, hc, hres⟩ := firstFit_mem hbs'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc
        obtain ⟨D, T, hD, hT, hbs⟩ := resolve_form hres
        refine ⟨T, rfl, hT, ?_⟩
        intro v
        simp only [List.mapM_cons, List.mapM_nil, pieceRes] at hD
        split at hD
        · simp at hD; subst hD; exact ⟨by simpa using hbs, by assumption⟩
        · simp at hD
      · cases he
    · cases he

/-- The bytes of any ModRM memory form at address size 32, every encodable operand (no `rip`
base, no `rsp` index), under every hint: `67 ++ pre ++ REX ++ opc` and the address-64 shape of the
operand with the address-size-32 displacement literal. -/
theorem enc_gshape32 {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {i : Instr}
    {bs : List UInt8} {pre opc : List UInt8} {W : Bool} {rc : Enc.RegCode} {tl : List Enc.Piece}
    {A : AddrExpr}
    (hop : Enc.encodeAt L a h i = (Enc.memMod .W32 h.disp A >>= fun m =>
      Enc.withModRM pre W rc m opc [tl]) >>= Enc.firstFit L a)
    (he : Enc.encode L a n h i = some bs) :
    AOk A ∧ A.base ≠ some .rip ∧ n = bs.length ∧ ∃ rx T,
      Enc.rex W (decide (8 ≤ rc.num)) (ixX A.idx) (baseB A) rc.needRex rc.noRex = some rx ∧
      (tl.mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
      GShape L a ([0x67] ++ pre ++ rx ++ opc) rc.num
        (dispA32 A (@ConstExpr.interp! L A.disp ⟨a, a + Int64.ofNat bs.length⟩).toInt)
        T bs := by
  obtain ⟨base, ix, e⟩ := A
  match base with
  | some (.reg b) =>
    obtain ⟨hok, hn, rx, T, hr, hT, hs⟩ := enc_ashape_ix32 hop he
    exact ⟨⟨hok, fun h => by cases h⟩, by simp, hn, rx, T, hr, hT, hs⟩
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
    obtain ⟨hn, rx, T, hr, hT, hs, hv⟩ :=
      enc_one67 (S := [sibN ix]) ⟨rfl, rfl, rfl⟩ rfl hop he
    refine ⟨⟨hok, fun h => by cases h⟩, by simp, hn, rx, T, hr, hT, ?_⟩
    have hv' := dispVal32_range (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
    refine ⟨?_, ?_⟩
    · simp only [dispA32, dispE_toInt, leBytes_dispVal32 _ (show 4 ≤ 4 by omega)]
      simpa using hs
    · simp only [dispA32, dispE_toInt]
      simpa [Enc.dispFits] using hv

/-! ## Model side -/

variable [SailChoice]

/-- `OpAt` (address size 64, with its no-rip clause) for a base-less operand. -/
theorem operand_none {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {L : Labels} {a : Int64}
    {P : List UInt8} {rg : Nat} {ix : Option AddrIndex} {e : ConstExpr} {T bs : List UInt8}
    (hsh : GShape L a P rg ⟨none, ix, e⟩ T bs)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) (rx : BitVec 8)
    (hX : logbitp_bits 1 rx = ixX ix)
    (hok : IxOk ix) {kr : Reg64s} (hregs : ∀ q, gprGet? σ.regs q = some (kr.get64 q)) :
    OpAt σ pc P rg 4 rx T bs
      (@krAddrAny L kr ⟨none, ix, e⟩ ⟨a, a + Int64.ofNat bs.length⟩) := by
  obtain ⟨hbs, hv⟩ := (show _ ∧ _ from hsh)
  generalize hvv : (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩) = x at hbs hv
  obtain ⟨hmd, hrg, hrm⟩ := modrm_fields 0 rg 4 (by decide) (by decide)
  have hm := bytes_after (hbs ▸ hb) 0 (by simp)
  have hs1 := bytes_after (hbs ▸ hb) 1 (by simp)
  simp only [Nat.add_zero, List.getElem?_cons_zero, Option.getD_some,
    List.getElem?_cons_succ] at hm hs1
  obtain ⟨hb5, hsc⟩ := sibN_fields ix
  refine ⟨0, 1, 4, (sibN ix).toBitVec, by decide, by decide, hm, Or.inr ⟨rfl, by
    rw [modrm_sib_p rg 4 (by decide)]; decide, hs1⟩, by rw [hmd]; decide,
    fun _ => by rw [hrm]; decide, hrg, by rw [hbs]; simp [Enc.leBytes]; omega, ?_⟩
  intro M hM
  subst hM
  have hd : ∀ j < 4, σ.mem[memKey (pc + BitVec.ofNat 64 (P.length + 1 + 1) +
      BitVec.ofNat 64 j)]? = some (((Enc.leBytes x.toInt 4)[j]?.getD 0).toBitVec) := by
    intro j hj
    have := bytes_after (hbs ▸ hb) (j + 2) (by simp [Enc.leBytes]; omega)
    rw [add_ofNat_add_ofNat, show P.length + 1 + 1 + j = P.length + (j + 2) by omega]
    simpa [List.getElem?_append_left (show j < (Enc.leBytes x.toInt 4).length by
      simp [Enc.leBytes]; omega)] using this
  have hx : ∀ j ≤ 3, Canonical (pc + BitVec.ofNat 64 (P.length + 1 + 1) + BitVec.ofNat 64 j) :=
    fun j hj => by rw [add_ofNat_add_ofNat]; exact hc _ (by rw [hbs]; simp [Enc.leBytes]; omega)
  rw [hmd, hrm, show BitVec.ofNat 2 0 = 0#2 from rfl, show BitVec.ofNat 3 4 = 4#3 from rfl]
  cases ix with
  | none =>
    have hidx : SibIndex σ.regs rx (sibN none).toBitVec 0#64 := Or.inl ⟨by
      have : _get_sib_index (sibN none).toBitVec = 4#3 := by decide
      rw [this]; unfold reg_index
      rw [show logbitp_bits (BitVec.toNatInt 1#2) rx = false from hX]; decide, rfl⟩
    rw [effaddr_nobase_run h hrip hx _ hd rx _ hb5 0#3 hidx, rbAcc_leBytes,
      signExtend_ofInt (w := 8 * 4) (by decide) (by decide) hv, krAddrAny_none, ← hvv,
      ← int64_toBitVec]
    simp
  | some ai =>
    obtain ⟨xr, sc⟩ := ai
    have hxr : xr ≠ .rsp := hok
    obtain ⟨-, hsi, hss⟩ := sibIdx_fields sc xr .rbp
    have hri := regIdx_bit (k := 1#2) xr hX
    have hidx : SibIndex σ.regs rx (sibN (some ⟨xr, sc⟩)).toBitVec (kr.get64 xr) :=
      Or.inr ⟨by simp only [sibN]; rw [hsi, hri.2]; exact regIdx_x_ne xr hxr,
        by simp only [sibN]; rw [hsi, hri.1]; exact hregs xr⟩
    rw [effaddr_nobase_run h hrip hx _ hd rx _ hb5 0#3 hidx, rbAcc_leBytes,
      signExtend_ofInt (w := 8 * 4) (by decide) (by decide) hv, krAddrAny_noneIx, ← hvv,
      ← int64_toBitVec]
    simp only [sibN] at hss ⊢
    rw [hss]
    rfl

/-- The operand facts at address size 32 for every encodable operand (a base register or none),
in the shape of `opAt_p4`, with the effective address Kraken's `krAddrAny32`. -/
theorem operand_any32 {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {L : Labels} {a : Int64}
    {P : List UInt8} {rg : Nat} {A : AddrExpr} {T bs : List UInt8}
    (hsh : GShape L a P rg
      (dispA32 A (@ConstExpr.interp! L A.disp ⟨a, a + Int64.ofNat bs.length⟩).toInt) T bs)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) (rx : BitVec 8)
    (hB : logbitp_bits 0 rx = baseB A) (hX : logbitp_bits 1 rx = ixX A.idx)
    (hok : AOk A) (hnr : A.base ≠ some .rip) {kr : Reg64s}
    (hregs : ∀ q, gprGet? σ.regs q = some (kr.get64 q)) :
    ∃ md s n sb, md < 3 ∧ n ≤ 4 ∧
      σ.mem[memKey (pc + BitVec.ofNat 64 P.length)]? =
        some (Enc.modrm md rg (rmG A)).toBitVec ∧
      ((s = 0 ∧ x86_decode_sib_p (Enc.modrm md rg (rmG A)).toBitVec false = false ∧
          sb = 0#8) ∨
        (s = 1 ∧ x86_decode_sib_p (Enc.modrm md rg (rmG A)).toBitVec false = true ∧
          σ.mem[memKey (pc + BitVec.ofNat 64 (P.length + 1))]? = some sb)) ∧
      _get_modr_m_mod (Enc.modrm md rg (rmG A)).toBitVec ≠ 3#2 ∧
      (_get_modr_m_mod (Enc.modrm md rg (rmG A)).toBitVec = 0#2 →
        _get_modr_m_r_m (Enc.modrm md rg (rmG A)).toBitVec ≠ 5#3) ∧
      _get_modr_m_reg (Enc.modrm md rg (rmG A)).toBitVec = BitVec.ofNat 3 rg ∧
      bs.length = P.length + 1 + s + n + T.length ∧
      ∀ M, M = P.length + 1 + s →
      (x86_effective_addr .Mode_64bit true ((pc + BitVec.ofNat 64 M).setWidth 48)
        rx (_get_modr_m_r_m (Enc.modrm md rg (rmG A)).toBitVec)
        (_get_modr_m_mod (Enc.modrm md rg (rmG A)).toBitVec) sb 0#3).run σ =
          .ok (@krAddrAny32 L kr A ⟨a, a + Int64.ofNat bs.length⟩, (n : Int)) σ := by
  rw [krAddrAny32_eq kr A hnr _ ⟨a, a + Int64.ofNat bs.length⟩]
  obtain ⟨base, ix, e⟩ := A
  match base, hnr with
  | some (.reg b), _ =>
    exact opAt_p4 (operand_ix h hrip hsh hb hc rx hB hX hok.1 hregs)
  | none, _ =>
    exact opAt_p4 (operand_none h hrip hsh hb hc rx hX hok.1 hregs)

end KrakenRefinement.Sim.AddrAny
