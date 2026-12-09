import KrakenRefinement.Sim.Forms.NarrowMem.OperandIx
import KrakenRefinement.Sim.Lib.RipRel
import KrakenRefinement.Model.Lib.AddrAny

/-!
# Stage S7: one address bridge for every memory operand at address size 64

Kraken's memory operand is `AddrExpr = ⟨base, idx, disp⟩` with `base : Option RegOrRip`. The
encoder (`Enc.memMod .W64`) emits three shapes:
* a base register: `AShape` (ModRM mod 00/01/10, optional SIB, no/8/32-bit displacement);
* `rip` (no index): ModRM mod = 00, r/m = 101, disp32;
* no base (absolute `[disp32]` or `[x*s + disp32]`): ModRM mod = 00, r/m = 100, a SIB byte with
  base field 101, disp32. The encoder never emits mod = 00, r/m = 101 for a base-less operand,
  which in 64-bit mode would be rip-relative.

* `krAddrAny`: Kraken's address of any `A` at address size 64 (`AddrExpr.interp`);
* `AOk A`: the operand has an encoding (no `rsp` index; no index with `rip`);
* `GShape`: the bytes of any operand, `enc_gshape`: from the encoder, `gshape_split`;
* `OpAtG`: the decoded-operand facts (`OpAt` without the no-rip clause), with the effective
  address stated for the model's number `k` of immediate bytes after the displacement whenever `k`
  is the length of the tail `T` (rip-relative: the address is relative to the end of the
  instruction, which the model computes as the end of the displacement plus `k`);
* `operand_any`: `OpAtG` at Kraken's address, for every operand `GShape` admits.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem
open KrakenRefinement.Sim.NarrowMem

namespace KrakenRefinement.Sim.AddrAny

/-- The REX.B bit of the operand (the base register's high bit; no base register: 0). -/
def baseB (A : AddrExpr) : Bool :=
  match A.base with
  | some (.reg b) => decide (8 ≤ Enc.regNum b)
  | _ => false

/-- The operand has an encoding at address size 64: no `rsp` index, and no index with `rip`. -/
def AOk (A : AddrExpr) : Prop := IxOk A.idx ∧ (A.base = some .rip → A.idx = none)

/-- The SIB byte of a base-less operand: base field 101, index field 100 (no index) or the index
register's low bits, the scale. -/
def sibN : Option AddrIndex → UInt8
  | none => sibIdx .W8 .rsp .rbp
  | some ⟨x, s⟩ => sibIdx s x .rbp

/-- The ModRM `rm` field of the operand. -/
def rmG (A : AddrExpr) : Nat :=
  match A.base with
  | some (.reg b) => rmB b A.idx
  | some .rip => 5
  | none => 4

/-- The bytes `P ++ ModRM [SIB] [disp] T` of a ModRM memory form with operand `A`. -/
def GShape (L : Labels) (a : Int64) (P : List UInt8) (rg : Nat) (A : AddrExpr) (T bs : List UInt8) :
    Prop :=
  match A.base with
  | some (.reg b) => AShape L a P rg b A.idx A.disp T bs
  | some .rip =>
    let v := (@ConstExpr.interp! L A.disp ⟨a, a + Int64.ofNat bs.length⟩).toInt
    bs = P ++ Enc.modrm 0 rg 5 :: (Enc.leBytes v 4 ++ T) ∧ Enc.inS 32 v
  | none =>
    let v := (@ConstExpr.interp! L A.disp ⟨a, a + Int64.ofNat bs.length⟩).toInt
    bs = P ++ Enc.modrm 0 rg 4 :: (sibN A.idx :: (Enc.leBytes v 4 ++ T)) ∧ Enc.inS 32 v

/-- Kraken's address of any operand at address size 64. -/
def krAddrAny [Labels] (regs : Reg64s) (A : AddrExpr) (p : Std.Rco Int64) : BitVec 64 :=
  (@AddrExpr.interp _ ⟨.W64⟩ A regs p).zeroExtend 64

/-- The address of the operand `mA` over the instruction range of directive `k`. -/
abbrev addrMA [Host] (k : Nat) (mA : AddrExpr) (dat : MachineData) : BitVec 64 :=
  krAddrAny dat.regs mA ⟨Host.addrOf k, Host.addrOf k + Int64.ofNat (Host.layout.instrSize k)⟩

theorem krAddrAny_reg [Labels] (regs : Reg64s) (b : Reg64) (ix : Option AddrIndex) (e : ConstExpr)
    (p : Std.Rco Int64) : krAddrAny regs ⟨some (.reg b), ix, e⟩ p = krAddrIx regs b ix e p := rfl

theorem krAddrAny_rip [Labels] (regs : Reg64s) (ix : Option AddrIndex) (e : ConstExpr)
    (p : Std.Rco Int64) (hix : ix = none) :
    krAddrAny regs ⟨some .rip, ix, e⟩ p = p.upper.toBitVec + (e.interp! p).toBitVec := by
  subst hix; exact krAddrRip_eq regs e p

theorem krAddrAny_none [Labels] (regs : Reg64s) (e : ConstExpr) (p : Std.Rco Int64) :
    krAddrAny regs ⟨none, none, e⟩ p = (e.interp! p).toBitVec := by
  simp [krAddrAny, AddrExpr.interp, Width.bits]

theorem krAddrAny_noneIx [Labels] (regs : Reg64s) (x : Reg64) (s : Width) (e : ConstExpr)
    (p : Std.Rco Int64) :
    krAddrAny regs ⟨none, some ⟨x, s⟩, e⟩ p =
      (regs.get64 x <<< Enc.scaleBits s) + (e.interp! p).toBitVec := by
  simp [krAddrAny, AddrExpr.interp, BitVec.toAddressSize, BitVec.signed, BitVec.take, Width.bits]
  rw [BitVec.ofInt_add, Int64.toInt, BitVec.ofInt_toInt, BitVec.ofInt_mul, BitVec.ofInt_toInt,
    BitVec.shiftLeft_eq_mul_twoPow]
  cases s <;> rfl

/-! ## Encoder side -/

theorem memMod_rip (ch : Enc.Choice) (e : ConstExpr) :
    Enc.memMod .W64 ch ⟨some .rip, none, e⟩ =
      some { body := fun reg => [.lit (Enc.modrm 0 reg 5) :: [.num e 4 (Enc.inS 32)]] } := rfl

theorem memMod_nobase (ch : Enc.Choice) (ix : Option AddrIndex) (e : ConstExpr) (hix : IxOk ix) :
    Enc.memMod .W64 ch ⟨none, ix, e⟩ =
      some { x := ixX ix,
             body := fun reg => [[.lit (Enc.modrm 0 reg 4), .lit (sibN ix),
               .num e 4 (Enc.dispFits .W64 32)]] } := by
  cases ix with
  | none => rfl
  | some ai =>
    obtain ⟨x, s⟩ := ai
    simp only [IxOk] at hix
    simp only [Enc.memMod, hix, ↓reduceIte, ixX, sibN, sibIdx]
    rfl

/-- The one-candidate case of `firstFit` after `withModRM`. -/
theorem enc_one {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {i : Instr}
    {bs : List UInt8} {pre opc : List UInt8} {W : Bool} {rc : Enc.RegCode} {tl : List Enc.Piece}
    {m : Enc.Mod} {mb : UInt8} {S : List UInt8} {e : ConstExpr} {ok : Int → Bool}
    (hm : m.addrPre = [] ∧ m.needRex = false ∧ m.noRex = false)
    (hbody : m.body rc.num = [Enc.Piece.lit mb :: (Enc.lits S ++ [.num e 4 ok])])
    (hop : Enc.encodeAt L a h i = (some m >>= fun m =>
      Enc.withModRM pre W rc m opc [tl]) >>= Enc.firstFit L a)
    (he : Enc.encode L a n h i = some bs) :
    n = bs.length ∧ ∃ rx T,
      Enc.rex W (decide (8 ≤ rc.num)) m.x m.b rc.needRex rc.noRex = some rx ∧
      (tl.mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
      let v := (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩).toInt
      bs = (pre ++ rx ++ opc) ++ mb :: (S ++ (Enc.leBytes v 4 ++ T)) ∧ ok v = true := by
  obtain ⟨h1, h2, h3⟩ := hm
  simp only [Enc.encode, hop] at he
  cases hr : Enc.rex W (decide (8 ≤ rc.num)) m.x m.b rc.needRex rc.noRex with
  | none => simp [Enc.withModRM, hr, h2, h3] at he
  | some rx =>
    simp only [Option.bind_eq_bind, Option.bind_some, Enc.withModRM, h2, h3, Bool.or_false,
      hr, h1, List.nil_append, hbody, List.flatMap_cons, List.flatMap_nil, List.map_cons,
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
        · simp at hD; subst hD; exact ⟨hbs, by assumption⟩
        · simp at hD
      · cases he
    · cases he

/-- The bytes of any ModRM memory form at address size 64, every operand, under every hint. -/
theorem enc_gshape {L : Labels} {a : Int64} {n : Nat} {h : Enc.Hint} {i : Instr}
    {bs : List UInt8} {pre opc : List UInt8} {W : Bool} {rc : Enc.RegCode} {tl : List Enc.Piece}
    {A : AddrExpr}
    (hop : Enc.encodeAt L a h i = (Enc.memMod .W64 h.disp A >>= fun m =>
      Enc.withModRM pre W rc m opc [tl]) >>= Enc.firstFit L a)
    (he : Enc.encode L a n h i = some bs) :
    AOk A ∧ n = bs.length ∧ ∃ rx T,
      Enc.rex W (decide (8 ≤ rc.num)) (ixX A.idx) (baseB A) rc.needRex rc.noRex = some rx ∧
      (tl.mapM (pieceRes L ⟨a, a + Int64.ofNat bs.length⟩)).map List.flatten = some T ∧
      GShape L a (pre ++ rx ++ opc) rc.num A T bs := by
  obtain ⟨base, ix, e⟩ := A
  match base with
  | some (.reg b) =>
    obtain ⟨hok, hn, rx, T, hr, hT, hs⟩ := enc_ashape_ix hop he
    exact ⟨⟨hok, fun h => by cases h⟩, hn, rx, T, hr, hT, hs⟩
  | some .rip =>
    cases ix with
    | some ai => simp [Enc.encode, hop, Enc.memMod] at he
    | none =>
      rw [memMod_rip] at hop
      obtain ⟨hn, rx, T, hr, hT, hs, hv⟩ := enc_one (S := []) ⟨rfl, rfl, rfl⟩ rfl hop he
      exact ⟨⟨trivial, fun _ => rfl⟩, hn, rx, T, hr, hT, by simpa [GShape] using hs, hv⟩
  | none =>
    have hok : IxOk ix := by
      cases ix with
      | none => trivial
      | some ai =>
        obtain ⟨x, s⟩ := ai
        by_cases hx : x = .rsp
        · subst hx; simp [Enc.encode, hop, Enc.memMod] at he
        · exact hx
    rw [memMod_nobase _ _ _ hok] at hop
    obtain ⟨hn, rx, T, hr, hT, hs, hv⟩ := enc_one (S := [sibN ix]) ⟨rfl, rfl, rfl⟩ rfl hop he
    refine ⟨⟨hok, fun h => by cases h⟩, hn, rx, T, hr, hT, by simpa [GShape] using hs, ?_⟩
    simpa [Enc.dispFits, Enc.dispVal] using hv

theorem gshape_split {L : Labels} {a : Int64} {P : List UInt8} {rg : Nat} {A : AddrExpr}
    {T bs : List UInt8} (h : GShape L a P rg A T bs) :
    (∃ t, bs = P ++ t) ∧ ∃ X, bs = X ++ T := by
  obtain ⟨base, ix, e⟩ := A
  match base with
  | some (.reg b) => exact cshape_split (show AShape L a P rg b ix e T bs from h)
  | some .rip =>
    obtain ⟨hb, -⟩ := (show _ ∧ _ from h)
    generalize Enc.leBytes _ 4 = D at hb
    exact ⟨⟨_, hb⟩, ⟨P ++ Enc.modrm 0 rg 5 :: D, by rw [hb]; simp⟩⟩
  | none =>
    obtain ⟨hb, -⟩ := (show _ ∧ _ from h)
    generalize Enc.leBytes _ 4 = D at hb
    exact ⟨⟨_, hb⟩, ⟨P ++ Enc.modrm 0 rg 4 :: sibN ix :: D, by rw [hb]; simp⟩⟩

/-! ## Model side -/

variable [SailChoice]

/-- The decoded operand of a ModRM memory form after the prefix and opcode bytes `P` (as `OpAt`,
without its no-rip clause): ModRM `reg` field `rg`, `rm` field `rmv`, `s` SIB bytes (value `sb`),
`n` displacement bytes, and the effective address `ea` for the model's count `k` of immediate
bytes when `k` is the tail's length. -/
def OpAtG (σ : XState) (pc : BitVec 64) (P : List UInt8) (rg rmv : Nat) (rx : BitVec 8)
    (T bs : List UInt8) (ea : BitVec 64) : Prop :=
  ∃ md s n sb, md < 3 ∧ n ≤ 4 ∧
    σ.mem[memKey (pc + BitVec.ofNat 64 P.length)]? = some (Enc.modrm md rg rmv).toBitVec ∧
    ((s = 0 ∧ x86_decode_sib_p (Enc.modrm md rg rmv).toBitVec false = false ∧ sb = 0#8) ∨
      (s = 1 ∧ x86_decode_sib_p (Enc.modrm md rg rmv).toBitVec false = true ∧
        σ.mem[memKey (pc + BitVec.ofNat 64 (P.length + 1))]? = some sb)) ∧
    _get_modr_m_mod (Enc.modrm md rg rmv).toBitVec ≠ 3#2 ∧
    _get_modr_m_reg (Enc.modrm md rg rmv).toBitVec = BitVec.ofNat 3 rg ∧
    bs.length = P.length + 1 + s + n + T.length ∧
    ∀ M (k : BitVec 3), M = P.length + 1 + s → k.toNat = T.length →
    (x86_effective_addr .Mode_64bit false ((pc + BitVec.ofNat 64 M).setWidth 48)
      rx (_get_modr_m_r_m (Enc.modrm md rg rmv).toBitVec)
      (_get_modr_m_mod (Enc.modrm md rg rmv).toBitVec) sb k).run σ = .ok (ea, (n : Int)) σ

theorem opAtG_of_opAt {σ : XState} {pc : BitVec 64} {P : List UInt8} {rg rmv : Nat}
    {rx : BitVec 8} {T bs : List UInt8} {ea : BitVec 64} (h : OpAt σ pc P rg rmv rx T bs ea) :
    OpAtG σ pc P rg rmv rx T bs ea := by
  obtain ⟨md, s, n, sb, hmd, hn, hm, hs, h3, hnr, hreg, hl, hea⟩ := h
  refine ⟨md, s, n, sb, hmd, hn, hm, hs, h3, hreg, hl, fun M k hM _ => ?_⟩
  rw [effaddr_k_irrel _ _ _ _ _ k hnr]
  exact hea M hM

omit [SailChoice] in
theorem sibN_fields (ix : Option AddrIndex) :
    _get_sib_base (sibN ix).toBitVec = 5#3 ∧
    (_get_sib_scale (sibN ix).toBitVec).toNat =
      (match ix with | none => 0 | some ⟨_, s⟩ => Enc.scaleBits s) := by
  cases ix with
  | none => decide
  | some ai =>
    obtain ⟨x, s⟩ := ai
    obtain ⟨hb, -, hs⟩ := sibIdx_fields s x .rbp
    exact ⟨hb, hs⟩

omit [SailChoice] in
theorem modrm_sib_p (rg rm : Nat) (hrm : rm < 8) :
    x86_decode_sib_p (Enc.modrm 0 rg rm).toBitVec false = decide (rm = 4) := by
  obtain ⟨hm, -, hr⟩ := modrm_fields 0 rg rm (by omega) hrm
  simp only [x86_decode_sib_p, hr, hm, Bool.not_false, Bool.true_and]
  have : (BitVec.ofNat 2 0 == 3#2) = false := by decide
  rw [this, Bool.not_false, Bool.and_true]
  rcases (by omega : rm = 0 ∨ rm = 1 ∨ rm = 2 ∨ rm = 3 ∨ rm = 4 ∨ rm = 5 ∨ rm = 6 ∨ rm = 7) with
    h | h | h | h | h | h | h | h <;> subst h <;> decide

/-- `OpAtG` at Kraken's address, for every operand. -/
theorem operand_any {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) {L : Labels} {a : Int64} (hpa : a.toBitVec = pc)
    {P : List UInt8} {rg : Nat} {A : AddrExpr} {T bs : List UInt8}
    (hsh : GShape L a P rg A T bs)
    (hb : ∀ j (hj : j < bs.length),
      σ.mem[memKey (pc + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hc : ∀ j ≤ bs.length, Canonical (pc + BitVec.ofNat 64 j)) (rx : BitVec 8)
    (hB : logbitp_bits 0 rx = baseB A) (hX : logbitp_bits 1 rx = ixX A.idx)
    (hok : AOk A) {kr : Reg64s} (hregs : ∀ q, gprGet? σ.regs q = some (kr.get64 q)) :
    OpAtG σ pc P rg (rmG A) rx T bs (@krAddrAny L kr A ⟨a, a + Int64.ofNat bs.length⟩) := by
  obtain ⟨base, ix, e⟩ := A
  have hb' : ∀ j (hj : j < bs.length), σ.mem[memKey (pc + BitVec.ofNat 64 j)]? =
      some ((bs[j]?.getD 0).toBitVec) := fun j hj => by
    rw [List.getElem?_eq_getElem hj]; exact hb j hj
  match base with
  | some (.reg b) =>
    exact opAtG_of_opAt (operand_ix h hrip hsh hb hc rx hB hX hok.1 hregs)
  | some .rip =>
    have hix : ix = none := hok.2 rfl
    subst hix
    change OpAtG σ pc P rg 5 rx T bs _
    obtain ⟨hbs, hv⟩ := (show _ ∧ _ from hsh)
    generalize hvv : (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩) = x at hbs hv
    obtain ⟨hmd, hrg, hrm⟩ := modrm_fields 0 rg 5 (by decide) (by decide)
    have hm := bytes_after (hbs ▸ hb) 0 (by simp)
    simp only [Nat.add_zero, List.getElem?_cons_zero, Option.getD_some] at hm
    refine ⟨0, 0, 4, 0#8, by decide, by decide, hm, Or.inl ⟨rfl, by
      rw [modrm_sib_p rg 5 (by decide)]; decide, rfl⟩, by rw [hmd]; decide, hrg,
      by rw [hbs]; simp [Enc.leBytes]; omega, ?_⟩
    intro M k hM hk
    subst hM
    have hd : ∀ j < 4, σ.mem[memKey (pc + BitVec.ofNat 64 (P.length + 1 + 0) +
        BitVec.ofNat 64 j)]? = some (((Enc.leBytes x.toInt 4)[j]?.getD 0).toBitVec) := by
      intro j hj
      have := bytes_after (hbs ▸ hb) (j + 1) (by simp [Enc.leBytes]; omega)
      rw [add_ofNat_add_ofNat, show P.length + 1 + 0 + j = P.length + (j + 1) by omega]
      simpa [List.getElem?_append_left (show j < (Enc.leBytes x.toInt 4).length by
        simp [Enc.leBytes]; omega)] using this
    have hlen : bs.length = P.length + 1 + 0 + 4 + k.toNat := by
      rw [hbs]; simp [Enc.leBytes]; omega
    rw [hmd, hrm, show BitVec.ofNat 2 0 = 0#2 from rfl, show BitVec.ofNat 3 5 = 5#3 from rfl,
      effaddr_rip_k_run h hrip (P.length + 1 + 0) k (fun j hj => hc j (by omega)) _ hd rx 0#8,
      rbAcc_leBytes, signExtend_ofInt (w := 8 * 4) (by decide) (by decide) hv,
      krAddrAny_rip _ _ _ _ rfl, ← hlen, ← hvv, ← int64_toBitVec]
    simp only [toBitVec_add_ofNat, hpa]
    rfl
  | none =>
    change OpAtG σ pc P rg 4 rx T bs _
    obtain ⟨hbs, hv⟩ := (show _ ∧ _ from hsh)
    generalize hvv : (@ConstExpr.interp! L e ⟨a, a + Int64.ofNat bs.length⟩) = x at hbs hv
    obtain ⟨hmd, hrg, hrm⟩ := modrm_fields 0 rg 4 (by decide) (by decide)
    have hm := bytes_after (hbs ▸ hb) 0 (by simp)
    have hs1 := bytes_after (hbs ▸ hb) 1 (by simp)
    simp only [Nat.add_zero, List.getElem?_cons_zero, Option.getD_some,
      List.getElem?_cons_succ] at hm hs1
    obtain ⟨hb5, hsc⟩ := sibN_fields ix
    refine ⟨0, 1, 4, (sibN ix).toBitVec, by decide, by decide, hm, Or.inr ⟨rfl, by
      rw [modrm_sib_p rg 4 (by decide)]; decide, hs1⟩, by rw [hmd]; decide, hrg,
      by rw [hbs]; simp [Enc.leBytes]; omega, ?_⟩
    intro M k hM hk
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
      rw [effaddr_nobase_run h hrip hx _ hd rx _ hb5 k hidx, rbAcc_leBytes,
        signExtend_ofInt (w := 8 * 4) (by decide) (by decide) hv, krAddrAny_none, ← hvv,
        ← int64_toBitVec]
      simp
    | some ai =>
      obtain ⟨xr, sc⟩ := ai
      have hxr : xr ≠ .rsp := hok.1
      obtain ⟨-, hsi, hss⟩ := sibIdx_fields sc xr .rbp
      have hri := regIdx_bit (k := 1#2) xr hX
      have hidx : SibIndex σ.regs rx (sibN (some ⟨xr, sc⟩)).toBitVec (kr.get64 xr) :=
        Or.inr ⟨by simp only [sibN]; rw [hsi, hri.2]; exact regIdx_x_ne xr hxr,
          by simp only [sibN]; rw [hsi, hri.1]; exact hregs xr⟩
      rw [effaddr_nobase_run h hrip hx _ hd rx _ hb5 k hidx, rbAcc_leBytes,
        signExtend_ofInt (w := 8 * 4) (by decide) (by decide) hv, krAddrAny_noneIx, ← hvv,
        ← int64_toBitVec]
      simp only [sibN] at hss ⊢
      rw [hss]
      rfl

end KrakenRefinement.Sim.AddrAny
