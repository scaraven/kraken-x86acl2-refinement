import KrakenRefinement.Sim.Forms.Shift2.Enc
import KrakenRefinement.Model.Forms.Shift2.Shxd

/-!
# Stage E3 (`S_shift2`): the model's start (fetch, decode, count) of each form

From the encoder's bytes at `pc` to the model's step, for a given spec outcome:
* `grp2_64_imm_start`, `grp2_64_cl_start`: group 2 `/kd` on a 64-bit register (any `Digit kd`,
  `shiftSpecX kd 8`), count from the imm8 or `cl`, masked to 6 bits;
* `grp2_32_imm_start`, `grp2_32_cl_start`: the 32-bit forms (`shiftSpecX kd 4` on the zero-extended
  low half), count masked to 5 bits, the zero-extended write;
* `shxd64_imm_start`, `shxd64_cl_start`, `shxd32_imm_start`, `shxd32_cl_start`: `shld` (`l`)
  or `shrd` on registers (`shxdSpec l`).
Each gives the count `c6` with `c6.toNat` equal to Kraken's masked count.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.AluImm KrakenRefinement.Model.Shift2
open KrakenRefinement.Sim.AluImm

namespace KrakenRefinement.Sim.Shift2

theorem count_cl31 (c : BitVec 64) :
    ((c.setWidth 5).setWidth 6).toNat = (c.take 8).toNat &&& 31 := by
  have e : (c.setWidth 5).setWidth 6 = ((c.setWidth 8).setWidth 5).setWidth 6 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp
  rw [e, count_and31]
  rfl

theorem shxdImm_bv (l : Bool) : (shxdImm l).toBitVec = shxdOpc l true := by
  cases l <;> rfl

theorem shxdImm1_bv (l : Bool) : (shxdImm l + 1).toBitVec = shxdOpc l false := by
  cases l <;> rfl

section Start
variable [Host] [SailChoice]

theorem grp2_64_imm_start {hints : Nat → Enc.enc.Hint} {k : Nat} {aw : Width} {d : Reg64}
    {e : ConstExpr} {op : Operation .W64} (kd : Nat) (hkd : Digit kd)
    (hop : ∀ L a h, Enc.encodeAt L a h (.regular aw .W64 op) =
      Enc.shiftOp kd aw h (.reg (.low d .W64)) (.imm8 e) >>= Enc.firstFit L a)
    {s : MachineState} {σ : XState} {bs : List UInt8}
    (hbs : Enc.enc.encode inferInstance (ctxAt Enc.enc hints k) (.regular aw .W64 op) = some bs)
    (hlen : bs.length = Host.layout.instrSize k)
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j))
    (hm : UserMode64 σ) (hrip : σ.regs.get? .rip = some s.pc.toBitVec)
    {A : BitVec 64} (hA : gprGet? σ.regs d = some A) {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) :
    ∃ c6 : BitVec 6, c6.toNat = (ShiftCountExpr.imm8 e).interpMasked s.data
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ .W64 ∧
      ∃ (idx : BitVec 4) (rex : BitVec 8), regOfIdx idx = d ∧
      ∀ {res : BitVec 64} {out undef : BitVec 32},
        (∀ σ', (shiftSpecX kd 8 A c6 f).run σ' = .ok (res, out, undef) σ') →
        (x86_fetch_decode_execute ()).run σ =
          (do write_user_rflags out undef
              write_rgfi_size (bits_of_int 8 4) idx res rex
              write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
            σ := by
  have hkd8 : kd < 8 := by rcases hkd with h | h | h | h | h | h | h <;> omega
  have hshape := enc_shift64_imm (h := hints k) (aw := aw) kd hkd8 hop hbs
  simp only at hshape
  generalize hvv : (@ConstExpr.interp! _ e ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩) = x at hshape
  have hx : (ShiftCountExpr.imm8 e).interpMasked s.data
      ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ .W64 =
      (x.toBitVec.setWidth 8).toNat &&& 63 := by
    rw [← hvv, ← hlen]
    rfl
  obtain ⟨hr1, hr2, hmod, hreg, hd⟩ := unary64_decode kd hkd8 d
  rcases hshape with ⟨rfl, hv⟩ | ⟨rfl, hv⟩
  · refine ⟨1#6, ?_, _, (rexRB .rax d).toBitVec, hd, fun hspec => ?_⟩
    · rw [hx]
      have : x.toBitVec = 1#64 := by
        have h1 := BitVec.ofInt_toInt (x := x.toBitVec)
        rw [show x.toBitVec.toInt = 1 from hv] at h1
        exact h1.symm
      rw [this]; rfl
    · have h0 := hbytes 0 (by simp); have h1 := hbytes 1 (by simp)
      have h2 := hbytes 2 (by simp)
      simp only [BitVec.add_zero, List.getElem_cons_succ, List.getElem_cons_zero] at h0 h1 h2
      exact shift64X_one_run hm hrip (fun j hj => hcan j (by simp; omega)) h0 h1 h2 hr1 hr2 hmod
        kd hkd hreg hf (by rw [hd]; exact hA) hspec
  · have hib : ((Enc.leBytes x.toInt 1)[0]?.getD 0).toBitVec = x.toBitVec.setWidth 8 := by
      rw [leBytes_one, Int64.toInt, ofInt8_toInt]
    refine ⟨x.toBitVec.setWidth 6, ?_, _, (rexRB .rax d).toBitVec, hd, fun hspec => ?_⟩
    · rw [hx, ← count_and63]
      apply congrArg BitVec.toNat
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp
    · have h0 := hbytes 0 (by simp); have h1 := hbytes 1 (by simp)
      have h2 := hbytes 2 (by simp); have h3 := hbytes 3 (by simp)
      simp only [BitVec.add_zero, List.getElem_cons_succ, List.getElem_cons_zero,
        List.cons_append, List.nil_append] at h0 h1 h2 h3
      have h3' : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 3)]? =
          some (x.toBitVec.setWidth 8) := by
        rw [h3, ← hib]
        simp [Enc.leBytes]
      have e6 : (x.toBitVec.setWidth 8).setWidth 6 = x.toBitVec.setWidth 6 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp
      have := shift64X_ib_run hm hrip (fun j hj => hcan j (by simp; omega)) h0 h1 h2 h3' hr1 hr2
        hmod kd hkd hreg hf (by rw [hd]; exact hA) (by rw [e6]; exact hspec)
      simpa using this

theorem grp2_64_cl_start {hints : Nat → Enc.enc.Hint} {k : Nat} {aw : Width} {d : Reg64}
    {op : Operation .W64} (kd : Nat) (hkd : Digit kd)
    (hop : ∀ L a h, Enc.encodeAt L a h (.regular aw .W64 op) =
      Enc.shiftOp kd aw h (.reg (.low d .W64)) .cl >>= Enc.firstFit L a)
    {s : MachineState} {σ : XState} {bs : List UInt8}
    (hbs : Enc.enc.encode inferInstance (ctxAt Enc.enc hints k) (.regular aw .W64 op) = some bs)
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j))
    (hm : UserMode64 σ) (hrip : σ.regs.get? .rip = some s.pc.toBitVec)
    {A : BitVec 64} (hA : gprGet? σ.regs d = some A)
    (hcx : gprGet? σ.regs .rcx = some (s.data.regs.get64 .rcx)) {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) :
    ∃ c6 : BitVec 6, c6.toNat = ShiftCountExpr.cl.interpMasked s.data
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ .W64 ∧
      ∃ (idx : BitVec 4) (rex : BitVec 8), regOfIdx idx = d ∧
      ∀ {res : BitVec 64} {out undef : BitVec 32},
        (∀ σ', (shiftSpecX kd 8 A c6 f).run σ' = .ok (res, out, undef) σ') →
        (x86_fetch_decode_execute ()).run σ =
          (do write_user_rflags out undef
              write_rgfi_size (bits_of_int 8 4) idx res rex
              write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
            σ := by
  have hkd8 : kd < 8 := by rcases hkd with h | h | h | h | h | h | h <;> omega
  have hb := enc_shift64_cl (h := hints k) (aw := aw) kd hkd8 hop hbs
  subst hb
  obtain ⟨hr1, hr2, hmod, hreg, hd⟩ := unary64_decode kd hkd8 d
  refine ⟨(s.data.regs.get64 .rcx).setWidth 6, ?_, _, (rexRB .rax d).toBitVec, hd,
    fun hspec => ?_⟩
  · rw [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ← count_and63]
    apply congrArg BitVec.toNat
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.take, Reg64s.get64, hi, show i < 8 by omega]
  · have h0 := hbytes 0 (by simp); have h1 := hbytes 1 (by simp)
    have h2 := hbytes 2 (by simp)
    simp only [BitVec.add_zero, List.getElem_cons_succ, List.getElem_cons_zero] at h0 h1 h2
    exact shift64X_cl_run hm hrip (fun j hj => hcan j (by simp; omega)) h0 h1 h2 hr1 hr2 hmod
      kd hkd hreg hf (by rw [hd]; exact hA) hcx hspec

theorem grp2_32_imm_start {hints : Nat → Enc.enc.Hint} {k : Nat} {aw : Width}
    {d : Reg64} {e : ConstExpr} {op : Operation .W32} (kd : Nat) (hkd : Digit kd)
    (hop : ∀ L a h, Enc.encodeAt L a h (.regular aw .W32 op) =
      Enc.shiftOp kd aw h (.reg (.low d .W32)) (.imm8 e) >>= Enc.firstFit L a)
    {s : MachineState} {σ : XState} {bs : List UInt8}
    (hbs : Enc.enc.encode inferInstance (ctxAt Enc.enc hints k) (.regular aw .W32 op) = some bs)
    (hlen : bs.length = Host.layout.instrSize k)
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j))
    (hm : UserMode64 σ) (hrip : σ.regs.get? .rip = some s.pc.toBitVec)
    {A : BitVec 64} (hA : gprGet? σ.regs d = some A) {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) :
    ∃ c6 : BitVec 6, c6.toNat = (ShiftCountExpr.imm8 e).interpMasked s.data
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ .W32 ∧
      ∃ (idx : BitVec 4) (rex : BitVec 8), regOfIdx idx = d ∧
      ∀ {res : BitVec 64} {out undef : BitVec 32},
        (∀ σ', (shiftSpecX kd 4 ((A.setWidth 32).setWidth 64) c6 f).run σ' =
          .ok (res, out, undef) σ') →
        (x86_fetch_decode_execute ()).run σ =
          (do write_user_rflags out undef
              write_rgfi_size (bits_of_int 8 4) idx ((res.setWidth 32).setWidth 64) rex
              write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
            σ := by
  have hkd8 : kd < 8 := by rcases hkd with h | h | h | h | h | h | h <;> omega
  have hshape := enc_shift32_imm (h := hints k) (aw := aw) kd hkd8 (hop _ _ _) hbs
  simp only at hshape
  generalize hvv : (@ConstExpr.interp! _ e ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩) = x at hshape
  have hx : (ShiftCountExpr.imm8 e).interpMasked s.data
      ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ .W32 =
      (x.toBitVec.setWidth 8).toNat &&& 31 := by
    rw [← hvv, ← hlen]
    rfl
  obtain ⟨hmod, hreg, -, -⟩ := rm32_decode kd hkd8 d
  rcases hshape with ⟨hsh, hv⟩ | ⟨hsh, hv⟩
  · obtain ⟨L, rx, pn, hl, hL, hw, hy, -, hrun⟩ := ri32_fetch (tl := []) hm hrip hkd8
      (by simpa using hsh) hbytes hcan (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨1#6, ?_, _, rx, hy, fun hspec => ?_⟩
    · rw [hx]
      have : x.toBitVec = 1#64 := by
        have h1 := BitVec.ofInt_toInt (x := x.toBitVec)
        rw [show x.toBitVec.toInt = 1 from hv] at h1
        exact h1.symm
      rw [this]; rfl
    · simp only [List.length_nil, Nat.add_zero] at hl
      rw [hrun, hl]
      exact shift32X_one_exec_run L (by omega) (fun j hj => hcan j (by omega)) pn hw hmod kd hkd
        hreg hf (by rw [hy]; exact hA) hspec
  · obtain ⟨L, rx, pn, hl, hL, hw, hy, htl, hrun⟩ := ri32_fetch hm hrip hkd8 hsh hbytes hcan
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hl1 : bs.length = L + 1 := by rw [hl]; simp [Enc.leBytes]
    have hib : ((Enc.leBytes x.toInt 1)[0]?.getD 0).toBitVec = x.toBitVec.setWidth 8 := by
      rw [leBytes_one, Int64.toInt, ofInt8_toInt]
    have h0 := htl 0 (by simp [Enc.leBytes])
    rw [hib] at h0
    have h0' : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 L)]? =
        some (x.toBitVec.setWidth 8) := by
      simpa using h0
    refine ⟨(x.toBitVec.setWidth 8 |>.setWidth 5).setWidth 6, ?_, _, rx, hy, fun hspec => ?_⟩
    · rw [hx, count_and31]
    · rw [hrun, hl1]
      exact shift32X_ib_exec_run hm hrip L (by omega) (fun j hj => hcan j (by omega)) pn hw hmod
        kd hkd hreg h0' hf (by rw [hy]; exact hA) hspec

theorem grp2_32_cl_start {hints : Nat → Enc.enc.Hint} {k : Nat} {aw : Width}
    {d : Reg64} {op : Operation .W32} (kd : Nat) (hkd : Digit kd)
    (hop : ∀ L a h, Enc.encodeAt L a h (.regular aw .W32 op) =
      Enc.shiftOp kd aw h (.reg (.low d .W32)) .cl >>= Enc.firstFit L a)
    {s : MachineState} {σ : XState} {bs : List UInt8}
    (hbs : Enc.enc.encode inferInstance (ctxAt Enc.enc hints k) (.regular aw .W32 op) = some bs)
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j))
    (hm : UserMode64 σ) (hrip : σ.regs.get? .rip = some s.pc.toBitVec)
    {A : BitVec 64} (hA : gprGet? σ.regs d = some A)
    (hcx : gprGet? σ.regs .rcx = some (s.data.regs.get64 .rcx)) {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) :
    ∃ c6 : BitVec 6, c6.toNat = ShiftCountExpr.cl.interpMasked s.data
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ .W32 ∧
      ∃ (idx : BitVec 4) (rex : BitVec 8), regOfIdx idx = d ∧
      ∀ {res : BitVec 64} {out undef : BitVec 32},
        (∀ σ', (shiftSpecX kd 4 ((A.setWidth 32).setWidth 64) c6 f).run σ' =
          .ok (res, out, undef) σ') →
        (x86_fetch_decode_execute ()).run σ =
          (do write_user_rflags out undef
              write_rgfi_size (bits_of_int 8 4) idx ((res.setWidth 32).setWidth 64) rex
              write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
            σ := by
  have hkd8 : kd < 8 := by rcases hkd with h | h | h | h | h | h | h <;> omega
  have hsh := enc_shift32_cl (h := hints k) (aw := aw) kd hkd8 (hop _ _ _) hbs
  obtain ⟨hmod, hreg, -, -⟩ := rm32_decode kd hkd8 d
  obtain ⟨L, rx, pn, hl, hL, hw, hy, -, hrun⟩ := ri32_fetch (tl := []) hm hrip hkd8
    (by simpa using hsh) hbytes hcan (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨((s.data.regs.get64 .rcx).setWidth 5).setWidth 6, ?_, _, rx, hy, fun hspec => ?_⟩
  · rw [count_cl31]
    rfl
  · simp only [List.length_nil, Nat.add_zero] at hl
    rw [hrun, hl]
    exact shift32X_cl_exec_run L (by omega) (fun j hj => hcan j (by omega)) pn hw hmod kd hkd
      hreg hf (by rw [hy]; exact hA) hcx hspec

theorem shxd64_imm_start (l : Bool) {hints : Nat → Enc.enc.Hint} {k : Nat} {aw : Width}
    {d r : Reg64} {e : ConstExpr} {s : MachineState} {σ : XState} {bs : List UInt8}
    (hbs : Enc.enc.encode inferInstance (ctxAt Enc.enc hints k)
      (.regular aw .W64 (shxdOperation l (.reg (.low d .W64)) (.low r .W64) (.imm8 e))) = some bs)
    (hlen : bs.length = Host.layout.instrSize k)
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j))
    (hm : UserMode64 σ) (hrip : σ.regs.get? .rip = some s.pc.toBitVec)
    {A B : BitVec 64} (hA : gprGet? σ.regs d = some A) (hB : gprGet? σ.regs r = some B)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) :
    ∃ c6 : BitVec 6, c6.toNat = (ShiftCountExpr.imm8 e).interpMasked s.data
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ .W64 ∧
      ∃ (idx : BitVec 4) (rex : BitVec 8), regOfIdx idx = d ∧
      ∀ {res : BitVec 64} {out undef : BitVec 32},
        (∀ σ', (shxdSpec l 8 A B c6 f).run σ' = .ok (res, false, out, undef) σ') →
        (x86_fetch_decode_execute ()).run σ =
          (do write_user_rflags out undef
              write_rgfi_size (bits_of_int 8 4) idx res rex
              write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
            σ := by
  have hb := enc_shxd64_imm (L := inferInstance) (a := (ctxAt Enc.enc hints k).addr)
    (h := hints k) (aw := aw) l hbs
  generalize hvv : (@ConstExpr.interp! _ e ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩) = x at hb
  have hx : (ShiftCountExpr.imm8 e).interpMasked s.data
      ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ .W64 =
      (x.toBitVec.setWidth 8).toNat &&& 63 := by
    rw [← hvv, ← hlen]
    rfl
  subst hb
  obtain ⟨hr1, hr2, hmod, hd, hr⟩ := add_decode r d
  have hib : ((Enc.leBytes x.toInt 1)[0]?.getD 0).toBitVec = x.toBitVec.setWidth 8 := by
    rw [leBytes_one, Int64.toInt, ofInt8_toInt]
  refine ⟨x.toBitVec.setWidth 6, ?_, _, (rexRB r d).toBitVec, hd, fun hspec => ?_⟩
  · rw [hx, ← count_and63]
    apply congrArg BitVec.toNat
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp
  · have h0 := hbytes 0 (by simp); have h1 := hbytes 1 (by simp)
    have h2 := hbytes 2 (by simp); have h3 := hbytes 3 (by simp)
    have h4 := hbytes 4 (by simp [Enc.leBytes])
    simp only [BitVec.add_zero, List.getElem_cons_succ, List.getElem_cons_zero,
      List.cons_append, List.nil_append, shxdImm_bv] at h0 h1 h2 h3 h4
    have h4' : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 4)]? =
        some (x.toBitVec.setWidth 8) := by
      rw [h4, ← hib]
      simp [Enc.leBytes]
    have e6 : (x.toBitVec.setWidth 8).setWidth 6 = x.toBitVec.setWidth 6 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp
    have := shxd64_ib_step l hm hrip (fun j hj => hcan j (by simp [Enc.leBytes]; omega)) h0 h1 h2
      h3 h4' hr1 hr2 hmod hf (by rw [hd]; exact hA) (by rw [hr]; exact hB)
      (by rw [e6]; exact hspec)
    simpa [Enc.leBytes] using this

theorem shxd64_cl_start (l : Bool) {hints : Nat → Enc.enc.Hint} {k : Nat} {aw : Width}
    {d r : Reg64} {s : MachineState} {σ : XState} {bs : List UInt8}
    (hbs : Enc.enc.encode inferInstance (ctxAt Enc.enc hints k)
      (.regular aw .W64 (shxdOperation l (.reg (.low d .W64)) (.low r .W64) .cl)) = some bs)
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j))
    (hm : UserMode64 σ) (hrip : σ.regs.get? .rip = some s.pc.toBitVec)
    {A B : BitVec 64} (hA : gprGet? σ.regs d = some A) (hB : gprGet? σ.regs r = some B)
    (hcx : gprGet? σ.regs .rcx = some (s.data.regs.get64 .rcx)) {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) :
    ∃ c6 : BitVec 6, c6.toNat = ShiftCountExpr.cl.interpMasked s.data
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ .W64 ∧
      ∃ (idx : BitVec 4) (rex : BitVec 8), regOfIdx idx = d ∧
      ∀ {res : BitVec 64} {out undef : BitVec 32},
        (∀ σ', (shxdSpec l 8 A B c6 f).run σ' = .ok (res, false, out, undef) σ') →
        (x86_fetch_decode_execute ()).run σ =
          (do write_user_rflags out undef
              write_rgfi_size (bits_of_int 8 4) idx res rex
              write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
            σ := by
  have hb := enc_shxd64_cl (L := inferInstance) (a := (ctxAt Enc.enc hints k).addr)
    (h := hints k) (aw := aw) l hbs
  subst hb
  obtain ⟨hr1, hr2, hmod, hd, hr⟩ := add_decode r d
  refine ⟨(s.data.regs.get64 .rcx).setWidth 6, ?_, _, (rexRB r d).toBitVec, hd,
    fun hspec => ?_⟩
  · rw [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ← count_and63]
    apply congrArg BitVec.toNat
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.take, Reg64s.get64, hi, show i < 8 by omega]
  · have h0 := hbytes 0 (by simp); have h1 := hbytes 1 (by simp)
    have h2 := hbytes 2 (by simp); have h3 := hbytes 3 (by simp)
    simp only [BitVec.add_zero, List.getElem_cons_succ, List.getElem_cons_zero,
      shxdImm1_bv] at h0 h1 h2 h3
    exact shxd64_cl_step l hm hrip (fun j hj => hcan j (by simp; omega)) h0 h1 h2 h3 hr1 hr2 hmod
      hf (by rw [hd]; exact hA) (by rw [hr]; exact hB) hcx hspec

theorem shxd32_imm_start (l : Bool) {hints : Nat → Enc.enc.Hint} {k : Nat} {aw : Width}
    {d r : Reg64} {e : ConstExpr} {s : MachineState} {σ : XState} {bs : List UInt8}
    (hbs : Enc.enc.encode inferInstance (ctxAt Enc.enc hints k)
      (.regular aw .W32 (shxdOperation l (.reg (.low d .W32)) (.low r .W32) (.imm8 e))) = some bs)
    (hlen : bs.length = Host.layout.instrSize k)
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j))
    (hm : UserMode64 σ) (hrip : σ.regs.get? .rip = some s.pc.toBitVec)
    {A B : BitVec 64} (hA : gprGet? σ.regs d = some A) (hB : gprGet? σ.regs r = some B)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) :
    ∃ c6 : BitVec 6, c6.toNat = (ShiftCountExpr.imm8 e).interpMasked s.data
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ .W32 ∧
      ∃ (idx : BitVec 4) (rex : BitVec 8), regOfIdx idx = d ∧
      ∀ {res : BitVec 64} {out undef : BitVec 32},
        (∀ σ', (shxdSpec l 4 ((A.setWidth 32).setWidth 64) ((B.setWidth 32).setWidth 64) c6
          f).run σ' = .ok (res, false, out, undef) σ') →
        (x86_fetch_decode_execute ()).run σ =
          (do write_user_rflags out undef
              write_rgfi_size (bits_of_int 8 4) idx ((res.setWidth 32).setWidth 64) rex
              write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
            σ := by
  have hb := enc_shxd32_imm (L := inferInstance) (a := (ctxAt Enc.enc hints k).addr)
    (h := hints k) (aw := aw) l hbs
  generalize hvv : (@ConstExpr.interp! _ e ⟨(ctxAt Enc.enc hints k).addr,
    (ctxAt Enc.enc hints k).addr + Int64.ofNat bs.length⟩) = x at hb
  have hx : (ShiftCountExpr.imm8 e).interpMasked s.data
      ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ .W32 =
      (x.toBitVec.setWidth 8).toNat &&& 31 := by
    rw [← hvv, ← hlen]
    rfl
  subst hb
  obtain ⟨hmod, hno, hyes⟩ := alu32_decode r d
  have hib : ((Enc.leBytes x.toInt 1)[0]?.getD 0).toBitVec = x.toBitVec.setWidth 8 := by
    rw [leBytes_one, Int64.toInt, ofInt8_toInt]
  have hc6 : (((x.toBitVec.setWidth 8).setWidth 5).setWidth 6).toNat =
      (ShiftCountExpr.imm8 e).interpMasked s.data
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ .W32 := by
    rw [hx, count_and31]
  have hb' := bytes_getD hbytes
  rcases rex32_cases r d with hrx | hrx
  · obtain ⟨hy, hx'⟩ := hno hrx
    refine ⟨_, hc6, _, 0#8, hy, fun hspec => ?_⟩
    simp only [hrx, List.nil_append] at hb' hcan ⊢
    have h0 := hb' 0 (by simp); have h1 := hb' 1 (by simp)
    have h2 := hb' 2 (by simp); have h3 := hb' 3 (by simp [Enc.leBytes])
    simp only [BitVec.add_zero, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some, List.cons_append, List.nil_append, shxdImm_bv] at h0 h1 h2 h3
    rw [hib] at h3
    replace h0 : σ.mem[memKey s.pc.toBitVec]? = some 0x0F#8 := h0
    rw [fde_plain_run hm hrip (fun j hj => hcan j (by simp; omega)) h0 (by decide) (by decide)
      (by decide) (by decide) (by decide), dispatch_0F]
    have := shxd32_ib_exec_run l hm hrip 1 (by decide) (fun j hj => hcan j (by
      simp [Enc.leBytes]; omega)) 0#4 (rex := 0#8) (by decide) h1 h2 h3 hmod hf (by rw [hy]; exact
        hA)
      (by rw [hx']; exact hB) hspec
    simpa [Enc.leBytes] using this
  · obtain ⟨hr1, hr2, hw, hy, hx'⟩ := hyes hrx
    refine ⟨_, hc6, _, (rex32b r d).toBitVec, hy, fun hspec => ?_⟩
    simp only [hrx] at hb' hcan ⊢
    have h0 := hb' 0 (by simp); have h1 := hb' 1 (by simp)
    have h2 := hb' 2 (by simp); have h3 := hb' 3 (by simp)
    have h4 := hb' 4 (by simp [Enc.leBytes])
    simp only [BitVec.add_zero, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some, List.cons_append, List.nil_append, shxdImm_bv] at h0 h1 h2 h3 h4
    rw [hib] at h4
    replace h1 : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 1)]? = some 0x0F#8 := h1
    rw [fde_rex_plain_run hm hrip (fun j hj => hcan j (by simp; omega)) h0 h1 hr1 hr2 (by decide)
      (by decide) (by decide) (by decide) (by decide), dispatch_0F]
    have := shxd32_ib_exec_run l hm hrip 2 (by decide) (fun j hj => hcan j (by
      simp [Enc.leBytes]; omega)) 1#4 hw h2 h3 h4 hmod hf (by rw [hy]; exact hA)
      (by rw [hx']; exact hB) hspec
    simpa [Enc.leBytes] using this

theorem shxd32_cl_start (l : Bool) {hints : Nat → Enc.enc.Hint} {k : Nat} {aw : Width}
    {d r : Reg64} {s : MachineState} {σ : XState} {bs : List UInt8}
    (hbs : Enc.enc.encode inferInstance (ctxAt Enc.enc hints k)
      (.regular aw .W32 (shxdOperation l (.reg (.low d .W32)) (.low r .W32) .cl)) = some bs)
    (hbytes : ∀ j (hj : j < bs.length),
      σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 j)]? = some (bs[j]).toBitVec)
    (hcan : ∀ j ≤ bs.length, Canonical (s.pc.toBitVec + BitVec.ofNat 64 j))
    (hm : UserMode64 σ) (hrip : σ.regs.get? .rip = some s.pc.toBitVec)
    {A B : BitVec 64} (hA : gprGet? σ.regs d = some A) (hB : gprGet? σ.regs r = some B)
    (hcx : gprGet? σ.regs .rcx = some (s.data.regs.get64 .rcx)) {f : BitVec 32}
    (hf : σ.regs.get? .rflags = some f) :
    ∃ c6 : BitVec 6, c6.toNat = ShiftCountExpr.cl.interpMasked s.data
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ .W32 ∧
      ∃ (idx : BitVec 4) (rex : BitVec 8), regOfIdx idx = d ∧
      ∀ {res : BitVec 64} {out undef : BitVec 32},
        (∀ σ', (shxdSpec l 4 ((A.setWidth 32).setWidth 64) ((B.setWidth 32).setWidth 64) c6
          f).run σ' = .ok (res, false, out, undef) σ') →
        (x86_fetch_decode_execute ()).run σ =
          (do write_user_rflags out undef
              write_rgfi_size (bits_of_int 8 4) idx ((res.setWidth 32).setWidth 64) rex
              write_iptr .Mode_64bit ((s.pc.toBitVec + BitVec.ofNat 64 bs.length).setWidth 48)).run
            σ := by
  have hb := enc_shxd32_cl (L := inferInstance) (a := (ctxAt Enc.enc hints k).addr)
    (h := hints k) (aw := aw) l hbs
  subst hb
  obtain ⟨hmod, hno, hyes⟩ := alu32_decode r d
  have hc6 : (((s.data.regs.get64 .rcx).setWidth 5).setWidth 6).toNat =
      ShiftCountExpr.cl.interpMasked s.data
        ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.instrSize k)⟩ .W32 := by
    rw [count_cl31]
    rfl
  have hb' := bytes_getD hbytes
  rcases rex32_cases r d with hrx | hrx
  · obtain ⟨hy, hx'⟩ := hno hrx
    refine ⟨_, hc6, _, 0#8, hy, fun hspec => ?_⟩
    simp only [hrx, List.nil_append] at hb' hcan ⊢
    have h0 := hb' 0 (by simp); have h1 := hb' 1 (by simp)
    have h2 := hb' 2 (by simp)
    simp only [BitVec.add_zero, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some, shxdImm1_bv] at h0 h1 h2
    replace h0 : σ.mem[memKey s.pc.toBitVec]? = some 0x0F#8 := h0
    rw [fde_plain_run hm hrip (fun j hj => hcan j (by simp; omega)) h0 (by decide) (by decide)
      (by decide) (by decide) (by decide), dispatch_0F]
    exact shxd32_cl_exec_run l hm hrip 1 (by decide) (fun j hj => hcan j (by simp; omega)) 0#4
      (rex := 0#8) (by decide) h1 h2 hmod hf (by rw [hy]; exact hA) (by rw [hx']; exact hB) hcx
      hspec
  · obtain ⟨hr1, hr2, hw, hy, hx'⟩ := hyes hrx
    refine ⟨_, hc6, _, (rex32b r d).toBitVec, hy, fun hspec => ?_⟩
    simp only [hrx] at hb' hcan ⊢
    have h0 := hb' 0 (by simp); have h1 := hb' 1 (by simp)
    have h2 := hb' 2 (by simp); have h3 := hb' 3 (by simp)
    simp only [BitVec.add_zero, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some, List.cons_append, List.nil_append, shxdImm1_bv] at h0 h1 h2 h3
    replace h1 : σ.mem[memKey (s.pc.toBitVec + BitVec.ofNat 64 1)]? = some 0x0F#8 := h1
    rw [fde_rex_plain_run hm hrip (fun j hj => hcan j (by simp; omega)) h0 h1 hr1 hr2 (by decide)
      (by decide) (by decide) (by decide) (by decide), dispatch_0F]
    exact shxd32_cl_exec_run l hm hrip 2 (by decide) (fun j hj => hcan j (by simp; omega)) 1#4
      hw h2 h3 hmod hf (by rw [hy]; exact hA) (by rw [hx']; exact hB) hcx hspec

end Start

end KrakenRefinement.Sim.Shift2
