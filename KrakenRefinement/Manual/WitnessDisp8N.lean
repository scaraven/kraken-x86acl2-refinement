import KrakenRefinement.Manual.WitnessEvexMemI

/-!
# A run through EVEX memory forms encoded with the compressed displacement (`disp8*N`), carried to
the model with manual semantics

* `d8Prog`: `vmovdqu32 xmm17, [rsi - 16]` (a load, displacement byte `ff`: `-1·16`),
  `vprord xmm3, [rdi + 16], 8` (displacement byte `01`) and `vmovdqa32 [rdi + 16], xmm3` (an aligned
  store, displacement byte `01`), then `ret`. Every operand has a base register and a nonzero
  displacement that is a multiple of N = 16, so the encoder's default hint gives ModRM.mod = 01
  (`d8_mod01`); `d8Image_checkX` checks the encoder emits the bytes of GNU `as` and LLVM MC for
  it;
* `d8_steps`: Kraken runs the three instructions from `startD8` (rsi = 0x600010, rdi = 0x5ffff0,
  the sixteen data bytes `01 02 .. 10` at 0x600000, the vector registers of `startEM`: those of
  `startL` with zmm17 all ones) to `d8Post`, whose values are the ones this CPU (AMD EPYC 9254)
  computes for the same bytes and inputs (`test/hw/disp8n/d8w.c`, `d8w.out`);
* `headline_extM_d8_witness` carries that run to the model extended with the manual semantics
  through `headline_extM`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Classify
open KrakenRefinement.Ext

namespace KrakenRefinement.Manual

private abbrev rsiM16 : AddrExpr := ⟨some (.reg .rsi), none, .int64 (-16)⟩
private abbrev rdiP16 : AddrExpr := ⟨some (.reg .rdi), none, .int64 16⟩

/-- `vmovdqu32 xmm17, [rsi - 16]`, `vprord xmm3, [rdi + 16], 8`, `vmovdqa32 [rdi + 16], xmm3`,
`ret`. -/
def d8Prog : Program :=
  [.instr (.avx .W64 .W128 (.vmovdqu32 (.avx (.xmm .mm17)) (.mem rsiM16))),
   .instr (.avx .W64 .W128 (.vprord (.avx (.xmm .mm3)) (.mem rdiP16) (.int64 8))),
   .instr (.avx .W64 .W128 (.vmovdqa32 (.mem rdiP16) (.avx (.xmm .mm3)))),
   .instr (.regular .W64 .W64 .ret)]

theorem d8Prog_classified : allInstrs extMB d8Prog = true := by decide +kernel

theorem d8Prog_progIn : ProgIn S_extM d8Prog :=
  progIn_of_all (fun _ => extMB_sound) d8Prog_classified

/-- The bytes of each directive of `d8Prog` (GNU `as` and LLVM MC, `objdump`). -/
def d8Bytes : List (List Nat) :=
  [[0x62, 0xE1, 0x7E, 0x08, 0x6F, 0x4E, 0xFF],
   [0x62, 0xF1, 0x65, 0x08, 0x72, 0x47, 0x01, 0x08],
   [0x62, 0xF1, 0x7D, 0x08, 0x7F, 0x5F, 0x01],
   [0xC3]]

/-- The three EVEX instructions have ModRM.mod = 01 (byte 5): their displacement is the scaled
byte, `disp8*N`. -/
theorem d8_mod01 : (d8Bytes.take 3).all (fun bs => bs.getD 5 0 / 64 == 1) = true := by decide

/-- `d8Prog` at 0x401000, no GOT. -/
def d8Image : Image := ⟨0x401000, d8Prog, d8Bytes, []⟩

theorem d8_wf : d8Image.WF := by decide +kernel

theorem d8Image_checkX : d8Image.checkX = true := by decide +kernel

/-- The `Host` of `d8Prog`. -/
@[instance_reducible] def d8Host : Host := d8Image.host d8_wf

/-- The general registers at the start: rsi = 0x600010, rdi = 0x5ffff0. -/
def d8Regs0 : Reg64s := (({} : Reg64s).set64 .rsi 0x600010#64).set64 .rdi 0x5ffff0#64

/-- The values the three instructions compute on this CPU (`test/hw/disp8n/d8w.out`): zmm17 the
data bytes zero-extended, zmm3 their dwords rotated right by 8 zero-extended, and the data memory
after the 16-byte store of xmm3. -/
def d8Post (s : MachineState) : Prop :=
  s.data.zmms.get512 .mm17 = 0x100f0e0d0c0b0a090807060504030201#512 ∧
    s.data.zmms.get512 .mm3 = 0x0d100f0e090c0b0a0508070601040302#512 ∧
    s.data.dmem = Mem.storeInt mem16 0x600000#64 16 (0x0d100f0e090c0b0a0508070601040302#128).toInt

/-- The vector registers after the first and second steps. -/
def d8Zmms1 : RegZmms := emZmms0.set (.xmm .mm17) memVal
def d8Zmms2 : RegZmms :=
  d8Zmms1.set (.xmm .mm3) (krArith .prord .W128 d8Zmms1 .mm3 .mm3 memVal 8)

theorem d8_post :
    d8Zmms2.get512 .mm17 = 0x100f0e0d0c0b0a090807060504030201#512 ∧
      d8Zmms2.get512 .mm3 = 0x0d100f0e090c0b0a0508070601040302#512 ∧
      d8Zmms2.get (.xmm .mm3) = 0x0d100f0e090c0b0a0508070601040302#128 := by
  decide +kernel

section
attribute [local instance] d8Host

theorem d8_encodableX : Encodable Enc.encX (fun _ => hintX0) :=
  d8Image.encodableX d8_wf d8Image_checkX

theorem d8Host_progIn : ProgIn S_extM Host.prog := d8Prog_progIn

private theorem d8_next (k : Nat) (hk : k ≤ 2) :
    Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ => decide +kernel

private theorem d8_canonical (k : Nat) (hk : k ≤ 3) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ => decide +kernel

/-- Kraken's start state, at directive 0. -/
def startD8 : MachineState :=
  ⟨{ regs := d8Regs0, zmms := emZmms0, dmem := mem16 }, Host.addrOf 0⟩

theorem d8_end : d8Image.base + (d8Image.exeProg.map (·.size)).sum = 0x401017 := by
  decide +kernel

/-- No code byte is in `mem16` (0x600000-0x60000f). -/
theorem d8_codeDisjoint (hints : Nat → Enc.encX.Hint) : CodeDisjoint Enc.encX hints mem16 :=
  fun _ _ hj hm => by
    have h1 := image_byteAddrX_lt d8_wf d8_end (by decide) hints hj
    have h2 := range_of_mem_At (by decide) hm
    simp at h2
    omega

/-- `R` holds for `startD8`. -/
theorem startD8_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.encX (fun _ => hintX0) startD8 σ :=
  rTotal Enc.encX (fun _ => hintX0) _ hne d8_encodableX (d8Image.codeConsistentX d8_wf _)
    (fun a ha => by
      have h := range_of_mem_At (by decide) ha
      simp at h
      exact canonical_of_lt (by omega))
    (d8_canonical 0 (by omega)) (d8_codeDisjoint _)

/-- After step `k`: vector registers `z`, the start's general registers and data memory, at
directive `k`. -/
private def AtD8 (k : Nat) (z : RegZmms) (s : MachineState) : Prop :=
  s.data.zmms = z ∧ s.data.regs = d8Regs0 ∧ s.data.dmem = mem16 ∧ s.pc = Host.addrOf k

/-- Kraken's address of both operands is 0x600000: 0x600010 - 16 and 0x5ffff0 + 16. -/
private theorem d8_addr_rsi (k : Nat) (hk : k ≤ 2) :
    AddrAny.krAddrAny d8Regs0 rsiM16 (Sse.rngOf k) = 0x600000#64 := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ => decide +kernel

private theorem d8_addr_rdi (k : Nat) (hk : k ≤ 2) :
    AddrAny.krAddrAny d8Regs0 rdiP16 (Sse.rngOf k) = 0x600000#64 := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ => decide +kernel

/-- Kraken: the three instructions from `startD8` reach `d8Post`. -/
theorem d8_steps : Eventually step1C d8Post startD8 := by
  refine .step _ (AtD8 1 d8Zmms1) ?_ fun s ⟨hz1, hr1, hm1, hp1⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 0) rfl rfl]
    refine (evexLoad_instrEffect 0 .mm17 rsiM16 _ _ true .W128).2 ?_
    rw [show startD8.data.regs = d8Regs0 from rfl, d8_addr_rsi 0 (by omega)]
    refine Sse.loadAvx_intro (fun h => by cases h) mem16_loadBytes ?_
    refine ⟨⟨?_, rfl, rfl, d8_next 0 (by omega)⟩, ?_, ?_⟩
    · dsimp only
      rw [memVal_ofBytes]
      rfl
    · rw [d8_next 0 (by omega)]; exact d8_canonical 1 (by omega)
    · decide +kernel
  refine .step _ (AtD8 2 d8Zmms2) ?_ fun s ⟨hz2, hr2, hm2, hp2⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 1) rfl hp1]
    refine (evexArith_instrEffect 1 .prord .W128 .mm3 .mm3 rdiP16 (.int64 8) _ _).2 ?_
    rw [hr1, d8_addr_rdi 1 (by omega)]
    refine Sse.loadAvx_intro (fun h => by cases h) (hm1 ▸ mem16_loadBytes) ?_
    refine ⟨⟨?_, hr1, hm1, d8_next 1 (by omega)⟩, ?_, ?_⟩
    · dsimp only
      rw [memVal_ofBytes, hz1]
      rfl
    · rw [d8_next 1 (by omega)]; exact d8_canonical 2 (by omega)
    · show Canonical (rspOf _)
      rw [rspOf]; dsimp only; rw [hr1]; decide +kernel
  refine .step _ d8Post ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect (k := 2) rfl hp2]
  refine (evexStore_instrEffect 2 .mm3 rdiP16 _ _ false .W128).2 ?_
  rw [hr2, d8_addr_rdi 2 (by omega)]
  refine Sse.storeAvx_intro (fun _ => by decide +kernel) (hm2 ▸ mem16_loadBytes) ?_
  obtain ⟨p1, p2, p3⟩ := d8_post
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · dsimp only
    rw [hz2]; exact p1
  · dsimp only
    rw [hz2]; exact p2
  · dsimp only
    rw [hm2, hz2]
    exact congrArg (fun v : BitVec 128 => Mem.storeInt mem16 0x600000#64 16 v.toInt) p3
  · rw [d8_next 2 (by omega)]; exact d8_canonical 3 (by omega)
  · show Canonical (rspOf { s.data with dmem := _ })
    rw [rspOf]; dsimp only; rw [hr2]; decide +kernel
end

/-- `headline_extM` on `d8Host` from `startD8`: a run of at least one step of the model with manual
semantics to a state `R`-related to a Kraken state with the results of `d8Post`. -/
theorem headline_extM_d8_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := d8Host
    ∃ σ, R Enc.encX (fun _ => hintX0) startD8 σ ∧
      ∃ n σ' s', 0 < n ∧ runNM n σ = some σ' ∧ d8Post s' ∧
        R Enc.encX (fun _ => hintX0) s' σ' := by
  letI := d8Host
  obtain ⟨σ, hR⟩ := startD8_R hne
  obtain ⟨n, σ', s', hrun, hp, hR', -, hd⟩ :=
    headline_extM (hints := fun _ => hintX0) startD8 σ _ d8Host_progIn d8_encodableX hR d8_steps
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hp, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.encX (fun _ => hintX0) s' startD8 σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hp.1 (by decide +kernel)

end KrakenRefinement.Manual
