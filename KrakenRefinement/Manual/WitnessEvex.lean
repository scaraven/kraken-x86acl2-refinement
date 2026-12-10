import KrakenRefinement.Manual.Witness

/-!
# Stage U2: a run through the thirteen EVEX `S_D` forms, carried to the model with manual semantics

* `eProg`: `vmovdqu32` and `vmovdqa32` at xmm, ymm and zmm, `vprord` at the three widths (counts 5,
  37 and 0), `vpternlogd` at the three widths (immediates `0x96`, `0xE8`, `0xCA`), `vpsrld zmm` by
  7, then `ret`; registers from both halves of the register file (`xmm17`, `ymm20`, `zmm25`, …);
  `eImage_checkX` checks the encoder emits the bytes of GNU `as` for it (`test/u2/witness/e.s`);
* `e_steps`: Kraken runs the thirteen instructions from `startE` to `ePost`, whose values are the
  ones this CPU (AMD EPYC 9254) computes for the same instructions and inputs
  (`test/u2/witness/ew.c`, `ew.out`): bits above the operation width cleared;
* `headline_extM_e_witness` carries that run to the model extended with the manual semantics
  through `headline_extM`.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out
open KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Sim.Classify
open KrakenRefinement.Ext

namespace KrakenRefinement.Manual

/-- The thirteen EVEX `S_D` forms, then `ret`. -/
def eProg : Program :=
  [.instr (Instr.avx .W64 .W128 (.vmovdqu32 (.avx (.xmm .mm17)) (.avx (.xmm .mm2)))),
   .instr (Instr.avx .W64 .W256 (.vmovdqu32 (.avx (.ymm .mm3)) (.avx (.ymm .mm20)))),
   .instr (Instr.avx .W64 .W512 (.vmovdqu32 (.avx (.zmm .mm25)) (.avx (.zmm .mm4)))),
   .instr (Instr.avx .W64 .W128 (.vmovdqa32 (.avx (.xmm .mm5)) (.avx (.xmm .mm30)))),
   .instr (Instr.avx .W64 .W256 (.vmovdqa32 (.avx (.ymm .mm22)) (.avx (.ymm .mm6)))),
   .instr (Instr.avx .W64 .W512 (.vmovdqa32 (.avx (.zmm .mm7)) (.avx (.zmm .mm8)))),
   .instr (Instr.avx .W64 .W128 (.vprord (.avx (.xmm .mm9)) (.avx (.xmm .mm2)) (.int64 5))),
   .instr (Instr.avx .W64 .W256 (.vprord (.avx (.ymm .mm10)) (.avx (.ymm .mm20)) (.int64 37))),
   .instr (Instr.avx .W64 .W512 (.vprord (.avx (.zmm .mm26)) (.avx (.zmm .mm4)) (.int64 0))),
   .instr (Instr.avx .W64 .W128 (.vpternlogd (.avx (.xmm .mm11)) (.avx (.xmm .mm2)) (.avx (.xmm .mm4)) (.int64 150))),
   .instr (Instr.avx .W64 .W256 (.vpternlogd (.avx (.ymm .mm27)) (.avx (.ymm .mm20)) (.avx (.ymm .mm30)) (.int64 232))),
   .instr (Instr.avx .W64 .W512 (.vpternlogd (.avx (.zmm .mm12)) (.avx (.zmm .mm8)) (.avx (.zmm .mm6)) (.int64 202))),
   .instr (Instr.avx .W64 .W512 (.vpsrld (.avx (.zmm .mm13)) (.avx (.zmm .mm4)) (.int64 7))),
   .instr (.regular .W64 .W64 .ret)]

theorem eProg_classified : allInstrs extMB eProg = true := by decide +kernel

theorem eProg_progIn : ProgIn S_extM eProg :=
  progIn_of_all (fun _ => extMB_sound) eProg_classified

/-- The bytes of each directive of `eProg` (GNU `as`, `objdump`). -/
def eBytes : List (List Nat) :=
  [[0x62, 0xE1, 0x7E, 0x08, 0x6F, 0xCA],
   [0x62, 0xB1, 0x7E, 0x28, 0x6F, 0xDC],
   [0x62, 0x61, 0x7E, 0x48, 0x6F, 0xCC],
   [0x62, 0x91, 0x7D, 0x08, 0x6F, 0xEE],
   [0x62, 0xE1, 0x7D, 0x28, 0x6F, 0xF6],
   [0x62, 0xD1, 0x7D, 0x48, 0x6F, 0xF8],
   [0x62, 0xF1, 0x35, 0x08, 0x72, 0xC2, 0x05],
   [0x62, 0xB1, 0x2D, 0x28, 0x72, 0xC4, 0x25],
   [0x62, 0xF1, 0x2D, 0x40, 0x72, 0xC4, 0x00],
   [0x62, 0x73, 0x6D, 0x08, 0x25, 0xDC, 0x96],
   [0x62, 0x03, 0x5D, 0x20, 0x25, 0xDE, 0xE8],
   [0x62, 0x73, 0x3D, 0x48, 0x25, 0xE6, 0xCA],
   [0x62, 0xF1, 0x15, 0x48, 0x72, 0xD4, 0x07], [0xC3]]

/-- `eProg` at 0x401000, no GOT. -/
def eImage : Image := ⟨0x401000, eProg, eBytes, []⟩

theorem e_wf : eImage.WF := by decide +kernel

theorem eImage_checkX : eImage.checkX = true := by decide +kernel

/-- The `Host` of `eProg`. -/
@[instance_reducible] def eHost : Host := eImage.host e_wf

/-- The start vector registers (`ew.c`). -/
def eZmms0 : RegZmms :=
  { zmm2 := 0xf6ece6e4e6ecf604_1b314b698bb1e00e_4076b5f33580ca18_6fc51f82e44fb92c_9e1993169823ad40_d76d0caf51fcab5e_10cb8a4d0fdaa97c_532e0df0d7c2b1a4#512,
    zmm3 := 0xec60df64ea7b0daa_4df1a05510cc9360_330cebd0bbaca3a0_a3acbbd0eb0c3865_98d1155aa5fb52af_1780f469e96af688_1bb95d02b2681fe1_a9774b2505ebd7c9#512,
    zmm4 := 0xe2d9d8dfee05244b_7fb6f54190e74bb2_269d21a83cd87723_d793521ef2ceb29e_928e929eb2cef223_5793dc287cdd41b2_26a72bbc50f19a4b_ffc0895a3314fdee#512,
    zmm5 := 0xd84dd15af2943bf1_b17b4a281002fe04_19335785bd0450a6_0b75ee6cf9902cd7_8c460fe2bfa69792_97a6bfe2144b8cdc_3190fe71f37a10b0_5509c78f613d2313#512,
    zmm6 := 0xc9c1c5daf61e5292_e33ba414951db65b_07c48d624330292e_3f5c85ba004dab10_81039126cc7e3701_d7b9a7a1a7b9d706_3c7ed12b91088615_b05205c48f664938#512,
    zmm7 := 0xbf3abe55faa86938_1500f900153869ad_fa5ac33ac45cfdb1_7343210d070f2549_7bc00e6ad951dc75_17cc8f603f2c2730_476c9fe53491017a_06a043f9bd8f6f5d#512,
    zmm8 := 0xb5aeb7d0f93780d9_47c04eec955321ff_edebf9174588d634_a72ab85b0ecc9f82_75788baee6297ce4_57df771ad29a725a_525a729ad21f77e4_5ce9812eebb89582#512,
    zmm9 := 0xab22b050fdc1977f_7985a3d31a6ed951_e07c2ff4cbb4afbc_db0c54a9108e1ebb_6f350df7f3012153_97f25ad96508bd84_5d48455475a8ed49_b232bf6319e1bba7#512,
    zmm10 := 0xa19ba9cb0150ae20_ab4af8bf9a898ca3_d31265d14ce0833f_0ff3ebf7175098f4_69ed8a3b00d4c1c2_dc054293fd7608ae_63311309133168ae_087bfd98470ae1cc#512,
    zmm11 := 0x920fa24605dac5c6_dd0a52ab1aa444f5_c1a39ba9d20c5cc7_43da82451e0d122d_63aa077f08ac6636_1c182a5290e953d8_6e1fe6c3b6bfde13_63c440cd753307f1#512,
    zmm12 := 0x888396c60964dc67_0fcfa7979fbff74c_b439d1865338354a_77c11e9325cf9166_586789c3158406a5_5c2b121128579e02_790db9785448547d_b90d7e02a35c2d16#512,
    zmm13 := 0x7efc8f410df3f30d_4194fc831fdaaf9e_a7ca0763d4640ecd_aba3b5e62c8c0ba4_521f0607225cab14_9c3ef5cbbbc5e92c_84fb8732f7d6cfe2_0f56bc37d185533b#512,
    zmm17 := 0x51d1733218204f9b_099e552e294685eb_6e18e4d2e21468e3_803a1b1e438ff888_3a09ff1c56b235da_9c8590c211821ad4_b0aece1079ffac7b_6c7fb4108929ebcf#512,
    zmm20 := 0x333259a824c88f83_a4e854edae97a8e1_47d086646a98ee71_1cefea0d58d06b33_233b80e87d351a27_61be48f5cfd10052_cc734239589f13af_6e5a6eaf13a45d3e#512,
    zmm22 := 0x1a1a4ba32cdcbdca_086d03c5aecd1385_28f7f21971f0a07c_84b818a9664f64a5_17b07a7092e55f0a_e1e41373fab296a6_e24fe3a899b60479_1ff1ef196ff6a988#512,
    zmm25 := 0xfc7b3119338402b7_9eb70284381e3680_01af94abf974260a_2068e7987b90d750_00e2f641b968495c_a11dc6a6b8017724_031457d17d566bad_21cca9b8f9711bf7#512,
    zmm26 := 0xf2f42a94370e1958_d07c5770b834e9d2_ef45ca887aa0ff8d_544f7ee67d4d518e_fa9f7885c640e9cb_e130ae65506fc24e_0e022a861be4e112_7c15e7ed279a411c#512,
    zmm27 := 0xe36823143b9830fe_023cb157384fa124_e2d60065fbccd315_88361a34840fd0c7_f457f5c9d3138e3a_21439624e3dd1278_19f0fd40be6d5777_d25e252255c36741#512,
    zmm30 := 0xc5c9098a474075e6_9886b01bbda0bf1f_bb8ea7f7835059a3_24e6e41e99504372_dd897195fa96738c_e6774957a62cf3f6_35b571699d0dbeab_d43edfc1e43ed9b0#512 }

def eZmms1 : RegZmms := eZmms0.set512 .mm17 (movV 0 eZmms0 .mm2)
def eZmms2 : RegZmms := eZmms1.set512 .mm3 (movV 1 eZmms1 .mm20)
def eZmms3 : RegZmms := eZmms2.set512 .mm25 (movV 2 eZmms2 .mm4)
def eZmms4 : RegZmms := eZmms3.set512 .mm5 (movV 0 eZmms3 .mm30)
def eZmms5 : RegZmms := eZmms4.set512 .mm22 (movV 1 eZmms4 .mm6)
def eZmms6 : RegZmms := eZmms5.set512 .mm7 (movV 2 eZmms5 .mm8)
def eZmms7 : RegZmms := eZmms6.set512 .mm9 (prordV 0 eZmms6 .mm2 5#8)
def eZmms8 : RegZmms := eZmms7.set512 .mm10 (prordV 1 eZmms7 .mm20 37#8)
def eZmms9 : RegZmms := eZmms8.set512 .mm26 (prordV 2 eZmms8 .mm4 0#8)
def eZmms10 : RegZmms := eZmms9.set512 .mm11 (ternV 0 eZmms9 .mm11 .mm2 .mm4 150#8)
def eZmms11 : RegZmms := eZmms10.set512 .mm27 (ternV 1 eZmms10 .mm27 .mm20 .mm30 232#8)
def eZmms12 : RegZmms := eZmms11.set512 .mm12 (ternV 2 eZmms11 .mm12 .mm8 .mm6 202#8)
def eZmms13 : RegZmms := eZmms12.set512 .mm13 (psrldZV eZmms12 .mm4 7#8)

/-- The values the thirteen instructions compute on this CPU (`test/u2/witness/ew.out`). -/
def ePost (s : MachineState) : Prop :=
  s.data.zmms.get512 .mm17 = 0x0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_10cb8a4d0fdaa97c_532e0df0d7c2b1a4#512 ∧
    s.data.zmms.get512 .mm3 = 0x0000000000000000_0000000000000000_0000000000000000_0000000000000000_233b80e87d351a27_61be48f5cfd10052_cc734239589f13af_6e5a6eaf13a45d3e#512 ∧
    s.data.zmms.get512 .mm25 = 0xe2d9d8dfee05244b_7fb6f54190e74bb2_269d21a83cd87723_d793521ef2ceb29e_928e929eb2cef223_5793dc287cdd41b2_26a72bbc50f19a4b_ffc0895a3314fdee#512 ∧
    s.data.zmms.get512 .mm5 = 0x0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_35b571699d0dbeab_d43edfc1e43ed9b0#512 ∧
    s.data.zmms.get512 .mm22 = 0x0000000000000000_0000000000000000_0000000000000000_0000000000000000_81039126cc7e3701_d7b9a7a1a7b9d706_3c7ed12b91088615_b05205c48f664938#512 ∧
    s.data.zmms.get512 .mm7 = 0xb5aeb7d0f93780d9_47c04eec955321ff_edebf9174588d634_a72ab85b0ecc9f82_75788baee6297ce4_57df771ad29a725a_525a729ad21f77e4_5ce9812eebb89582#512 ∧
    s.data.zmms.get512 .mm9 = 0x0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_68865c52e07ed54b_8299706f26be158d#512 ∧
    s.data.zmms.get512 .mm10 = 0x0000000000000000_0000000000000000_0000000000000000_0000000000000000_4119dc073be9a8d1_ab0df247967e8802_ce639a117ac4f89d_7b72d375f09d22e9#512 ∧
    s.data.zmms.get512 .mm26 = 0xe2d9d8dfee05244b_7fb6f54190e74bb2_269d21a83cd87723_d793521ef2ceb29e_928e929eb2cef223_5793dc287cdd41b2_26a72bbc50f19a4b_ffc0895a3314fdee#512 ∧
    s.data.zmms.get512 .mm11 = 0x0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_58734732e994ed24_cf2ac46791e54bbb#512 ∧
    s.data.zmms.get512 .mm27 = 0x0000000000000000_0000000000000000_0000000000000000_0000000000000000_f51bf1c9fb171a2e_61774875e7dd1272_1df171699c0d17af_d65e6fa355a65d30#512 ∧
    s.data.zmms.get512 .mm12 = 0xc1c2d7d8ff3e82d1_e7f006849513215f_a7eddd6641081c24_2f1c993b04ccbb12_d16099a6cc7a35a4_d79bb7b087ba5306_547a701bd108d664_185b01c6af3a452a#512 ∧
    s.data.zmms.get512 .mm13 = 0x01c5b3b101dc0a48_00ff6dea0121ce97_004d3a430079b0ee_01af26a401e59d65_01251d2501659de4_00af27b800f9ba83_004d4e5700a1e334_01ff8112006629fb#512

theorem e_post : ePost ⟨{ regs := {}, zmms := eZmms13 }, 0⟩ := by
  unfold ePost; decide +kernel

section
attribute [local instance] eHost

theorem e_encodableX : Encodable Enc.encX (fun _ => hintX0) :=
  eImage.encodableX e_wf eImage_checkX

theorem eHost_progIn : ProgIn S_extM Host.prog := eProg_progIn

private theorem e_next (k : Nat) (hk : k ≤ 12) :
    Host.addrOf k + Int64.ofNat (Host.layout.instrSize k) = Host.addrOf (k + 1) := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _
  | 12, _ => decide +kernel

private theorem e_canonical (k : Nat) (hk : k ≤ 13) : Canonical (Host.addrOf k).toBitVec := by
  simp only [Image.host_addrOf]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 13, _ => decide +kernel

/-- Kraken's start state, at directive 0 (general registers zero). -/
def startE : MachineState := ⟨{ regs := {}, zmms := eZmms0 }, Host.addrOf 0⟩

/-- `R` holds for `startE`. -/
theorem startE_R [SailChoice] (hne : Nonempty SailChoice.src.α) :
    ∃ σ, R Enc.encX (fun _ => hintX0) startE σ :=
  rTotal Enc.encX (fun _ => hintX0) _ hne e_encodableX (eImage.codeConsistentX e_wf _)
    (fun _ ha => absurd ha (Std.ExtHashMap.not_mem_empty))
    (e_canonical 0 (by omega)) (fun _ _ _ h => Std.ExtHashMap.not_mem_empty h)

/-- The state after step `k`: vector registers `z`, the start's general registers, at
directive `k`. -/
private def AtZ (z : RegZmms) (k : Nat) (s : MachineState) : Prop :=
  s.data.zmms = z ∧ s.data.regs = startE.data.regs ∧ s.pc = Host.addrOf k

/-- Kraken: the thirteen instructions from `startE` reach `ePost`. -/
theorem e_steps : Eventually step1C ePost startE := by
  refine .step _ (AtZ eZmms1 1) ?_ fun s ⟨hz1, hr1, hp1⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 0) rfl rfl, vmovdqu32X_instrEffect]
    refine ⟨⟨rfl, rfl, e_next 0 (by omega)⟩, ?_, ?_⟩
    · rw [e_next 0 (by omega)]; exact e_canonical 1 (by omega)
    · decide +kernel
  refine .step _ (AtZ eZmms2 2) ?_ fun s ⟨hz2, hr2, hp2⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 1) rfl hp1, vmovdqu32Y_instrEffect]
    refine ⟨⟨by dsimp only; rw [hz1]; rfl, hr1, e_next 1 (by omega)⟩, ?_, ?_⟩
    · rw [e_next 1 (by omega)]; exact e_canonical 2 (by omega)
    · show Canonical (rspOf { s.data with zmms := _ })
      rw [rspOf]; dsimp only; rw [hr1]; decide +kernel
  refine .step _ (AtZ eZmms3 3) ?_ fun s ⟨hz3, hr3, hp3⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 2) rfl hp2, vmovdqu32Z_instrEffect]
    refine ⟨⟨by dsimp only; rw [hz2]; rfl, hr2, e_next 2 (by omega)⟩, ?_, ?_⟩
    · rw [e_next 2 (by omega)]; exact e_canonical 3 (by omega)
    · show Canonical (rspOf { s.data with zmms := _ })
      rw [rspOf]; dsimp only; rw [hr2]; decide +kernel
  refine .step _ (AtZ eZmms4 4) ?_ fun s ⟨hz4, hr4, hp4⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 3) rfl hp3, vmovdqa32X_instrEffect]
    refine ⟨⟨by dsimp only; rw [hz3]; rfl, hr3, e_next 3 (by omega)⟩, ?_, ?_⟩
    · rw [e_next 3 (by omega)]; exact e_canonical 4 (by omega)
    · show Canonical (rspOf { s.data with zmms := _ })
      rw [rspOf]; dsimp only; rw [hr3]; decide +kernel
  refine .step _ (AtZ eZmms5 5) ?_ fun s ⟨hz5, hr5, hp5⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 4) rfl hp4, vmovdqa32Y_instrEffect]
    refine ⟨⟨by dsimp only; rw [hz4]; rfl, hr4, e_next 4 (by omega)⟩, ?_, ?_⟩
    · rw [e_next 4 (by omega)]; exact e_canonical 5 (by omega)
    · show Canonical (rspOf { s.data with zmms := _ })
      rw [rspOf]; dsimp only; rw [hr4]; decide +kernel
  refine .step _ (AtZ eZmms6 6) ?_ fun s ⟨hz6, hr6, hp6⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 5) rfl hp5, vmovdqa32Z_instrEffect]
    refine ⟨⟨by dsimp only; rw [hz5]; rfl, hr5, e_next 5 (by omega)⟩, ?_, ?_⟩
    · rw [e_next 5 (by omega)]; exact e_canonical 6 (by omega)
    · show Canonical (rspOf { s.data with zmms := _ })
      rw [rspOf]; dsimp only; rw [hr5]; decide +kernel
  refine .step _ (AtZ eZmms7 7) ?_ fun s ⟨hz7, hr7, hp7⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 6) rfl hp6, vprordX_instrEffect]
    have hi : Sse.immByte 6 (.int64 5) = 5#8 := by decide +kernel
    refine ⟨⟨by dsimp only; rw [hz6, hi]; rfl, hr6, e_next 6 (by omega)⟩, ?_, ?_⟩
    · rw [e_next 6 (by omega)]; exact e_canonical 7 (by omega)
    · show Canonical (rspOf { s.data with zmms := _ })
      rw [rspOf]; dsimp only; rw [hr6]; decide +kernel
  refine .step _ (AtZ eZmms8 8) ?_ fun s ⟨hz8, hr8, hp8⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 7) rfl hp7, vprordY_instrEffect]
    have hi : Sse.immByte 7 (.int64 37) = 37#8 := by decide +kernel
    refine ⟨⟨by dsimp only; rw [hz7, hi]; rfl, hr7, e_next 7 (by omega)⟩, ?_, ?_⟩
    · rw [e_next 7 (by omega)]; exact e_canonical 8 (by omega)
    · show Canonical (rspOf { s.data with zmms := _ })
      rw [rspOf]; dsimp only; rw [hr7]; decide +kernel
  refine .step _ (AtZ eZmms9 9) ?_ fun s ⟨hz9, hr9, hp9⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 8) rfl hp8, vprordZ_instrEffect]
    have hi : Sse.immByte 8 (.int64 0) = 0#8 := by decide +kernel
    refine ⟨⟨by dsimp only; rw [hz8, hi]; rfl, hr8, e_next 8 (by omega)⟩, ?_, ?_⟩
    · rw [e_next 8 (by omega)]; exact e_canonical 9 (by omega)
    · show Canonical (rspOf { s.data with zmms := _ })
      rw [rspOf]; dsimp only; rw [hr8]; decide +kernel
  refine .step _ (AtZ eZmms10 10) ?_ fun s ⟨hz10, hr10, hp10⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 9) rfl hp9, vpternlogdX_instrEffect]
    have hi : Sse.immByte 9 (.int64 150) = 150#8 := by decide +kernel
    refine ⟨⟨by dsimp only; rw [hz9, hi]; rfl, hr9, e_next 9 (by omega)⟩, ?_, ?_⟩
    · rw [e_next 9 (by omega)]; exact e_canonical 10 (by omega)
    · show Canonical (rspOf { s.data with zmms := _ })
      rw [rspOf]; dsimp only; rw [hr9]; decide +kernel
  refine .step _ (AtZ eZmms11 11) ?_ fun s ⟨hz11, hr11, hp11⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 10) rfl hp10, vpternlogdY_instrEffect]
    have hi : Sse.immByte 10 (.int64 232) = 232#8 := by decide +kernel
    refine ⟨⟨by dsimp only; rw [hz10, hi]; rfl, hr10, e_next 10 (by omega)⟩, ?_, ?_⟩
    · rw [e_next 10 (by omega)]; exact e_canonical 11 (by omega)
    · show Canonical (rspOf { s.data with zmms := _ })
      rw [rspOf]; dsimp only; rw [hr10]; decide +kernel
  refine .step _ (AtZ eZmms12 12) ?_ fun s ⟨hz12, hr12, hp12⟩ => ?_
  · unfold step1C
    rw [step1_eq_instrEffect (k := 11) rfl hp11, vpternlogdZ_instrEffect]
    have hi : Sse.immByte 11 (.int64 202) = 202#8 := by decide +kernel
    refine ⟨⟨by dsimp only; rw [hz11, hi]; rfl, hr11, e_next 11 (by omega)⟩, ?_, ?_⟩
    · rw [e_next 11 (by omega)]; exact e_canonical 12 (by omega)
    · show Canonical (rspOf { s.data with zmms := _ })
      rw [rspOf]; dsimp only; rw [hr11]; decide +kernel
  refine .step _ ePost ?_ fun s h => .done _ h
  unfold step1C
  rw [step1_eq_instrEffect (k := 12) rfl hp12, vpsrldZ_instrEffect]
  have hi : Sse.immByte 12 (.int64 7) = 7#8 := by decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · show ePost ⟨{ s.data with zmms := _ }, _⟩
    have h := e_post
    simp only [ePost] at h ⊢
    rw [hz12, hi]
    exact h
  · rw [e_next 12 (by omega)]; exact e_canonical 13 (by omega)
  · show Canonical (rspOf { s.data with zmms := _ })
    rw [rspOf]; dsimp only; rw [hr12]; decide +kernel
end

/-- `headline_extM` on `eHost` from `startE`: a run of at least one step of the model with manual
semantics to a state `R`-related to a Kraken state with the results of `ePost`. -/
theorem headline_extM_e_witness [SailChoice] (hne : Nonempty SailChoice.src.α) :
    letI := eHost
    ∃ σ, R Enc.encX (fun _ => hintX0) startE σ ∧
      ∃ n σ' s', 0 < n ∧ runNM n σ = some σ' ∧ ePost s' ∧
        R Enc.encX (fun _ => hintX0) s' σ' := by
  letI := eHost
  obtain ⟨σ, hR⟩ := startE_R hne
  obtain ⟨n, σ', s', hrun, hp, hR', -, hd⟩ :=
    headline_extM (hints := fun _ => hintX0) startE σ _ eHost_progIn e_encodableX hR e_steps
  refine ⟨σ, hR, n, σ', s', Nat.pos_of_ne_zero fun hn => ?_, hrun, hp, hR'⟩
  subst hn
  cases hrun
  have := rDetermines Enc.encX (fun _ => hintX0) s' startE σ hR' hR fun a => (hd a).symm
  subst this
  exact absurd hp.1 (by decide +kernel)

end KrakenRefinement.Manual
