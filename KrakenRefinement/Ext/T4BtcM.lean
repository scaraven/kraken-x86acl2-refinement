import KrakenRefinement.HeadlineExt
import KrakenRefinement.Ext.T4Shxd16M
import KrakenRefinement.Sim.Forms.T4.SoundBtcM

/-!
# Stage T4 (round 3, `S_t4BtcM`): `btc [m], imm8` beside `S_ext`

`btc` with a memory destination is an operation upstream Kraken added, and
`not_extX_upstream_ops` (`Ext/UpstreamOps.lean`) states that no form of it is in `S_extX`, so
`S_ext`. That statement stays as it is; the three proved cells (`instrSim_t4BtcM`) are
therefore not appended to `S_A` but form, with `S_ext`, the set `S_ext4`:

* `S_ext4 i := S_ext i ∨ S_t4BtcM i`, `ext_le_ext4`, `instrSim_ext4`;
* `headline_ext4 : RefinementFor Enc.enc S_ext4` (and `headline_ext4_sig`), by the same
  generic theorems as `headline_ext`;
* `progIn_ext4_of_t4BtcM`: `ProgIn S_ext4 p` from the Boolean classifier `t4BtcMB`;
* `t4BtcMProg`: one instruction of each cell (one with an index register, one with an
  imm8 above the operand width); `t4BtcMProg_classified` checks it by kernel evaluation;
* `t4BtcMB_rejects`: the classifier rejects the register forms (`S_bts`), the 8-bit form, the
  register-offset memory form (`btc [m], r`, not proved), the address-size-32 form and a memory
  form without a base.
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.T4
open KrakenRefinement.Sim.T4.Classify

/-- `S_ext` with the `btc [m], imm8` cells. -/
def S_ext4 (i : Instr) : Prop := S_ext i ∨ Sim.T4.S_t4BtcM i

theorem ext_le_ext4 : ∀ i, S_ext i → S_ext4 i := fun _ => .inl

theorem t4BtcM_le_ext4 : ∀ i, Sim.T4.S_t4BtcM i → S_ext4 i := fun _ => .inr

theorem instrSim_ext4 : InstrSimFor Enc.enc S_ext4 :=
  instrSim_or instrSim_ext Sim.T4.instrSim_t4BtcM

/-- The refinement theorem for `S_ext4`. -/
theorem headline_ext4 : RefinementFor Enc.enc S_ext4 :=
  refinement_of_stepSim Enc.enc S_ext4 (stepSim_of_instrSim instrSim_ext4)

/-- `headline_ext4` with a red zone of `W` bytes and signal-handler clobbers. -/
theorem headline_ext4_sig (W : Nat) : RefinementSigFor W Enc.enc S_ext4 :=
  refinementSig_of_stepSim W Enc.enc S_ext4 (stepSim_of_instrSim instrSim_ext4)

/-- `ProgIn S_ext4` from the batch classifier. -/
theorem progIn_ext4_of_t4BtcM {p : Program} (h : allInstrs t4BtcMB p = true) :
    ProgIn S_ext4 p :=
  Programs3a20.progIn_mono t4BtcM_le_ext4 (progIn_of_all (fun _ => t4BtcMB_sound) h)

/-- One instruction of each `S_t4BtcM` cell: `btc word [rsi], 3`, `btc dword [rsi + 4], 33`,
`btc qword [rsi + r8*8], 255`. -/
def t4BtcMProg : Program :=
  [.instr (.regular .W64 .W16 (.btc (.mem (mRsi 0)) (.imm (.int64 3)))),
   .instr (.regular .W64 .W32 (.btc (.mem (mRsi 4)) (.imm (.int64 33)))),
   .instr (.regular .W64 .W64 (.btc (.mem (mRsiR8 .W64 0)) (.imm (.int64 255))))]

/-- The classifier accepts every instruction of `t4BtcMProg` (and none is `pop rsp`). -/
theorem t4BtcMProg_classified : allInstrs t4BtcMB t4BtcMProg = true := by
  decide +kernel

theorem t4BtcMProg_progIn : ProgIn S_ext4 t4BtcMProg :=
  progIn_ext4_of_t4BtcM t4BtcMProg_classified

/-- The classifier rejects the neighbouring forms that the batch does not cover. -/
theorem t4BtcMB_rejects :
    [Instr.regular .W64 .W64 (.btc (.reg (.low .rax .W64)) (.imm (.int64 3))),
     .regular .W64 .W8 (.btc (.mem (mRsi 0)) (.imm (.int64 3))),
     .regular .W64 .W32 (.btc (.mem (mRsi 0)) (.reg (.low .rcx .W32))),
     .regular .W32 .W32 (.btc (.mem (mRsi 0)) (.imm (.int64 3))),
     .regular .W64 .W32 (.btc (.mem ⟨none, none, .int64 0x1000⟩) (.imm (.int64 3)))
    ].all (fun i => !t4BtcMB i) = true := by
  decide +kernel

end KrakenRefinement.Ext
