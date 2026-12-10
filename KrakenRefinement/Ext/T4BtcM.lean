import KrakenRefinement.Ext.T4Shxd16M
import KrakenRefinement.Sim.Forms.T4.SoundBtcM

/-!
# Stage T4 (round 3, `S_t4BtcM`): the batch in `S_ext`, and its classifier on a test program

`btc` with a memory destination is an operation upstream Kraken added; the three proved cells
(`instrSim_t4BtcM`) are appended to `S_A`, and `upstreamOpB` and `not_extX_upstream_ops`
(`Ext/UpstreamOps.lean`) are narrowed to the `btc [m]` forms that stay out (as stages S1 and S3
did for their upstream operations).

* `t4BtcM_le_ext`: `S_t4BtcM ⊆ S_ext`, by `ext_embed`;
* `progIn_ext_of_t4BtcM`: `ProgIn S_ext p` from the Boolean classifier `t4BtcMB`;
* `t4BtcMProg`: one instruction of each cell (one with an index register, one with an
  imm8 above the operand width); `t4BtcMProg_classified` checks it by kernel evaluation;
* `t4BtcMB_rejects`: the classifier rejects the register forms (`S_bts`), the 8-bit form, the
  register-offset memory form (`btc [m], r`, proved later by round 4 stage P2 as `S_p2BtcMR`),
  the address-size-32 form and a memory
  form without a base.
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.T4
open KrakenRefinement.Sim.T4.Classify

/-- The batch `S_t4BtcM` is contained in `S_ext`. -/
theorem t4BtcM_le_ext : ∀ i, S_t4BtcM i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_t4BtcM {p : Program} (h : allInstrs t4BtcMB p = true) :
    ProgIn S_ext p :=
  Programs3a20.progIn_mono t4BtcM_le_ext (progIn_of_all (fun _ => t4BtcMB_sound) h)

/-- One instruction of each `S_t4BtcM` cell: `btc word [rsi], 3`, `btc dword [rsi + 4], 33`,
`btc qword [rsi + r8*8], 255`. -/
def t4BtcMProg : Program :=
  [.instr (.regular .W64 .W16 (.btc (.mem (mRsi 0)) (.imm (.int64 3)))),
   .instr (.regular .W64 .W32 (.btc (.mem (mRsi 4)) (.imm (.int64 33)))),
   .instr (.regular .W64 .W64 (.btc (.mem (mRsiR8 .W64 0)) (.imm (.int64 255))))]

/-- The classifier accepts every instruction of `t4BtcMProg` (and none is `pop rsp`). -/
theorem t4BtcMProg_classified : allInstrs t4BtcMB t4BtcMProg = true := by
  decide +kernel

theorem t4BtcMProg_progIn : ProgIn S_ext t4BtcMProg :=
  progIn_ext_of_t4BtcM t4BtcMProg_classified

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
