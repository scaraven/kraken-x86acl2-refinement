import KrakenRefinement.Ext.T4BtcM
import KrakenRefinement.Sim.Forms.P2.Sound

/-!
# Round 4 stage P2 (`S_p2BtcMR`): the batch in `S_ext`, and its classifier on a test program

`btc` with a memory destination is an operation upstream Kraken added; the three proved cells
`btc [b + ix + e], r` (`instrSim_p2BtcMR`) are appended to `S_A`, and `upstreamOpB` and
`not_extX_upstream_ops` (`Ext/UpstreamOps.lean`) are narrowed to the `btc [m]` forms that stay out.

* `p2BtcMR_le_ext`: `S_p2BtcMR ⊆ S_ext`, by `ext_embed`;
* `progIn_ext_of_p2BtcMR`: `ProgIn S_ext p` from the Boolean classifier `p2BtcMRB`;
* `p2BtcMRProg`: one instruction of each cell (one with an index register);
  `p2BtcMRProg_classified` checks it by kernel evaluation;
* `p2BtcMRB_rejects`: the classifier rejects the 8-bit form, the memory-offset form, the
  address-size-32 form (I-111), a memory form without a base, a `rip` base, the immediate form
  (`S_t4BtcM`) and a register destination.
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.P2
open KrakenRefinement.Sim.P2.Classify

/-- The batch `S_p2BtcMR` is contained in `S_ext`. -/
theorem p2BtcMR_le_ext : ∀ i, S_p2BtcMR i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_p2BtcMR {p : Program} (h : allInstrs p2BtcMRB p = true) :
    ProgIn S_ext p :=
  Programs3a20.progIn_mono p2BtcMR_le_ext (progIn_of_all (fun _ => p2BtcMRB_sound) h)

/-- One instruction of each `S_p2BtcMR` cell: `btc word [rsi], cx`, `btc dword [rsi + 4], edx`,
`btc qword [rsi + r8*2], rbx`. -/
def p2BtcMRProg : Program :=
  [.instr (.regular .W64 .W16 (.btc (.mem (mRsi 0)) (.regOrMem (.reg (.low .rcx .W16))))),
   .instr (.regular .W64 .W32 (.btc (.mem (mRsi 4)) (.regOrMem (.reg (.low .rdx .W32))))),
   .instr (.regular .W64 .W64 (.btc (.mem (mRsiR8 .W16 0)) (.regOrMem (.reg (.low .rbx .W64)))))]

/-- The classifier accepts every instruction of `p2BtcMRProg` (and none is `pop rsp`). -/
theorem p2BtcMRProg_classified : allInstrs p2BtcMRB p2BtcMRProg = true := by
  decide +kernel

theorem p2BtcMRProg_progIn : ProgIn S_ext p2BtcMRProg :=
  progIn_ext_of_p2BtcMR p2BtcMRProg_classified

/-- The classifier rejects the neighbouring forms that the batch does not cover. -/
theorem p2BtcMRB_rejects :
    [Instr.regular .W64 .W8 (.btc (.mem (mRsi 0)) (.regOrMem (.reg (.low .rcx .W8)))),
     .regular .W64 .W32 (.btc (.mem (mRsi 0)) (.regOrMem (.mem (mRsi 8)))),
     .regular .W32 .W32 (.btc (.mem (mRsi 0)) (.regOrMem (.reg (.low .rcx .W32)))),
     .regular .W64 .W32 (.btc (.mem ⟨none, none, .int64 0x1000⟩) (.regOrMem (.reg (.low .rcx .W32)))),
     .regular .W64 .W32 (.btc (.mem ⟨some .rip, none, .int64 0x10⟩) (.regOrMem (.reg (.low .rcx .W32)))),
     .regular .W64 .W32 (.btc (.mem (mRsi 0)) (.imm (.int64 3))),
     .regular .W64 .W64 (.btc (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rcx .W64))))
    ].all (fun i => !p2BtcMRB i) = true := by
  decide +kernel

end KrakenRefinement.Ext
