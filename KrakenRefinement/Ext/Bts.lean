import KrakenRefinement.Ext.Set
import KrakenRefinement.Sim.Forms.Bts.Sound

/-!
# Stage S3 (`Bts`): the batch in `S_ext`, and its classifier on a test program

* `bts_le_ext`: `S_bts ⊆ S_ext`, by `ext_embed`;
* `progIn_ext_of_bts`: `ProgIn S_ext p` from the Boolean classifier `btsB`;
* `btsProg`: 8 instructions, every form once, with and without a REX prefix, an offset register
  and a base among `r8`-`r15`, and immediates below and above the width; `btsProg_classified`
  checks it by kernel evaluation, and `btsB_rejects` checks that the classifier rejects the
  neighbouring forms outside the batch (16-bit, a memory destination, a memory source).
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.Bts
open KrakenRefinement.Sim.Bts.Classify

/-- The batch `S_bts` is contained in `S_ext`. -/
theorem bts_le_ext : ∀ i, S_bts i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_bts {p : Program} (h : allInstrs btsB p = true) : ProgIn S_ext p :=
  Programs3a20.progIn_mono bts_le_ext (progIn_of_all (fun _ => btsB_sound) h)

/-- 8 instructions of `S_bts`, every form once. -/
def btsProg : Program :=
  [.instr (.regular .W64 .W64 (.bts (.low .rax .W64) (.reg (.low .rcx .W64)))),
   .instr (.regular .W64 .W32 (.bts (.low .r9 .W32) (.reg (.low .r10 .W32)))),
   .instr (.regular .W64 .W64 (.bts (.low .r8 .W64) (.imm (.int64 63)))),
   .instr (.regular .W64 .W32 (.bts (.low .rdx .W32) (.imm (.int64 31)))),
   .instr (.regular .W64 .W64 (.btc (.reg (.low .rbx .W64)) (.regOrMem (.reg (.low .rdx .W64))))),
   .instr (.regular .W64 .W32 (.btc (.reg (.low .rsi .W32)) (.regOrMem (.reg (.low .rdi .W32))))),
   .instr (.regular .W64 .W64 (.btc (.reg (.low .r11 .W64)) (.imm (.int64 70)))),
   .instr (.regular .W64 .W32 (.btc (.reg (.low .rcx .W32)) (.imm (.int64 0))))]

/-- The classifier accepts every instruction of `btsProg` (and none is `pop rsp`). -/
theorem btsProg_classified : allInstrs btsB btsProg = true := by decide +kernel

theorem btsProg_progIn : ProgIn S_ext btsProg := progIn_ext_of_bts btsProg_classified

/-- The classifier rejects the neighbouring forms that the batch does not cover. -/
theorem btsB_rejects :
    [Instr.regular .W64 .W16 (.bts (.low .rax .W16) (.reg (.low .rcx .W16))),
     .regular .W64 .W16 (.bts (.low .rax .W16) (.imm (.int64 3))),
     .regular .W64 .W16 (.btc (.reg (.low .rax .W16)) (.regOrMem (.reg (.low .rcx .W16)))),
     .regular .W64 .W16 (.btc (.reg (.low .rax .W16)) (.imm (.int64 3))),
     .regular .W64 .W64 (.btc (.mem ⟨some (.reg .rdi), none, .int64 0⟩)
       (.regOrMem (.reg (.low .rcx .W64)))),
     .regular .W64 .W64 (.btc (.mem ⟨some (.reg .rdi), none, .int64 0⟩) (.imm (.int64 3))),
     .regular .W64 .W64 (.btc (.reg (.low .rax .W64)) (.regOrMem (.mem ⟨some (.reg .rdi), none,
       .int64 0⟩))),
     .regular .W64 .W64 (.bt (.low .rax .W64) (.reg (.low .rcx .W64)))].all
      (fun i => !btsB i) = true := by
  decide +kernel

end KrakenRefinement.Ext
