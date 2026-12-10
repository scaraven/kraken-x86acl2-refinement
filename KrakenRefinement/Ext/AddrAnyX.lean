import KrakenRefinement.Ext.SetX
import KrakenRefinement.Sim.Lib.Classify

/-!
# Stage S7 (`AddrAnyX`): the batch in `S_extX`, and its classifier on a test program

* `addrAnyX_le_extX`: `S_addrAnyX ⊆ S_extX` (it is the last disjunct of `S_C`);
* `progIn_extX_of_addrAnyX`: `ProgIn S_extX p` from the Boolean classifier `addrAnyXB`;
* `addrAnyXProg`: one instruction of each of the 20 forms, the operands cycling through
  rip-relative, absolute, index-only (with an r8-r15 index, which needs REX.X or VEX.X) and
  base+index; `addrAnyXProg_classified` checks it by kernel evaluation, and `addrAnyXB_rejects`
  that the classifier rejects neighbouring forms outside the batch: the ymm stores (I-7), address
  size 32, `vmovaps`/`vmovdqa` (upstream operations, `Ext/UpstreamOps.lean`; stage T2 put their
  memory forms in its own batch `S_vexA`, `Ext/VexAWitness.lean`) and `mulx` at 16 bits.
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.AddrAny

-- `or_true` closes the goal while `S_addrAnyX` is the last disjunct of `S_C`, `true_or` once a
-- batch follows it (stage T2's `S_vexA`); the linter flags whichever is unused.
set_option linter.unusedSimpArgs false in
/-- The batch `S_addrAnyX` is contained in `S_extX`. -/
theorem addrAnyX_le_extX : ∀ i, S_addrAnyX i → S_extX i := fun _ h => by
  simp only [S_extX, S_C, h, true_or, or_true]

/-- `ProgIn S_extX` from the batch classifier. -/
theorem progIn_extX_of_addrAnyX {p : Program} (h : allInstrs addrAnyXB p = true) :
    ProgIn S_extX p :=
  progIn_of_all (fun _ hi => addrAnyX_le_extX _ (addrAnyXB_sound hi)) h

/-- The operands the test program cycles through. -/
def aaxOps : List AddrExpr :=
  [⟨some .rip, none, .int64 0x100⟩, ⟨none, none, .int64 0x600000⟩,
   ⟨none, some ⟨.r12, .W16⟩, .int64 (-8)⟩, ⟨some (.reg .r13), some ⟨.rcx, .W64⟩, .int64 0x10⟩]

/-- The operand number `k` of `aaxOps` (cyclically). -/
def aaxOp (k : Nat) : AddrExpr := aaxOps.getD (k % 4) ⟨none, none, .int64 0⟩

/-- One instruction of each form of `S_addrAnyX`. -/
def addrAnyXProg : Program :=
  [.instr (.avx .W64 .W128 (.movups (.avx (.xmm .mm1)) (.mem (aaxOp 0)))),
   .instr (.avx .W64 .W128 (.movaps (.avx (.xmm .mm9)) (.mem (aaxOp 1)))),
   .instr (.avx .W64 .W128 (.movdqu (.avx (.xmm .mm2)) (.mem (aaxOp 2)))),
   .instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm15)) (.mem (aaxOp 3)))),
   .instr (.avx .W64 .W128 (.movups (.mem (aaxOp 4)) (.avx (.xmm .mm3)))),
   .instr (.avx .W64 .W128 (.movaps (.mem (aaxOp 5)) (.avx (.xmm .mm10)))),
   .instr (.avx .W64 .W128 (.movdqu (.mem (aaxOp 6)) (.avx (.xmm .mm4)))),
   .instr (.avx .W64 .W128 (.movdqa (.mem (aaxOp 7)) (.avx (.xmm .mm11)))),
   .instr (.avx .W64 .W128 (.paddd (.avx (.xmm .mm5)) (.mem (aaxOp 8)))),
   .instr (.avx .W64 .W128 (.pshufd (.avx (.xmm .mm12)) (.mem (aaxOp 9)) (.int64 0x1b))),
   .instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm6)) (.mem (aaxOp 10)))),
   .instr (.avx .W64 .W128 (.vmovdqu (.avx (.xmm .mm13)) (.mem (aaxOp 11)))),
   .instr (.avx .W64 .W256 (.vmovups (.avx (.ymm .mm7)) (.mem (aaxOp 12)))),
   .instr (.avx .W64 .W256 (.vmovdqu (.avx (.ymm .mm14)) (.mem (aaxOp 13)))),
   .instr (.avx .W64 .W128 (.vmovups (.mem (aaxOp 14)) (.avx (.xmm .mm8)))),
   .instr (.avx .W64 .W128 (.vmovdqu (.mem (aaxOp 15)) (.avx (.xmm .mm0)))),
   .instr (.avx .W64 .W128 (.vpaddd (.avx (.xmm .mm1)) (.avx (.xmm .mm9)) (.mem (aaxOp 16)))),
   .instr (.avx .W64 .W256 (.vpaddd (.avx (.ymm .mm2)) (.avx (.ymm .mm3)) (.mem (aaxOp 17)))),
   .instr (.regular .W64 .W64 (.mulx (.low .r8 .W64) (.low .r9 .W64) (.mem (aaxOp 18)))),
   .instr (.regular .W64 .W32 (.mulx (.low .rax .W32) (.low .rsi .W32) (.mem (aaxOp 19))))]

theorem addrAnyXProg_classified : allInstrs addrAnyXB addrAnyXProg = true := by decide +kernel

theorem addrAnyXProg_progIn : ProgIn S_extX addrAnyXProg :=
  progIn_extX_of_addrAnyX addrAnyXProg_classified

/-- Neighbouring forms the classifier rejects. -/
theorem addrAnyXB_rejects :
    [Instr.avx .W64 .W256 (.vmovups (.mem (aaxOp 0)) (.avx (.ymm .mm1))),
     .avx .W64 .W256 (.vmovdqu (.mem (aaxOp 2)) (.avx (.ymm .mm1))),
     .avx .W32 .W128 (.movups (.avx (.xmm .mm1)) (.mem ⟨some (.reg .rsi), none, .int64 0⟩)),
     .avx .W32 .W128 (.vmovdqu (.avx (.xmm .mm1)) (.mem (aaxOp 1))),
     .avx .W64 .W128 (.vmovaps (.avx (.xmm .mm1)) (.mem (aaxOp 0))),
     .avx .W64 .W128 (.vmovdqa (.mem (aaxOp 1)) (.avx (.xmm .mm1))),
     .regular .W32 .W64 (.mulx (.low .r8 .W64) (.low .r9 .W64) (.mem (aaxOp 3))),
     .regular .W64 .W16 (.mulx (.low .r8 .W16) (.low .r9 .W16) (.mem (aaxOp 1)))].all
      (fun i => !addrAnyXB i) = true := by
  decide +kernel

end KrakenRefinement.Ext
