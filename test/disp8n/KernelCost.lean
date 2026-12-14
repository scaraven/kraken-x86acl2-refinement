/-
Kernel cost of `decide +kernel` image checks over EVEX memory operands, before and after the
disp8*N candidates (`Enc.disp8N`, 256 candidates). Not built by `lake build`. Each theorem is
timed on its own by `test/disp8n/kernel_cost.sh` (wall time of `lake env lean` on a file with the
header and that theorem, minus the header alone). `t1` is the computation the base 36d7519 did for
the old witness bytes: `{disp32}` has the single candidate the base encoder had for these forms.
-/
import KrakenRefinement.Manual.WitnessDisp8N
open KrakenRefinement KrakenRefinement.Sim KrakenRefinement.Programs KrakenRefinement.Ext
open KrakenRefinement.Manual
namespace CostProbe
def hLong : Enc.encX.Hint := (({ disp := .long } : Enc.Hint), ({} : Enc.VexHint))
def prog (d : Int) : Program :=
  [.instr (.avx .W64 .W128
     (.vmovdqu32 (.avx (.xmm .mm17)) (.mem ⟨some (.reg .rsi), none, .int64 (Int64.ofInt d)⟩))),
   .instr (.avx .W64 .W128
     (.vmovdqa32 (.mem ⟨some (.reg .rsi), none, .int64 (Int64.ofInt d)⟩) (.avx (.xmm .mm1)))),
   .instr (.regular .W64 .W64 .ret)]
def hShort : Enc.encX.Hint := (({ disp := .short } : Enc.Hint), ({} : Enc.VexHint))
def img (d : Int) (m : List Nat) : Image :=
  ⟨0x401000, prog d,
    [[0x62, 0xE1, 0x7E, 0x08, 0x6F] ++ m, [0x62, 0xF1, 0x7D, 0x08, 0x7F] ++ m, [0xC3]], []⟩
def chk (h : Enc.encX.Hint) (f : Image) : Bool :=
  checkFromX f.labels h (.ofNat f.base) f.exeProg f.bytes
-- (1) base computation: the base witness's disp32 bytes under {disp32} (= base's only candidate)
theorem t1 : chk hLong (img 0 [0x8E, 0, 0, 0, 0]) = true := by decide +kernel
-- (2) HEAD witness: default hint, mod 00
theorem t2 : chk hintX0 (img 0 [0x0E]) = true := by decide +kernel
-- (3) worst case under default: 0x1001, not a multiple of 16: 256 disp8N candidates fail first
theorem t3 : chk hintX0 (img 0x1001 [0x8E, 0x01, 0x10, 0, 0]) = true := by decide +kernel
-- (4) same operand under {disp32}
theorem t4 : chk hLong (img 0x1001 [0x8E, 0x01, 0x10, 0, 0]) = true := by decide +kernel
-- (5) last disp8N candidate: 16*127
theorem t5 : chk hintX0 (img 2032 [0x4E, 0x7F]) = true := by decide +kernel
-- (6) first disp8N candidate: 16*(-128)
theorem t6 : chk hintX0 (img (-2048) [0x4E, 0x80]) = true := by decide +kernel
-- (7) {disp8} on a non-multiple of N: disp8*N fails for all 256 bytes, then disp32
theorem t7 : chk hShort (img 8 [0x8E, 0x08, 0, 0, 0]) = true := by decide +kernel
end CostProbe
