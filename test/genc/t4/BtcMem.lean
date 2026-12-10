import KrakenRefinement.Encoder.Hints
import Kraken.X64.PrintATT

/-!
# G-enc rows for stage T4 (round 3): `btc` with a memory destination

Stage T4 added the encoder arm `Enc.btcAnyOp` (`0f bb /r` and `0f ba /7 ib` with a memory
destination; the register destination still goes through S3's `Enc.btcOp`). Fixed rows: `btc` at
widths 64, 32 and 16, on the memory operands below (base only, every base register, a byte and a
dword displacement, an index with each scale, `rsp`/`rbp`/`r12`/`r13` bases, `rip`-relative, no
base, address size 32), with the offset registers `rax`, `rcx`, `r9`, `r15` and the immediates
0, 1, 7, 31, 63, 127, 255. Each line printed is `text|bytes` (Kraken's AT&T text and
`Enc.encodeAt`'s bytes at address 0, default hint). `btcm_check.py` assembles the texts with
GNU as and LLVM MC and compares.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open KrakenRefinement.Enc

@[instance_reducible] private def L0 : Labels := ⟨fun _ => some 0, fun _ => some 0⟩

private def bases : List Reg64 :=
  [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

private def mems : List AddrExpr :=
  (bases.map fun b => ⟨some (.reg b), none, .int64 0⟩) ++
  (bases.map fun b => ⟨some (.reg b), none, .int64 8⟩) ++
  (bases.map fun b => ⟨some (.reg b), none, .int64 (-0x12345)⟩) ++
  [⟨some (.reg .rsi), some ⟨.rcx, .W8⟩, .int64 4⟩, ⟨some (.reg .rdi), some ⟨.r8, .W16⟩, .int64 0⟩,
   ⟨some (.reg .r13), some ⟨.r15, .W32⟩, .int64 (-4)⟩, ⟨some (.reg .rbp), some ⟨.rax, .W64⟩, .int64 0⟩,
   ⟨some .rip, none, .int64 0x40⟩, ⟨none, some ⟨.rbx, .W32⟩, .int64 0x1000⟩,
   ⟨none, none, .int64 0x600000⟩]

private def offRegs : List Reg64 := [.rax, .rcx, .r9, .r15]
private def imms : List Int := [0, 1, 7, 31, 63, 127, 255]

private def rowsAt (aw w : Width) : List Instr := Id.run do
  let mut out : Array Instr := #[]
  for m in mems do
    for r in offRegs do
      out := out.push (.regular aw w (.btc (.mem m) (.regOrMem (.reg (.low r w)))))
    for v in imms do
      out := out.push (.regular aw w (.btc (.mem m) (.imm (.int64 (Int64.ofInt v)))))
  return out.toList

#eval do
  for aw in [Width.W64, .W32] do
    for i in rowsAt aw .W64 ++ rowsAt aw .W32 ++ rowsAt aw .W16 do
      let bs := (encodeAt L0 0 {} i).map hex |>.getD "none"
      IO.println s!"{Kraken.X64.ATT.instr i}|{bs}"
