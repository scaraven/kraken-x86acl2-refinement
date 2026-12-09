import KrakenRefinement.Encoder.Hints
import Kraken.X64.PrintATT

/-!
# G-enc rows for stage S3 (round 2): `bt`, `bts`, `btc` on a register base

The encoder gained a `btc` arm in S3 (`Enc.btcOp`, `0f bb /r` and `0f ba /7 ib`), and the S3
batch proves `bts`/`btc`, whose encoder paths the seeded generator draws only for `bt`/`bts`.
Fixed rows: each of `bt`, `bts`, `btc` at widths 64, 32 and 16, every base register, with every
offset register and with the immediates 0, 1, 7, 31, 63, 127, 255, -1, -128. Each line printed
is `text|bytes`: Kraken's AT&T text (`Kraken.X64.ATT.instr`) and `Enc.encodeAt`'s bytes at address
0 under the default hint. `bit_check.py` assembles the texts with GNU as and LLVM MC and compares.
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open KrakenRefinement.Enc

@[instance_reducible] private def L0 : Labels := ⟨fun _ => some 0, fun _ => some 0⟩

private def regs : List Reg64 :=
  [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

private def imms : List Int := [0, 1, 7, 31, 63, 127, 255, -1, -128]

private def opsAt (w : Width) (b : Reg w) (o : BitOffset w) : List (Operation w) :=
  [.bt b o, .bts b o, .btc (.reg b) (match o with
    | .reg r => .regOrMem (.reg r)
    | .imm e => .imm e)]

private def rowsAt (w : Width) : List Instr := Id.run do
  let mut out : Array Instr := #[]
  for b in regs do
    for r in regs do
      for op in opsAt w (.low b w) (.reg (.low r w)) do
        out := out.push (.regular .W64 w op)
    for v in imms do
      for op in opsAt w (.low b w) (.imm (.int64 (Int64.ofInt v))) do
        out := out.push (.regular .W64 w op)
  return out.toList

#eval do
  for i in rowsAt .W64 ++ rowsAt .W32 ++ rowsAt .W16 do
    let bs := (encodeAt L0 0 {} i).map hex |>.getD "none"
    IO.println s!"{Kraken.X64.ATT.instr i}|{bs}"
