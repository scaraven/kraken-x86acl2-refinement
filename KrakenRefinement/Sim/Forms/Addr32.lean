import KrakenRefinement.Sim.Forms.Addr32.Lea
import KrakenRefinement.Sim.Forms.Addr32.Load
import KrakenRefinement.Sim.Forms.Addr32.Store
import KrakenRefinement.Sim.Forms.Addr32.MovMI
import KrakenRefinement.Sim.Forms.Addr32.Movzx
import KrakenRefinement.Sim.Forms.Addr32.Alu8
import KrakenRefinement.Sim.Forms.Addr32.Xor
import KrakenRefinement.Sim.Forms.Addr32.RegAW

/-!
# Stage E5 (`Addr32`): the batch `S_addr32` (EXTEND-ABC §3.4, B-3)

The disjunction of the address-size-32 forms (the `67` prefix, `Instr.regular .W32 ..`, a
base register and an optional index register) and `instrSim_addr32`, the one-step simulation for
all of them, assembled with `instrSim_or`. The batch enters `S_ext` through `S_B`
(`KR/Ext/Set.lean`).

`lea` (`Lea64A`, `Lea32A`), loads (`MovLoad64A`, `MovLoad32A`, `Movzx8MA`, `Movzx16MA`), stores
(`MovStore64A` .. `MovStore8A`), immediate stores (`MovMI64A` .. `MovMI8A`), and `xor`/`cmp` with a
memory operand (`XorMI8A`, `CmpMI8A`, `XorRM64A`, `XorMR64A`): the 22 B-3 predicates of
EXTEND-ABC §1.4, with base+disp and base+index merged into one predicate per form. Then the
`…AW` register variants of §1.4 (`Movzx8RAW`, `Movzx8HAW`, `Movzx16RAW`, `Addr32/RegAW.lean`):
the only register-only predicates that fixed `aw = .W64`.
-/

namespace KrakenRefinement.Sim.Addr32

/-- The instructions of batch E5. -/
def S_addr32 (i : Instr) : Prop :=
  Lea64A i ∨ Lea32A i ∨ MovLoad64A i ∨ MovLoad32A i ∨ MovStore64A i ∨ MovStore32A i ∨
  MovStore16A i ∨ MovStore8A i ∨ MovMI64A i ∨ MovMI32A i ∨ MovMI16A i ∨ MovMI8A i ∨ Movzx8MA i ∨
  Movzx16MA i ∨ XorMI8A i ∨ CmpMI8A i ∨ XorRM64A i ∨ XorMR64A i ∨ Movzx8RAW i ∨ Movzx8HAW i ∨
  Movzx16RAW i

theorem instrSim_addr32 : InstrSimFor Enc.enc S_addr32 :=
  instrSim_or instrSim_lea64A <|
  instrSim_or instrSim_lea32A <|
  instrSim_or instrSim_movLoad64A <|
  instrSim_or instrSim_movLoad32A <|
  instrSim_or instrSim_movStore64A <|
  instrSim_or instrSim_movStore32A <|
  instrSim_or instrSim_movStore16A <|
  instrSim_or instrSim_movStore8A <|
  instrSim_or instrSim_movMI64A <|
  instrSim_or instrSim_movMI32A <|
  instrSim_or instrSim_movMI16A <|
  instrSim_or instrSim_movMI8A <|
  instrSim_or instrSim_movzx8MA <|
  instrSim_or instrSim_movzx16MA <|
  instrSim_or instrSim_xorMI8A <|
  instrSim_or instrSim_cmpMI8A <|
  instrSim_or instrSim_xorRM64A <|
  instrSim_or instrSim_xorMR64A <|
  instrSim_or instrSim_movzx8RAW <|
  instrSim_or instrSim_movzx8HAW <|
  instrSim_movzx16RAW

end KrakenRefinement.Sim.Addr32
