import Kraken.X64.Semantics

/-!
Stage U2: memory-operand alignment of the stage-U2 operations in Kraken, for `align_hw.c` to
compare with the CPU. The manual semantics intercepts register forms only, so these memory forms
are outside the manual semantics and outside the proved set; the run checks Kraken alone. For
each form and each offset of the address from a 64-byte boundary it prints `form offset fault`
or `form offset ok`, where `fault` means Kraken's step ends in `gp_unaligned` (#GP).
Run: `timeout 600 lake env lean test/hw/u2/align/AlignKraken.lean`.
-/

open Kraken (Labels)

def base : Nat := 0x10000
def offs : List Nat := [0, 1, 4, 8, 12, 15, 16, 24, 32, 48, 63]

def m : AddrExpr := ⟨some (.reg .rdi), none, .int64 0⟩

def forms : List (String × Instr) :=
  let a := m
  let x1 : AvxRegOrMem .W128 := .avx (.xmm .mm1)
  [("pshufb", .avx .W64 .W128 (.pshufb x1 (.mem a))),
   ("palignr", .avx .W64 .W128 (.palignr x1 (.mem a) (.int64 3))),
   ("pblendw", .avx .W64 .W128 (.pblendw x1 (.mem a) (.int64 5))),
   ("sha256rnds2", .avx .W64 .W128 (.sha256rnds2 x1 (.mem a))),
   ("sha256msg1", .avx .W64 .W128 (.sha256msg1 x1 (.mem a))),
   ("sha256msg2", .avx .W64 .W128 (.sha256msg2 x1 (.mem a))),
   ("vmovdqa32-load-x", .avx .W64 .W128 (.vmovdqa32 x1 (.mem a))),
   ("vmovdqa32-load-y", .avx .W64 .W256 (.vmovdqa32 (.avx (.ymm .mm1)) (.mem a))),
   ("vmovdqa32-load-z", .avx .W64 .W512 (.vmovdqa32 (.avx (.zmm .mm1)) (.mem a))),
   ("vmovdqa32-store-x", .avx .W64 .W128 (.vmovdqa32 (.mem a) x1)),
   ("vmovdqa32-store-y", .avx .W64 .W256 (.vmovdqa32 (.mem a) (.avx (.ymm .mm1)))),
   ("vmovdqa32-store-z", .avx .W64 .W512 (.vmovdqa32 (.mem a) (.avx (.zmm .mm1)))),
   ("vmovdqu32-load-z", .avx .W64 .W512 (.vmovdqu32 (.avx (.zmm .mm1)) (.mem a))),
   ("vmovdqu32-store-z", .avx .W64 .W512 (.vmovdqu32 (.mem a) (.avx (.zmm .mm1))))]

partial def outcome : Effects → String
  | .done _ => "ok"
  | .require_read_access _ k => outcome (k ())
  | .require_write_access _ k => outcome (k ())
  | .require_exec_access _ k => outcome (k ())
  | .gp_unaligned .. => "fault"
  | _ => "other"

#eval show IO Unit from do
  letI : Labels := ⟨fun _ => some 0, fun _ => some 0⟩
  for (nm, i) in forms do
    for o in offs do
      let r : Reg64s := { rdi := UInt64.ofNat (base + o) }
      let mem : DataMem := (List.replicate 256 (0 : UInt8)).At (BitVec.ofNat 64 base)
      let d : MachineData := { regs := r, dmem := mem }
      let e := i.interp d ⟨0, 8⟩ (fun d' => .done ⟨d', 8⟩) (fun pc d' => .done ⟨d', pc⟩)
      IO.println s!"{nm} {o} {outcome e}"
