/-!
# NOP padding sequences (DESIGN §4.3)

Kraken's `nop n` and `.nopalign a pad` carry no bytes of their own. Their bytes are whatever
padding the assembler emits, and LLVM MC and GNU as emit different sequences, so the sequence is
a hint (`NopStyle`). Both assemblers fill `n` bytes with as many maximal NOPs as fit, followed
by one shorter NOP for the remainder (measured: `.nops n` and `.p2align` padding after an
instruction, n = 1..63, LLVM 23.1.1 MC via rustc 1.99.1 and GNU as 2.42; `test/genc/`).

Bound: this holds for GNU as only up to n = 87 (seven 11-byte NOPs and a remainder). From 88
bytes on, GNU as 2.42 starts the padding with a jump over it (`eb rel8`, from about 130 bytes
`e9 rel32`), then NOPs, so `nops .gnu n` does not reproduce GNU's bytes for `nop n` with
n ≥ 88 or for an alignment padding of 88 bytes or more. LLVM MC keeps plain NOPs (measured up to
191 bytes). The leanXMSS corpus pads at most 15 bytes (`.p2align 4`).
-/

namespace KrakenRefinement.Enc

/-- Which assembler's NOP sequence fills padding. -/
inductive NopStyle
  /-- LLVM MC (x86-64 default CPU): maximal NOP of 10 bytes. -/
  | llvm
  /-- GNU as: maximal NOP of 11 bytes (`66 66 2e 0f 1f 84 00 00 00 00 00`). -/
  | gnu
  deriving Repr, DecidableEq, Inhabited

/-- The recommended single NOP of length `n`, 1 ≤ n ≤ 11 (Intel SDM Vol. 2B, Table 4-12, plus
the `66 2e` and `66 66 2e` prefixed 10- and 11-byte forms both assemblers use). -/
def nop1 : Nat → List UInt8
  | 1 => [0x90]
  | 2 => [0x66, 0x90]
  | 3 => [0x0f, 0x1f, 0x00]
  | 4 => [0x0f, 0x1f, 0x40, 0x00]
  | 5 => [0x0f, 0x1f, 0x44, 0x00, 0x00]
  | 6 => [0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00]
  | 7 => [0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00]
  | 8 => [0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  | 9 => [0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  | 10 => [0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  | 11 => [0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  | _ => []

/-- Length of the longest NOP a style uses. -/
def NopStyle.maxLen : NopStyle → Nat
  | .llvm => 10
  | .gnu => 11

/-- `n` bytes of NOP padding: `n / m` maximal NOPs, then one NOP of `n % m` bytes. -/
def nops (s : NopStyle) (n : Nat) : List UInt8 :=
  (List.replicate (n / s.maxLen) (nop1 s.maxLen)).flatten ++ nop1 (n % s.maxLen)

theorem length_nop1 {n : Nat} (h : n ≤ 11) : (nop1 n).length = n := by
  match n, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => rfl

theorem NopStyle.maxLen_le (s : NopStyle) : s.maxLen ≤ 11 := by cases s <;> decide

theorem NopStyle.maxLen_pos (s : NopStyle) : 0 < s.maxLen := by cases s <;> decide

/-- Padding has exactly the requested length. -/
theorem length_nops (s : NopStyle) (n : Nat) : (nops s n).length = n := by
  have hm := length_nop1 s.maxLen_le
  have hr := length_nop1 (Nat.le_trans (Nat.le_of_lt (Nat.mod_lt n s.maxLen_pos)) s.maxLen_le)
  simp only [nops, List.length_append, List.length_flatten, List.map_replicate, hm,
    List.sum_replicate_nat, hr]
  exact Nat.div_add_mod' n s.maxLen

end KrakenRefinement.Enc
