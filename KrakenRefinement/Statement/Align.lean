import KrakenRefinement.Statement.Defs

/-!
# The bytes of `.align` padding (DESIGN §4.3; Kraken issue AeneasVerif/kraken#303)

Kraken's `Operation.nopalign (alignment : Nat) (pad : Option Nat)` is printed `.align a` or
`.align a, p` (fork `PrintATT.lean:133-134`): `pad` is the **fill byte**, not a max-skip bound.
Kraken's semantics steps over it as `next s` whatever `pad` is (fork `Semantics.lean:944`).

This file fixes the convention the verified encoder will follow, as a specification of what GNU
`as` 2.42 (binutils, x86-64, default tuning) emits in a code section after an instruction
(measured: `issues/3-nopalign-fill/gas-padding.sh`, checked against these definitions by
`issues/3-nopalign-fill/AlignGas.lean`):

* `pad = none` or `pad % 256 = 0x90`: multi-byte NOPs. Below 88 bytes, 11-byte NOPs followed by
  one shorter NOP (`nopFill`); from 88 bytes on, a `jmp` over the rest (`eb rel8` up to 129
  bytes, `e9 rel32` beyond), followed by NOPs.
* any other `pad`: the low byte of `pad`, repeated.

Only `pad ∈ {none, some 0x90}` is meant to enter a proved instruction set. Other fill bytes are
in general not NOPs and are executed by the CPU, while Kraken skips them, so step_sim fails for
them; this is shown for `pad = 0` (`00 00` is `add %al,(%rax)`; issue I-4,
`issues/3-nopalign-fill`). `NopAlignFill` names the excluded forms; it also excludes
`some p` with `p % 256 = 0x90, p ≠ 0x90`, whose padding is NOPs, to keep the set simple. No
statement uses `NopAlignFill` yet: the future instruction set (`formOf`/`SupportedTarget`,
DESIGN §3.8) is to exclude it; until then a chosen `S` must be disjoint from it.

Known deviation, left to the encoder's hints: after a data directive (not an instruction) GNU
`as` emits one `90` and then the NOP fill of the remaining bytes.
-/

namespace KrakenRefinement

/-! ## Specification -/

/-- Padding of `.align a` at address `addr`: the bytes up to the next multiple of `a`. GNU `as`
accepts only powers of two for `a` (x86 ELF); every in-scope form has one. -/
def alignGap (a : Nat) (addr : Int64) : Nat :=
  if a = 0 then 0 else (a - addr.toBitVec.toNat % a) % a

/-- GNU `as`'s x86-64 NOP of length `k`, for `1 ≤ k ≤ 11` (empty otherwise). -/
def nopOfLen : Nat → List UInt8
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

/-- `n` bytes of NOPs: `n / 11` 11-byte NOPs, then one NOP of `n % 11` bytes. -/
def nopFill (n : Nat) : List UInt8 :=
  (List.replicate (n / 11) (nopOfLen 11)).flatten ++ nopOfLen (n % 11)

/-- Little-endian bytes of a 32-bit value. -/
def le32 (v : Nat) : List UInt8 :=
  [v.toUInt8, (v / 2 ^ 8).toUInt8, (v / 2 ^ 16).toUInt8, (v / 2 ^ 24).toUInt8]

/-- NOP padding of `n` bytes: NOPs below 88 bytes, else a `jmp` over the rest of the padding. -/
def nopPad (n : Nat) : List UInt8 :=
  if n < 88 then nopFill n
  else if n ≤ 129 then 0xeb :: (n - 2).toUInt8 :: nopFill (n - 2)
  else 0xe9 :: le32 (n - 5) ++ nopFill (n - 5)

/-- The `n` padding bytes of `.align a, pad` (GNU `as` 2.42, after an instruction). -/
def alignPad (pad : Option Nat) (n : Nat) : List UInt8 :=
  match pad with
  | none => nopPad n
  | some p => if p % 256 = 0x90 then nopPad n else List.replicate n p.toUInt8

/-- The `.align` forms with an explicit fill other than 0x90, to be excluded from every proved
instruction set (issue I-4; not yet used by a statement). Their padding is not NOPs, except
for `p % 256 = 0x90` (e.g. 0x190, which GNU `as` truncates to 0x90), excluded all the same. -/
def NopAlignFill : Instr → Prop
  | .regular _ _ (.nopalign _ (some p)) => p ≠ 0x90
  | _ => False

/-! ## Load-bearing lemmas -/

theorem nopOfLen_length {k : Nat} (hk : k ≤ 11) (h0 : 0 < k) : (nopOfLen k).length = k := by
  match k, hk, h0 with
  | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _ | 9, _, _
  | 10, _, _ | 11, _, _ => rfl

theorem nopFill_length (n : Nat) : (nopFill n).length = n := by
  have h11 : (nopOfLen 11).length = 11 := rfl
  have hr : (nopOfLen (n % 11)).length = n % 11 := by
    rcases Nat.eq_zero_or_pos (n % 11) with h | h
    · rw [h]; rfl
    · exact nopOfLen_length (by omega) h
  have hs : ∀ k, (List.replicate k (11 : Nat)).sum = 11 * k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, List.sum_cons, ih]; omega
  simp only [nopFill, List.length_append, List.length_flatten, List.map_replicate, h11, hr, hs]
  omega

/-- The padding has exactly the requested length (needed for `Encodable`). -/
theorem alignPad_length (pad : Option Nat) (n : Nat) : (alignPad pad n).length = n := by
  have hn : (nopPad n).length = n := by
    unfold nopPad
    split
    · exact nopFill_length n
    · split
      · simp only [List.length_cons, nopFill_length]; omega
      · simp only [List.length_cons, List.length_append, le32, List.length_cons, List.length_nil,
          nopFill_length]
        omega
  unfold alignPad
  split
  · exact hn
  · split
    · exact hn
    · exact List.length_replicate

theorem alignGap_lt {a : Nat} (ha : 0 < a) (addr : Int64) : alignGap a addr < a := by
  unfold alignGap
  split
  · omega
  · exact Nat.mod_lt _ ha

end KrakenRefinement
