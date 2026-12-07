import KrakenRefinement.Statement.Defs
import KrakenRefinement.Encoder.Core

/-!
# The concrete encoder as an `Encoder` (DESIGN §2.1, §4.3)

`Enc.enc` instantiates the statement's abstract `Encoder` with the computable encoder of
`Encoder/Core.lean`. Its hint type is `Enc.Hint`. Evidence that it reproduces real machine code:
`test/encoder-vs-elf/` (leanXMSS ELF, directive by directive) and `test/genc/` (gate G-enc).
-/

namespace KrakenRefinement.Enc

/-- The concrete encoder. -/
def enc : Encoder where
  Hint := Hint
  encode L c i := encode L c.addr c.size c.hint i

/-- The encoder only returns bytes of the layout size: `EncCtx.size` is a check. -/
theorem enc_length {L : Labels} {c : EncCtx enc.Hint} {i : Instr} {bs : List UInt8}
    (h : enc.encode L c i = some bs) : bs.length = c.size := by
  simp only [enc, encode] at h
  split at h
  · split at h
    · exact (Option.some.inj h) ▸ ‹_›
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- The size never selects the bytes: two sizes give the same bytes or one gives none. -/
theorem enc_size_independent {L : Labels} {a : Int64} {h : Hint} {i : Instr} {n m : Nat}
    {bs bs' : List UInt8} (hn : encode L a n h i = some bs) (hm : encode L a m h i = some bs') :
    bs = bs' := by
  simp only [encode] at hn hm
  split at hn <;> split at hm <;> simp_all

end KrakenRefinement.Enc
