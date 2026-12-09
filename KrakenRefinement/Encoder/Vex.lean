import KrakenRefinement.Encoder.Core

/-!
# The extended encoder: legacy SSE and VEX (EXTEND-ABC §2.4, §4.4, decision D-N (a))

`encodeX` is `encode` (`Encoder/Core.lean`, unchanged) on every instruction outside `isVexB`,
and adds encodings for the instructions `encode` rejects that the extension plans to cover:
* legacy SSE (A-SSE, §1.3), xmm only: `movups` (`0f 10`/`0f 11`), `movaps` (`0f 28`/`0f 29`),
  `movdqu` (`f3 0f 6f`/`f3 0f 7f`), `movdqa` (`66 0f 6f`/`66 0f 7f`), `paddd` (`66 0f fe`),
  `pshufd` (`66 0f 70 ib`);
* VEX (C, §1.5), xmm and ymm: `vmovups` (`VEX.0f 10`/`11`), `vmovdqu` (`VEX.f3.0f 6f`/`7f`),
  `vpaddd` (`VEX.66.0f fe`, first source in `VEX.vvvv`), `vzeroupper` (`VEX.128.0f 77`), and
  `mulx` (`VEX.LZ.f2.0f38.W0/W1 f6`, the high half in ModRM.reg, the low half in `VEX.vvvv`);
* stage S1: `vmovaps` (`VEX.0f 28`/`29`), `vmovdqa` (`VEX.66.0f 6f`/`7f`), `rorx`
  (`VEX.LZ.f2.0f3a f0 ib`) and `shlx`/`shrx`/`sarx` (`VEX.LZ.{66,f2,f3}.0f38 f7`).

Every other `.avx` operation, any zmm operand and any register numbered 16 or more (EVEX only)
give `none`. The ymm stores are encoded even though the plan excludes them from the proved set
(issue I-7, §3.5): the encoder covers forms, the instruction-set predicate decides what is proved.

`HintX = Hint × VexHint`. The first component is the scalar hint, also used here for the
displacement size (`disp`) and the register-register direction (`swap`: the store opcode
`11`/`29`/`7f` instead of the load opcode `10`/`28`/`6f`; for a register-register `vpaddd`, the
two sources exchanged, which is the same sum). `VexHint.vex3` forces the three-byte
`c4` prefix where the two-byte `c5` would do; assemblers pick `c5` when they can. The bytes are
checked against GNU as and LLVM MC by gate G-enc (`test/genc/`, mode `x`); like `encode`, this
encoder is not trusted (DESIGN §4.3).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
namespace KrakenRefinement.Enc

/-! ## Hints -/

/-- Chooses between the two- and three-byte VEX prefixes. -/
structure VexHint where
  /-- Use `c4` even where `c5` can encode the instruction. -/
  vex3 : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- The hint of the extended encoder. -/
abbrev HintX := Hint × VexHint

/-! ## The instructions this file encodes -/

/-- The instructions `encodeX` handles itself: every `.avx` instruction and the VEX-encoded
general-purpose operations `mulx`, `rorx`, `shlx`, `shrx`, `sarx`. On all others it is
`encode`. -/
def isVexB : Instr → Bool
  | .avx .. => true
  | .regular _ _ (.mulx ..) => true
  | .regular _ _ (.rorx ..) | .regular _ _ (.shlx ..) | .regular _ _ (.shrx ..)
  | .regular _ _ (.sarx ..) => true
  | _ => false

/-! ## Vector registers -/

/-- Hardware number of a vector register. -/
def mmNum : RegMm → Nat
  | .mm0 => 0 | .mm1 => 1 | .mm2 => 2 | .mm3 => 3 | .mm4 => 4 | .mm5 => 5 | .mm6 => 6
  | .mm7 => 7 | .mm8 => 8 | .mm9 => 9 | .mm10 => 10 | .mm11 => 11 | .mm12 => 12
  | .mm13 => 13 | .mm14 => 14 | .mm15 => 15 | .mm16 => 16 | .mm17 => 17 | .mm18 => 18
  | .mm19 => 19 | .mm20 => 20 | .mm21 => 21 | .mm22 => 22 | .mm23 => 23 | .mm24 => 24
  | .mm25 => 25 | .mm26 => 26 | .mm27 => 27 | .mm28 => 28 | .mm29 => 29 | .mm30 => 30
  | .mm31 => 31

/-- The number of an xmm or ymm register below 16; `none` for zmm and for 16-31. -/
def vecNum {w} : AvxReg w → Option Nat
  | .xmm r | .ymm r => if mmNum r < 16 then some (mmNum r) else none
  | .zmm _ => none

/-- A vector register as a ModRM `rm` operand. -/
def vecMod (n : Nat) : Mod :=
  { b := decide (8 ≤ n), body := fun reg => [[.lit (modrm 3 reg n)]] }

/-- A vector register or memory operand as a ModRM `rm` operand. -/
def vecRmMod {w} (aw : Width) (h : Hint) : AvxRegOrMem w → Option Mod
  | .avx r => do some (vecMod (← vecNum r))
  | .mem a => memMod aw h.disp a

/-! ## Legacy SSE -/

/-- Candidate forms of a legacy SSE instruction `pre 0f opc /r tail` (REX after `pre`, never
`REX.W`). -/
def sseForms (pre : List UInt8) (opc : UInt8) (reg : Nat) (m : Mod)
    (tails : List (List Piece) := [[]]) : Option (List (List Piece)) :=
  withModRM pre false { num := reg } m [0x0f, opc] tails

/-- A legacy SSE move between a register and a register or memory: `load` is the opcode with the
register as destination (`r, r/m`), `store` the one with the register as source (`r/m, r`). -/
def sseMove (pre : List UInt8) (load store : UInt8) (aw : Width) (h : Hint)
    (d s : AvxRegOrMem .W128) : Option (List (List Piece)) := do
  match d, s with
  | .avx a, .avx b =>
    if h.swap then sseForms pre store (← vecNum b) (vecMod (← vecNum a))
    else sseForms pre load (← vecNum a) (vecMod (← vecNum b))
  | .avx a, .mem m => sseForms pre load (← vecNum a) (← memMod aw h.disp m)
  | .mem m, .avx b => sseForms pre store (← vecNum b) (← memMod aw h.disp m)
  | .mem _, .mem _ => none

/-! ## VEX -/

/-- The VEX prefix: `c5 [R̄ v̄vvv L pp]` when allowed (map `0f`, no X, B or W, and not `vex3`),
otherwise `c4 [R̄ X̄ B̄ mmmmm] [W v̄vvv L pp]`. -/
def vexPrefix (vex3 : Bool) (r x b : Bool) (map : Nat) (w : Bool) (vvvv : Nat) (l : Bool)
    (pp : Nat) : List UInt8 :=
  let nb (c : Bool) (v : Nat) := if c then 0 else v
  let lpp := (if l then 4 else 0) + pp
  let vv := (15 - vvvv % 16) * 8
  if !vex3 && map == 1 && !x && !b && !w then
    [0xc5, UInt8.ofNat (nb r 0x80 + vv + lpp)]
  else
    [0xc4, UInt8.ofNat (nb r 0x80 + nb x 0x40 + nb b 0x20 + map),
      UInt8.ofNat ((if w then 0x80 else 0) + vv + lpp)]

/-- Candidate forms of `VEX opc /r tail`, with `reg` in ModRM.reg and `m` as `rm`. -/
def vexForms (vh : VexHint) (map : Nat) (w : Bool) (vvvv : Nat) (l : Bool) (pp : Nat)
    (opc : UInt8) (reg : Nat) (m : Mod) (tails : List (List Piece) := [[]]) :
    List (List Piece) :=
  let head := lits (m.addrPre ++ vexPrefix vh.vex3 (decide (8 ≤ reg)) m.x m.b map w vvvv l pp ++
    [opc])
  (m.body reg).flatMap fun body => tails.map fun t => head ++ body ++ t

/-- VEX.L for a vector width: 0 for xmm, 1 for ymm, none for zmm. -/
def vexL : AvxWidth → Option Bool
  | .W128 => some false
  | .W256 => some true
  | .W512 => none

/-- A VEX move between a register and a register or memory (`vmovups`, `vmovdqu`); `load` and
`store` as for `sseMove`. -/
def vexMove (pp : Nat) (load store : UInt8) {w} (aw : Width) (h : HintX) (d s : AvxRegOrMem w) :
    Option (List (List Piece)) := do
  let l ← vexL w
  match d, s with
  | .avx a, .avx b =>
    if h.1.swap then some (vexForms h.2 1 false 0 l pp store (← vecNum b) (vecMod (← vecNum a)))
    else some (vexForms h.2 1 false 0 l pp load (← vecNum a) (vecMod (← vecNum b)))
  | .avx a, .mem m =>
    some (vexForms h.2 1 false 0 l pp load (← vecNum a) (← memMod aw h.1.disp m))
  | .mem m, .avx b =>
    some (vexForms h.2 1 false 0 l pp store (← vecNum b) (← memMod aw h.1.disp m))
  | .mem _, .mem _ => none

/-- Candidate forms of the `.avx` operations this encoder covers. -/
def avxForms {w} (aw : Width) (h : HintX) : AvxOperation w → Option (List (List Piece))
  | .movups d s => match w with
    | .W128 => sseMove [] 0x10 0x11 aw h.1 d s
    | _ => none
  | .movaps d s => match w with
    | .W128 => sseMove [] 0x28 0x29 aw h.1 d s
    | _ => none
  | .movdqu d s => match w with
    | .W128 => sseMove [0xf3] 0x6f 0x7f aw h.1 d s
    | _ => none
  | .movdqa d s => match w with
    | .W128 => sseMove [0x66] 0x6f 0x7f aw h.1 d s
    | _ => none
  | .paddd d s => match w, d with
    | .W128, .avx a => do sseForms [0x66] 0xfe (← vecNum a) (← vecRmMod aw h.1 s)
    | _, _ => none
  | .pshufd d s i => match w, d with
    | .W128, .avx a => do sseForms [0x66] 0x70 (← vecNum a) (← vecRmMod aw h.1 s) [[imm8 i]]
    | _, _ => none
  | .vmovups d s => vexMove 0 0x10 0x11 aw h d s
  | .vmovdqu d s => vexMove 2 0x6f 0x7f aw h d s
  | .vpaddd d a b => match d, a, b with
    | .avx x, .avx y, .avx z => do
      -- `swap`: the two sources exchanged (LLVM MC does this to reach the `c5` prefix)
      let (v, r) := if h.1.swap then (z, y) else (y, z)
      some (vexForms h.2 1 false (← vecNum v) (← vexL w) 1 0xfe (← vecNum x)
        (vecMod (← vecNum r)))
    | .avx x, .avx y, .mem m => do
      some (vexForms h.2 1 false (← vecNum y) (← vexL w) 1 0xfe (← vecNum x)
        (← memMod aw h.1.disp m))
    | _, _, _ => none
  | .vzeroupper => some [lits (vexPrefix h.2.vex3 false false false 1 false 0 false 0 ++ [0x77])]
  -- `vmovaps` (`VEX.0f 28`/`29`), `vmovdqa` (`VEX.66.0f 6f`/`7f`): added by upstream Kraken after
  -- the fork (stage S1)
  | .vmovaps d s => vexMove 0 0x28 0x29 aw h d s
  | .vmovdqa d s => vexMove 1 0x6f 0x7f aw h d s
  -- not covered
  | .subps .. | .addps .. | .pshufb .. | .palignr .. | .pblendw ..
  | .vmovIn .. | .vmovOut .. | .vmovq .. | .sha256rnds2 .. | .sha256msg1 .. | .sha256msg2 ..
  | .vmovdqu32 .. | .vmovdqa32 .. | .vprord .. | .vpsrld .. | .vpternlogd .. => none

/-- Candidate forms of `mulx hi, lo, src` (Intel order): 32- and 64-bit only. At these widths
`regCode` and `rmMod` never set `needRex`/`noRex` (they concern 8-bit registers only), so VEX,
which has no REX byte, loses nothing. -/
def mulxForms {w} (aw : Width) (h : HintX) (hi lo : Reg w) (src : RegOrMem w) :
    Option (List (List Piece)) := do
  let W ← match w with | .W32 => some false | .W64 => some true | _ => none
  let m ← rmMod aw h.1 src
  some (vexForms h.2 2 W (regCode lo).num false 3 0xf6 (regCode hi).num m)

/-- Candidate forms of the BMI2 operations at 32 and 64 bits (stage S1): `rorx d, src, imm`
(`VEX.LZ.f2.0f3a.W0/W1 f0 /r ib`) and `shlx`/`shrx`/`sarx d, src, cnt`
(`VEX.LZ.{66,f2,f3}.0f38.W0/W1 f7 /r`, the count register in `VEX.vvvv`); `d` in ModRM.reg,
`src` as `rm`. As for `mulx`, `regCode` sets no REX constraint at these widths. -/
def bmi2Forms {w} (aw : Width) (h : HintX) : Operation w → Option (List (List Piece))
  | .rorx d src i => do
    let W ← match w with | .W32 => some false | .W64 => some true | _ => none
    some (vexForms h.2 3 W 0 false 3 0xf0 (regCode d).num (← rmMod aw h.1 src) [[imm8 i]])
  | .shlx d src c => shxForms 1 d src c
  | .shrx d src c => shxForms 3 d src c
  | .sarx d src c => shxForms 2 d src c
  | _ => none
where
  shxForms (pp : Nat) (d : Reg w) (src : RegOrMem w) (c : Reg w) :
      Option (List (List Piece)) := do
    let W ← match w with | .W32 => some false | .W64 => some true | _ => none
    some (vexForms h.2 2 W (regCode c).num false pp 0xf7 (regCode d).num (← rmMod aw h.1 src))

/-! ## The encoder -/

/-- Machine code of a VEX or SSE instruction at `addr`, before the size check. -/
def encodeAtVex (L : Labels) (addr : Int64) (h : HintX) : Instr → Option (List UInt8)
  | .avx aw _ op => avxForms aw h op >>= firstFit L addr
  | .regular aw _ (.mulx hi lo src) => mulxForms aw h hi lo src >>= firstFit L addr
  | .regular aw _ op@(.rorx ..) | .regular aw _ op@(.shlx ..) | .regular aw _ op@(.shrx ..)
  | .regular aw _ op@(.sarx ..) => bmi2Forms aw h op >>= firstFit L addr
  | _ => none

/-- Machine code of `i` at `addr` under the extended encoder, before the size check. -/
def encodeAtX (L : Labels) (addr : Int64) (h : HintX) (i : Instr) : Option (List UInt8) :=
  if isVexB i then encodeAtVex L addr h i else encodeAt L addr h.1 i

/-- The extended encoder: `encodeAtX`, then the length must equal the layout size `size`. -/
def encodeX (L : Labels) (addr : Int64) (size : Nat) (h : HintX) (i : Instr) :
    Option (List UInt8) :=
  match encodeAtX L addr h i with
  | some bs => if bs.length = size then some bs else none
  | none => none

/-- Outside `isVexB`, `encodeX` is `encode` with the scalar component of the hint. -/
theorem encodeX_of_not_isVexB {L : Labels} {addr : Int64} {size : Nat} {h : HintX} {i : Instr}
    (hi : isVexB i = false) : encodeX L addr size h i = encode L addr size h.1 i := by
  simp only [encodeX, encodeAtX, hi, Bool.false_eq_true, ite_false]; rfl

end KrakenRefinement.Enc
