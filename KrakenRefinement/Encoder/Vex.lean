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

/-! ## Stage U2: the operations with hand-written semantics

Register operands, as `Manual/Decode.lean` intercepts them, and (stage P3) the memory forms
`Manual/DecodeMem.lean` intercepts: the six legacy operations with an `m128` source (`sseRM`),
`vmovd`/`vmovq` from and to `m32`/`m64`, `vmovdqu32`/`vmovdqa32` from and to memory at every
width (`evexMemForms`), and (pass 3) `vprord`, `vpsrld` and `vpternlogd` with a memory last source
at every width, EVEX (`evexMemFormsI`); every other memory operand gives `none`:
* legacy SSE, xmm0-15: `pshufb` (`66 0f 38 00 /r`), `palignr` (`66 0f 3a 0f /r ib`), `pblendw`
  (`66 0f 3a 0e /r ib`), `sha256rnds2` (`0f 38 cb /r`), `sha256msg1`/`sha256msg2`
  (`0f 38 cc`/`cd /r`);
* VEX, xmm0-15: `vmovd`/`vmovq` from a 32/64-bit general register (`VEX.128.66.0f.W0/W1 6e /r`)
  and to one (`VEX.128.66.0f.W0/W1 7e /r`, the general register in ModRM.rm), `vmovq xmm, xmm`
  (`VEX.128.f3.0f 7e /r`, or `VEX.128.66.0f d6 /r` as the assemblers choose), `vpsrld` by an
  immediate, xmm/ymm (`VEX.128/256.66.0f 72 /2 ib`, the destination in `VEX.vvvv`);
* EVEX, no masking (`aaa = 0`, `z = 0`, `b = 0`), xmm/ymm/zmm 0-31: `vmovdqu32`
  (`EVEX.f3.0f.W0 6f`/`7f`), `vmovdqa32` (`EVEX.66.0f.W0 6f`/`7f`), `vprord`
  (`EVEX.66.0f.W0 72 /0 ib`), `vpsrld` zmm only (`EVEX.512.66.0f.W0 72 /2 ib`), `vpternlogd`
  (`EVEX.66.0f3a.W0 25 /r ib`, the first source in `EVEX.vvvv`).
The hint's `swap` picks the `7f` form of a register-register `vmovdqu32`/`vmovdqa32`. -/

/-- Hardware number of any vector register (0-31) of a given width. -/
def vecNum32 {w} : AvxReg w → Nat
  | .xmm r | .ymm r | .zmm r => mmNum r

/-- EVEX.L'L for a vector width. -/
def evexLL : AvxWidth → Nat
  | .W128 => 0 | .W256 => 1 | .W512 => 2

/-- `62 P0 P1 P2 opc modrm(3, reg, rm)`, W0, no masking: `map` 1 (`0f`) or 3 (`0f3a`). -/
def evexRR (map pp LL : Nat) (opc : UInt8) (reg rm vvvv : Nat) : List UInt8 :=
  let nb (c : Bool) (v : Nat) := if c then 0 else v
  [0x62,
    UInt8.ofNat (nb (reg / 8 % 2 == 1) 0x80 + nb (rm / 16 % 2 == 1) 0x40 +
      nb (rm / 8 % 2 == 1) 0x20 + nb (reg / 16 % 2 == 1) 0x10 + map),
    UInt8.ofNat ((15 - vvvv % 16) * 8 + 4 + pp),
    UInt8.ofNat (LL * 0x20 + nb (vvvv / 16 % 2 == 1) 8),
    opc, modrm 3 reg rm]

/-- Stage P3: `62 P0 P1 P2 opc` of an EVEX form with a memory operand, W0, `vvvv` = 1111b,
V̄' = 1, no masking or broadcast: `Enc.evexRR`'s head with EVEX.X̄ and EVEX.B̄ from the operand's
index and base (`x`, `b`). -/
def evexMemHead (map pp LL : Nat) (opc : UInt8) (reg : Nat) (x b : Bool) : List UInt8 :=
  let nb (c : Bool) (v : Nat) := if c then 0 else v
  [0x62,
    UInt8.ofNat (nb (reg / 8 % 2 == 1) 0x80 + nb x 0x40 + nb b 0x20 + nb (reg / 16 % 2 == 1) 0x10 +
      map),
    UInt8.ofNat (15 * 8 + 4 + pp), UInt8.ofNat (LL * 0x20 + 8), opc]

/-- The compressed displacement of EVEX (`disp8*N`, SDM Vol. 2A §2.7.5): with ModRM.mod = 01 the
displacement byte `c` stands for `N·c`. One candidate `(1, pieces)` per byte value
`c ∈ [-128, 127]`: a zero-length check that the displacement (at address size `aw`, as
`dispVal` takes it) is `N·c`, then the byte `c`. At most one candidate fits. -/
def disp8N (N : Nat) (aw : Width) (e : ConstExpr) : List (Nat × List Piece) :=
  (List.range 256).map fun (j : Nat) =>
    let c : Int := (j : Int) - 128
    (1, Piece.num e 0 (fun v => dispVal aw v == (N : Int) * c) :: lits (leBytes c 1))

/-- `dispCands` with the 8-bit form replaced by `disp8N`: no displacement (`mod = 00`, base not
`rbp`/`r13`, displacement 0), then `disp8*N`, then a 32-bit displacement. `.short` (`{disp8}`)
is `disp8*N`, then a 32-bit displacement when the value is not `N·c` with `c` a byte, which is
what GNU `as` and LLVM MC emit for `{disp8}` there; `.long` (`{disp32}`) is a 32-bit
displacement only. -/
def dispCandsN (N : Nat) (aw : Width) (h : Choice) (zeroOk : Bool) (e : ConstExpr) :
    List (Nat × List Piece) :=
  let d0 := (0, [Piece.num e 0 (dispVal aw · == 0)])
  let d32 := (2, [Piece.num e 4 (dispFits aw 32)])
  match h with
  | .auto => (if zeroOk then [d0] else []) ++ disp8N N aw e ++ [d32]
  | .short => disp8N N aw e ++ [d32]
  | .long => [d32]

/-- `memMod` for an EVEX instruction whose memory operand has `disp8*N` scale `N`: the same
operand bytes, except that after a base register the candidate displacements are `dispCandsN`
(no `rip` or base-less form has an 8-bit displacement). -/
def memModN (N : Nat) (aw : Width) (h : Choice) (a : AddrExpr) : Option Mod := do
  let addrPre ← match aw with
    | .W64 => some []
    | .W32 => some [0x67]
    | _ => none
  let idx ← match a.idx with
    | none => some none
    | some ⟨r, s⟩ => if r = .rsp then none else some (some (regNum r, scaleBits s))
  let x := match idx with | some (i, _) => decide (8 ≤ i) | none => false
  match a.base with
  | some .rip =>
    if idx.isSome || aw != .W64 then none else
    some { addrPre, body := fun reg => [.lit (modrm 0 reg 5) :: [.num a.disp 4 (inS 32)]] }
  | none =>
    let sib := match idx with
      | some (i, s) => UInt8.ofNat (s * 64 + (i % 8) * 8 + 5)
      | none => UInt8.ofNat (4 * 8 + 5)
    some { x, addrPre,
           body := fun reg => [[.lit (modrm 0 reg 4), .lit sib, .num a.disp 4 (dispFits aw 32)]] }
  | some (.reg b) =>
    let bn := regNum b
    let needSib := idx.isSome || bn % 8 == 4
    let sib : List Piece := if needSib then
        match idx with
        | some (i, s) => [.lit (UInt8.ofNat (s * 64 + (i % 8) * 8 + bn % 8))]
        | none => [.lit (UInt8.ofNat (4 * 8 + bn % 8))]
      else []
    let rm := if needSib then 4 else bn % 8
    some { x, b := decide (8 ≤ bn), addrPre,
           body := fun reg => (dispCandsN N aw h (bn % 8 != 5) a.disp).map fun (md, d) =>
             .lit (modrm md reg rm) :: sib ++ d }

/-- Stage P3: candidate forms of `EVEX opc /r` with `reg` in ModRM.reg and the memory operand
`m`. The callers pass `memModN w.bytes aw h.1.disp _` (`disp8*N` with `N` the access size in
bytes; the hint's `disp` chooses among no displacement, `disp8*N` and `disp32` as for `memMod`). -/
def evexMemForms (map pp LL : Nat) (opc : UInt8) (reg : Nat) (m : Mod) : List (List Piece) :=
  (m.body reg).map fun body => lits (m.addrPre ++ evexMemHead map pp LL opc reg m.x m.b) ++ body

/-- Stage P3, pass 3: `evexMemHead` with a register in `EVEX.V̄'vvvv` (`Enc.evexRR`'s P1 and P2
with `vvvv`). -/
def evexMemHeadV (map pp LL : Nat) (opc : UInt8) (reg vvvv : Nat) (x b : Bool) : List UInt8 :=
  let nb (c : Bool) (v : Nat) := if c then 0 else v
  [0x62,
    UInt8.ofNat (nb (reg / 8 % 2 == 1) 0x80 + nb x 0x40 + nb b 0x20 + nb (reg / 16 % 2 == 1) 0x10 +
      map),
    UInt8.ofNat ((15 - vvvv % 16) * 8 + 4 + pp), UInt8.ofNat (LL * 0x20 + nb (vvvv / 16 % 2 == 1) 8),
    opc]

/-- Stage P3, pass 3: candidate forms of `EVEX opc /r ib` with `reg` in ModRM.reg, `vvvv` in
`EVEX.V̄'vvvv`, the memory operand `m` and the immediate `i`; as for `evexMemForms`, the callers
pass `memModN w.bytes aw h.1.disp _`. -/
def evexMemFormsI (map pp LL : Nat) (opc : UInt8) (reg vvvv : Nat) (m : Mod) (i : ConstExpr) :
    List (List Piece) :=
  (m.body reg).map fun body =>
    lits (m.addrPre ++ evexMemHeadV map pp LL opc reg vvvv m.x m.b) ++ body ++ [imm8 i]

/-- A legacy SSE register-register form `pre [REX] 0f esc opc modrm tail`, xmm0-15. -/
def sseRR {w} (pre : List UInt8) (esc opc : UInt8) (d s : AvxRegOrMem w)
    (tails : List (List Piece) := [[]]) : Option (List (List Piece)) :=
  match w, d, s with
  | .W128, .avx a, .avx b => do
    withModRM pre false { num := ← vecNum a } (vecMod (← vecNum b)) [0x0f, esc, opc] tails
  | _, _, _ => none

/-- Stage P3: a legacy SSE form with a memory source, `pre [REX] 0f esc opc /r tail`
(xmm0-15 destination); on every other operand pair `sseRR`. -/
def sseRM {w} (aw : Width) (h : Hint) (pre : List UInt8) (esc opc : UInt8) (d s : AvxRegOrMem w)
    (tails : List (List Piece) := [[]]) : Option (List (List Piece)) :=
  match w, d, s with
  | .W128, .avx a, .mem m => do
    withModRM pre false { num := ← vecNum a } (← memMod aw h.disp m) [0x0f, esc, opc] tails
  | _, _, _ => sseRR pre esc opc d s tails

/-- Candidate forms of the stage-U2 operations (stage P3: and their memory forms). -/
def u2Forms {w} (aw : Width) (h : HintX) : AvxOperation w → Option (List (List Piece))
  | .pshufb d s => sseRM aw h.1 [0x66] 0x38 0x00 d s
  | .palignr d s i => sseRM aw h.1 [0x66] 0x3a 0x0f d s [[imm8 i]]
  | .pblendw d s i => sseRM aw h.1 [0x66] 0x3a 0x0e d s [[imm8 i]]
  | .sha256rnds2 d s => sseRM aw h.1 [] 0x38 0xcb d s
  | .sha256msg1 d s => sseRM aw h.1 [] 0x38 0xcc d s
  | .sha256msg2 d s => sseRM aw h.1 [] 0x38 0xcd d s
  | .vmovIn n d s => match w, n, s with
    | .W128, .W32, .reg r => do
      some (vexForms h.2 1 false 0 false 1 0x6e (← vecNum d) (regMod r))
    | .W128, .W64, .reg r => do
      some (vexForms h.2 1 true 0 false 1 0x6e (← vecNum d) (regMod r))
    -- stage P3: `vmovd xmm, m32` (`VEX.128.66.0f.W0 6e /r`); `vmovq xmm, m64` as the assemblers
    -- write it, `VEX.128.f3.0f 7e /r`
    | .W128, .W32, .mem m => do
      some (vexForms h.2 1 false 0 false 1 0x6e (← vecNum d) (← memMod aw h.1.disp m))
    | .W128, .W64, .mem m => do
      some (vexForms h.2 1 false 0 false 2 0x7e (← vecNum d) (← memMod aw h.1.disp m))
    | _, _, _ => none
  | .vmovOut n d s => match w, n, d with
    | .W128, .W32, .reg r => do
      some (vexForms h.2 1 false 0 false 1 0x7e (← vecNum s) (regMod r))
    | .W128, .W64, .reg r => do
      some (vexForms h.2 1 true 0 false 1 0x7e (← vecNum s) (regMod r))
    -- stage P3: `vmovd m32, xmm` (`VEX.128.66.0f.W0 7e /r`); `vmovq m64, xmm` as the assemblers
    -- write it, `VEX.128.66.0f d6 /r`
    | .W128, .W32, .mem m => do
      some (vexForms h.2 1 false 0 false 1 0x7e (← vecNum s) (← memMod aw h.1.disp m))
    | .W128, .W64, .mem m => do
      some (vexForms h.2 1 false 0 false 1 0xd6 (← vecNum s) (← memMod aw h.1.disp m))
    | _, _, _ => none
  | .vmovq d s => match w with
    | .W128 => do
      let a ← vecNum d
      let b ← vecNum s
      -- `f3 0f 7e` (destination in ModRM.reg) or `66 0f d6` (destination in ModRM.rm); the
      -- assemblers take `d6` when only it fits the two-byte prefix; `swap` picks the other one
      let d6 := (decide (8 ≤ b) && decide (a < 8) && !h.2.vex3) != h.1.swap
      if d6 then some (vexForms h.2 1 false 0 false 1 0xd6 b (vecMod a))
      else some (vexForms h.2 1 false 0 false 2 0x7e a (vecMod b))
    | _ => none
  | .vpsrld d s i => match w, d, s with
    | .W512, .avx a, .avx b =>
      some [lits (evexRR 1 1 2 0x72 2 (vecNum32 b) (vecNum32 a)) ++ [imm8 i]]
    | _, .avx a, .avx b => do
      some (vexForms h.2 1 false (← vecNum a) (← vexL w) 1 0x72 2 (vecMod (← vecNum b))
        [[imm8 i]])
    -- stage P3, pass 3: memory source, EVEX at every width (`EVEX.66.0f.W0 72 /2 ib`)
    | _, .avx a, .mem m => do
      some (evexMemFormsI 1 1 (evexLL w) 0x72 2 (vecNum32 a) (← memModN w.bytes aw h.1.disp m) i)
    | _, _, _ => none
  | .vmovdqu32 d s => evexMov 2 d s
  | .vmovdqa32 d s => evexMov 1 d s
  | .vprord d s i => match d, s with
    | .avx a, .avx b =>
      some [lits (evexRR 1 1 (evexLL w) 0x72 0 (vecNum32 b) (vecNum32 a)) ++ [imm8 i]]
    -- stage P3, pass 3: memory source (`EVEX.66.0f.W0 72 /0 ib`)
    | .avx a, .mem m => do
      some (evexMemFormsI 1 1 (evexLL w) 0x72 0 (vecNum32 a) (← memModN w.bytes aw h.1.disp m) i)
    | _, _ => none
  | .vpternlogd d b c i => match d, b, c with
    | .avx x, .avx y, .avx z =>
      some [lits (evexRR 3 1 (evexLL w) 0x25 (vecNum32 x) (vecNum32 z) (vecNum32 y)) ++ [imm8 i]]
    -- stage P3, pass 3: memory third source (`EVEX.66.0f3a.W0 25 /r ib`)
    | .avx x, .avx y, .mem m => do
      some (evexMemFormsI 3 1 (evexLL w) 0x25 (vecNum32 x) (vecNum32 y)
        (← memModN w.bytes aw h.1.disp m) i)
    | _, _, _ => none
  | _ => none
where
  /-- `vmovdqu32`/`vmovdqa32` register-register: `6f` (destination in ModRM.reg) or, with
  `swap`, `7f` (destination in ModRM.rm). -/
  evexMov (pp : Nat) (d s : AvxRegOrMem w) : Option (List (List Piece)) :=
    match d, s with
    | .avx a, .avx b =>
      if h.1.swap then some [lits (evexRR 1 pp (evexLL w) 0x7f (vecNum32 b) (vecNum32 a) 0)]
      else some [lits (evexRR 1 pp (evexLL w) 0x6f (vecNum32 a) (vecNum32 b) 0)]
    -- stage P3: the load (`6f`) and store (`7f`) forms (`evexMemForms`, `disp8*N` with N = the
    -- vector length in bytes)
    | .avx a, .mem m => do
      some (evexMemForms 1 pp (evexLL w) 0x6f (vecNum32 a) (← memModN w.bytes aw h.1.disp m))
    | .mem m, .avx b => do
      some (evexMemForms 1 pp (evexLL w) 0x7f (vecNum32 b) (← memModN w.bytes aw h.1.disp m))
    | _, _ => none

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
  -- stage U2 (hand-written semantics, `Manual/`): register forms only, `u2Forms`
  | op@(.pshufb ..) | op@(.palignr ..) | op@(.pblendw ..)
  | op@(.vmovIn ..) | op@(.vmovOut ..) | op@(.vmovq ..) | op@(.sha256rnds2 ..)
  | op@(.sha256msg1 ..) | op@(.sha256msg2 ..)
  | op@(.vmovdqu32 ..) | op@(.vmovdqa32 ..) | op@(.vprord ..) | op@(.vpsrld ..)
  | op@(.vpternlogd ..) => u2Forms aw h op
  -- not covered
  | .subps .. | .addps .. => none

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
