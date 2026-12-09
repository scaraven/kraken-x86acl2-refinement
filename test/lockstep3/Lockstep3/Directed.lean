import Lockstep3.Forms

/-!
# Directed operands per flag class (DESIGN §5.3 coverage cells, Stage D item 2 (iii))

The random generator of `Forms.lean` leaves most (form × flag class) cells below the §5.3
target, because random operands rarely give zero, overflowing or sign-changing results. This
generator aims every instance of a program at one target class `(CF, ZF, SF, OF)`:

* flag readers (`jcc`, `cmovcc`, `setcc`) do not change flags, so the start state's flags are
  set to the target and the instances are those of `Forms.instance1`;
* flag writers get operand values chosen by a search against `flagsOf`, a small estimate of the
  flags each mnemonic computes. The program is still only instances of the form; the values are
  put into the start state (unused registers, distinct heap or stack slots) or into immediates.
  The generator tracks the values instances write, so a later instance that must read a written
  register or slot is solved with that value fixed. The start flags are the target too, so an
  instance that keeps an input flag (`inc`'s CF, `rol`'s SF and ZF, a zero shift count) sees it.

`flagsOf` only steers the generator. A wrong estimate makes a step land in another class; the
class reported is the one x86isa computes (`Core.flagClass`), and every step goes through the
same three-way check as random runs. A flag the architecture leaves undefined is `none` in
`flagsOf`: it matches any target, and the model's choice source decides it.
-/

open Lean KrakenRefinement KrakenRefinement.Check Lockstep3 Lockstep3.Forms

namespace Lockstep3.Directed

/-- Target class: CF, ZF, SF, OF. -/
abbrev Cls := Bool × Bool × Bool × Bool

def Cls.ofNat (i : Nat) : Cls := (i % 2 == 1, i / 2 % 2 == 1, i / 4 % 2 == 1, i / 8 % 2 == 1)

def Cls.name (t : Cls) : String :=
  s!"C{t.1.toNat}Z{t.2.1.toNat}S{t.2.2.1.toNat}O{t.2.2.2.toNat}"

def readers : List String := ["jcc", "cmovcc", "setcc"]

def bitAt (v i : Nat) : Bool := v / 2 ^ i % 2 == 1
def msb (w v : Nat) : Bool := bitAt v (w - 1)
def toInt (w v : Nat) : Int := if msb w v then (v : Int) - 2 ^ w else v

/-- Estimated flags (CF, ZF, SF, OF; `none` = undefined) and result of `mn` at width `w` on
destination value `a`, source value `b`, shift count `cnt`, with input flags `fin`. -/
def flagsOf (mn : String) (w a b cnt : Nat) (fin : Cls) :
    (Option Bool × Option Bool × Option Bool × Option Bool) × Nat :=
  let M := 2 ^ w
  let zs (r : Nat) := (some (r == 0), some (msb w r))
  let keep := ((some fin.1, some fin.2.1, some fin.2.2.1, some fin.2.2.2), a)
  let mask := if w == 64 then 64 else 32
  match mn with
  | "add" => let r := (a + b) % M
    let (z, s) := zs r
    ((some (a + b ≥ M), z, s, some (msb w a == msb w b && msb w r != msb w a)), r)
  | "sub" | "cmp" => let r := (a + M - b) % M
    let (z, s) := zs r
    ((some (a < b), z, s, some (msb w a != msb w b && msb w r != msb w a)), r)
  | "and" | "test" => let r := a &&& b
    let (z, s) := zs r
    ((some false, z, s, some false), r)
  | "or" => let r := a ||| b
    let (z, s) := zs r
    ((some false, z, s, some false), r)
  | "xor" => let r := a ^^^ b
    let (z, s) := zs r
    ((some false, z, s, some false), r)
  | "inc" => let r := (a + 1) % M
    let (z, s) := zs r
    ((some fin.1, z, s, some (a + 1 == 2 ^ (w - 1))), r)
  | "imul" =>
    let p := toInt w a * toInt w b
    let r := (p % (M : Int)).toNat
    let ovf := !(-(2 ^ (w - 1) : Int) ≤ p && p < 2 ^ (w - 1))
    ((some ovf, none, none, some ovf), r)
  | "shl" => let m := cnt % mask
    if m == 0 then keep else
    let r := (a <<< m) % M
    let c := if m ≤ w then some (bitAt a (w - m)) else none
    let (z, s) := zs r
    ((c, z, s, if m == 1 then c.map (msb w r != ·) else none), r)
  | "shr" => let m := cnt % mask
    if m == 0 then keep else
    let r := a >>> m
    let c := if m ≤ w then some (bitAt a (m - 1)) else none
    let (z, s) := zs r
    ((c, z, s, if m == 1 then some (msb w a) else none), r)
  | "rol" => let m := cnt % mask
    if m == 0 then keep else
    let k := m % w
    let r := ((a <<< k) ||| (a >>> (w - k))) % M
    let c := bitAt r 0
    ((some c, some fin.2.1, some fin.2.2.1, if m == 1 then some (msb w r != c) else none), r)
  | "shrd" => let m := cnt % mask
    if m == 0 then keep else
    let r := ((a >>> m) ||| (b <<< (w - m))) % M
    let (z, s) := zs r
    ((some (bitAt a (m - 1)), z, s, if m == 1 then some (msb w r != msb w a) else none), r)
  | _ => ((none, none, none, none), a)

def hitsCls (f : Option Bool × Option Bool × Option Bool × Option Bool) (t : Cls) : Bool :=
  let ok (x : Option Bool) (y : Bool) := x.all (· == y)
  ok f.1 t.1 && ok f.2.1 t.2.1 && ok f.2.2.1 t.2.2.1 && ok f.2.2.2 t.2.2.2

def writes (mn : String) : Bool := !(mn == "cmp" || mn == "test")

/-- Values for the cells the default search misses (pass 3, `ext` mode): powers of two tied to
the shift count `m` (a zero `shl` result with CF set needs `a = k·2^(w-m)`; a zero `shrd`
result with CF set needs `a ∈ [2^(m-1), 2^m)` and `b ≡ 0 mod 2^m`), and values within `2^31`
of `2^(w-1)` or of `2^w`, which with a negative 32-bit immediate give CF and OF together. -/
def special (w m : Nat) : List Nat :=
  let M := 2 ^ w
  [0, 2 ^ ((w - m) % w), 2 ^ ((m + w - 1) % w), 2 ^ (m % w), (3 * 2 ^ ((w - m) % w)) % M,
   2 ^ (w - 1), 2 ^ (w - 1) - 1, M - 1]

/-- The extended value choice of `ext` mode (shift count `m`): the five cases of `pickVal`
and four more aimed at `special` and at the windows near `2^(w-1)` and `2^w`. -/
def pickValX (w m : Nat) : Rng Nat := do
  let M := 2 ^ w
  let win := 2 ^ (min 31 (w - 1))
  match ← below 9 with
  | 0 => pure ((← pickL edge) % M)
  | 1 => pure (← bits w)
  | 2 => pure (← below 64)
  | 3 => pure (← bits ((← below w) + 1))
  | 4 => pure ((2 ^ (w - 1) + (← below 64) + M - 32) % M)
  | 5 => pickL (special w m)
  | 6 => pure ((2 ^ (w - 1) + M - win + (← below (2 * win))) % M)
  | 7 => pure (M - 1 - (← below win))
  | _ => pure (((2 * (← below 4) + 1) <<< (← below w)) % M)

/-- An edge-biased value of width `w`; `ext = some m` selects `pickValX w m`. With `ext = none`
the random stream is that of passes 1 and 2. -/
def pickVal (w : Nat) (ext : Option Nat := none) : Rng Nat := do
  if let some m := ext then return ← pickValX w m
  let M := 2 ^ w
  match ← below 5 with
  | 0 => pure ((← pickL edge) % M)
  | 1 => pure (← bits w)
  | 2 => pure (← below 64)
  | 3 => pure (← bits ((← below w) + 1))
  | _ => pure ((2 ^ (w - 1) + (← below 64) + M - 32) % M)

/-- A value related to `x` (so that zero, equal, complementary and carrying results are found). -/
def relVal (w x : Nat) (ext : Option Nat := none) : Rng Nat := do
  let M := 2 ^ w
  match ← below 7 with
  | 0 => pure x
  | 1 => pure ((M - x) % M)
  | 2 => pure (M - 1 - x)
  | 3 => pure ((x + 1) % M)
  | 4 => pure ((x + M - 1) % M)
  | 5 => pure ((M - 1 - x + (← below 4)) % M)
  | _ => pickVal w ext

/-- An operand slot: a value already fixed (a written register or slot, or a register read
before) or a free one, and whether it is an immediate of `immBits` bits sign-extended. -/
structure Slot where
  fixed : Option Nat := none
  immBits : Option Nat := none

def immOk (w : Nat) (s : Slot) (v : Nat) : Bool :=
  match s.immBits with
  | none => true
  -- `$0` is another census key (`imm:0`), so the immediate is never 0
  | some k => let i := toInt w v; v != 0 && -(2 ^ (k - 1) : Int) ≤ i && i < 2 ^ (k - 1)

/-- Search values for the destination `sa` and source `sb` hitting `t`; `none` if no try does. -/
def solve (mn : String) (w cnt : Nat) (sa sb : Slot) (t : Cls) (tries : Nat := 400)
    (ext : Option Nat := none) : Rng (Option (Nat × Nat)) := do
  for _ in List.range tries do
    let aFirst ← coin
    let (a, b) ← if aFirst then do
        let a ← match sa.fixed with | some v => pure v | none => pickVal w ext
        let b ← match sb.fixed with | some v => pure v | none => relVal w a ext
        pure (a, b)
      else do
        let b ← match sb.fixed with | some v => pure v | none => pickVal w ext
        let a ← match sa.fixed with | some v => pure v | none => relVal w b ext
        pure (a, b)
    if !(immOk w sb b) then continue
    if hitsCls (flagsOf mn w a b cnt t).1 t then return some (a, b)
  return none

/-- Generator state: known values of 64-bit registers and of 8-byte-aligned memory slots
(address → value of `w/8` bytes, little-endian), start-state assignments, free registers. -/
structure G where
  lines : Array String := #[]
  regs : Std.HashMap String Nat := {}
  mem : Std.HashMap Nat Nat := {}
  needs : Needs := {}
  free : List String
  hits : Nat := 0
  solved : Nat := 0

def lowBits (w v : Nat) : Nat := v % 2 ^ w

/-- Choose a register for an operand: an unused one if any, else any free one (value fixed). -/
def pickReg (g : G) (avoid : List String) : Rng String := do
  let cand := g.free.filter (!avoid.contains ·)
  let unused := cand.filter (!g.regs.contains ·)
  if unused.isEmpty then pickL cand else pickL unused

/-- The read value of a slot, if known. -/
def readReg (g : G) (r : String) (w : Nat) : Option Nat := (g.regs.get? r).map (lowBits w)

/-- Bind register `r`'s start value so that its low `w` bits are `v` (if not yet bound). -/
def bindReg (g : G) (r : String) (w v : Nat) : Rng G := do
  if g.regs.contains r then return g
  let hi ← bits (64 - w)
  let full := if w == 64 then v else hi * 2 ^ w + v
  pure { g with regs := g.regs.insert r full,
                needs := { g.needs with regVals := g.needs.regVals ++ [(r, full)] } }

/-- Write the result `r` of width `w` to register `x` (x86 rules for 32- and 8-bit writes). -/
def writeReg (g : G) (x : String) (w r : Nat) : G :=
  let old := g.regs.getD x 0
  let v := if w == 64 then r else if w == 32 then r else old - old % 2 ^ w + r
  { g with regs := g.regs.insert x v }

/-- Memory operand of instance `i`: text, address. Slots are 32 bytes apart (base forms) so
instances do not overlap; `m[reg+0]` forms share one address (its value is then fixed). -/
def memD (kind : String) (base idx : String) (idxVal : Nat) (useRsp : Bool) (i : Nat) :
    String × Nat :=
  let b := if useRsp then "rsp" else base
  let b0 := if useRsp then rsp0 else heap + 0x800
  let disp : Int := (if useRsp then -0x500 else -0x400) + 32 * i + 8
  let hasIdx := (kind.splitOn "idx").length > 1
  let addr (d : Int) := (((b0 : Int) + d + (if hasIdx then idxVal else 0)).toNat)
  if kind == "m[reg+int]" then (s!"{disp}(%{b})", addr disp)
  else if kind == "m[reg+0]" then (s!"(%{b})", addr 0)
  else if kind == "m[reg+idx*1+int]" then (s!"{disp}(%{b},%{idx},1)", addr disp)
  else if kind == "m[reg+idx*1+0]" then (s!"(%{b},%{idx},1)", addr 0)
  else (s!"?{kind}", 0)

def isReg (k : String) : Bool := k == "r64" || k == "r32" || k == "r16" || k == "r8"

/-- One directed instance of a flag-writing form. Returns the new state. -/
def instanceD (key : String) (i : Nat) (t : Cls) (cnt : Nat) (idxVal : Nat) (g : G)
    (ext : Bool := false) : Rng G := do
  let parts := key.splitOn " "
  let mn := parts.headD ""
  let w := ((parts.getD 2 "w64").drop 1).toString.toNat!
  let ops := (parts.getD 3 "").splitOn "," |>.filter (· ≠ "")
  let base := g.needs.base.getD "rbx"
  let idx := g.needs.idx.getD "rsi"
  let useRsp ← do pure ((← below 3) == 0)
  -- operand 0 (destination) and 1 (source, if any)
  let k0 := ops.getD 0 ""
  let k1 := ops.getD 1 ""
  let r0 ← pickReg g []
  let r1 ← pickReg g [r0]
  let (m0txt, m0addr) := memD k0 base idx idxVal useRsp i
  let (m1txt, m1addr) := memD k1 base idx idxVal useRsp i
  let memVal (a : Nat) : Option Nat := (g.mem.get? a).map (lowBits w)
  let slot (k : String) (r : String) (ma : Nat) : Slot :=
    if isReg k then { fixed := readReg g r w }
    else if k.startsWith "m[" then { fixed := memVal ma }
    else if k == "imm:int" then { immBits := some (if w == 8 then 8 else 32) }
    else {}
  let sa := slot k0 r0 m0addr
  let sb := slot k1 r1 m1addr
  -- shift counts: `cl` is fixed per program, `imm8:1` is 1, `imm8:int` is chosen here
  let cnt ← if k1 == "imm8:1" then pure 1
    else if k1 == "imm8:int" then do pure (2 + (← below (w - 2)))
    else pure cnt
  let res ← if ext then solve mn w cnt sa sb t 4000 (some (cnt % (if w == 64 then 64 else 32)))
    else solve mn w cnt sa sb t
  let (a, b, hit) ← match res with
    | some (a, b) => pure (a, b, true)
    | none => do
      let a ← match sa.fixed with | some v => pure v | none => pickVal w
      let b ← match sb.fixed with | some v => pure v | none => pickVal w
      let small ← below 64
      let b := if immOk w sb b then b else small + 1
      pure (a, b, false)
  -- bind operand values in the start state and write the operand text
  let mut g := { g with solved := g.solved + 1, hits := g.hits + (if hit then 1 else 0) }
  let bindOp (g : G) (k r : String) (ma v : Nat) : Rng G := do
    if isReg k then bindReg g r w v
    else if k.startsWith "m[" then
      if g.mem.contains ma then pure g
      else pure { g with mem := g.mem.insert ma v,
                         needs := { g.needs with memVals := g.needs.memVals ++ [(ma, le (w / 8) v)] } }
    else pure g
  g ← bindOp g k0 r0 m0addr a
  g ← bindOp g k1 r1 m1addr b
  let txt (k r mt : String) (v : Nat) : String :=
    if isReg k then s!"%{regAt w r}"
    else if k.startsWith "m[" then mt
    else if k == "imm:int" then s!"${toInt w v}"
    else if k == "imm8:1" then "$1"
    else if k == "imm8:int" then s!"${cnt}"
    else if k == "cl" then "%cl"
    else s!"?{k}"
  let t0 := txt k0 r0 m0txt a
  let t1 := txt k1 r1 m1txt b
  let line :=
    if mn == "shrd" then s!"shrd{suffix w} %cl, {t1}, {t0}"
    else if ops.length == 1 then s!"{mn}{suffix w} {t0}"
    else s!"{mn}{suffix w} {t1}, {t0}"
  g := { g with lines := g.lines.push line }
  -- record the result
  if writes mn then
    let r := (flagsOf mn w a b cnt t).2
    if isReg k0 then g := writeReg g r0 w r
    else if k0.startsWith "m[" then g := { g with mem := g.mem.insert m0addr r }
  return g

/-- A directed program of `K` instances of `key` aimed at class `t`, its needs, and the number
of instances the search solved (out of the writer instances). `cnt0` (pass 4, `cl` forms only):
the count is 0 or 64, so every instance keeps the start flags, which are the target. -/
def genDirected (key : String) (K : Nat) (t : Cls) (ext : Bool := false) (cnt0 : Bool := false) :
    Rng (String × Needs × Nat × Nat) := do
  let parts := key.splitOn " "
  let mn := parts.headD ""
  let ops := (parts.getD 3 "").splitOn ","
  if readers.contains mn then
    let (src, needs) ← genProgram key K
    return (src, { needs with flags := some t }, K, K)
  -- rsp stays out (stack); rcx stays out of the destination/source choice for `cl` forms
  let mut free := r64s
  let mut needs : Needs := { flags := some t }
  let mut idxVal := 0
  if ops.any (·.startsWith "m[reg") then
    let b ← pickL free; free := free.erase b
    let x ← pickL free; free := free.erase x
    -- `(%rsp,idx,1)` must stay below the stack's end (rsp0 + 0x100) with its 8 bytes
    idxVal ← below 0xf0
    needs := { needs with base := some b, idx := some x, regVals := [(x, idxVal)] }
  let usesCl := ops.contains "cl"
  let mut cnt := 0
  if usesCl then
    free := free.erase "rcx"
    cnt ← if cnt0 then pickL [0, 64] else if ext then do
        -- `ext` mode also draws counts 0 and 64 (count 0 mod 64: flags kept)
        match ← below 4 with
        | 0 => pickL [0, 64]
        | 1 => pure 1
        | _ => pure (2 + (← below 62))
      else do if (← below 3) == 0 then pure 1 else pure (2 + (← below 62))
    needs := { needs with regVals := needs.regVals ++ [("rcx", cnt)] }
  let mut g : G := { needs, free }
  for i in List.range K do g ← instanceD key i t cnt idxVal g ext
  let body := "\n".intercalate (g.lines.toList.map ("  " ++ ·))
  pure (s!"start:\n{body}\nend:\n  nop\nF:\n  ret\n", g.needs, g.hits, g.solved)

/-- Classes the search reaches for `key` (on fresh operands), by sampling each target. -/
def reachable (key : String) : List Cls :=
  let mn := ((key.splitOn " ").headD "")
  if readers.contains mn then (List.range 16).map Cls.ofNat else
  (List.range 16).filterMap fun i =>
    let t := Cls.ofNat i
    let hit (j : Nat) : Bool :=
      let ((_, _, hits, _), _) := (genDirected key 3 t).run (mix (i.toUInt64 + 991 + 31 * j.toUInt64 + hash key))
      hits > 0
    if (List.range 4).any hit then some t else none

/-- Directed runs of one form: `perClass` start states per reachable class, each under every
choice source. Rows carry the target class and the search's hit count. -/
def runFormD (key : String) (perClass K : Nat) (seed0 : Nat) (choices : List String) (opts : Opts)
    (targets : Option (List Cls) := none) (cnt0 : Bool := false) : IO (Array Json) := do
  -- `targets` given: `ext` mode on exactly those classes (pass 3, short cells), own seed range
  let ext := targets.isSome
  let ts := targets.getD (reachable key)
  let mut out : Array Json := #[]
  for j in List.range (perClass * ts.length) do
    let t := ts[j % ts.length]!
    let seed : UInt64 := mix (seed0.toUInt64 * 1000003 + j.toUInt64 + (if ext then 5555 else 7777) + (hash key))
    let ((src, needs, hits, solved), _) := (genDirected key K t ext cnt0).run seed
    let tag0 (o : Json) : Json := o.setObjVal! "target" (toJson (Cls.name t)) |>.setObjVal! "solved" (toJson s!"{hits}/{solved}")
      |>.setObjVal! "directed" (toJson true)
    let tag1 (o : Json) : Json := if ext then (tag0 o).setObjVal! "ext" (toJson true) else tag0 o
    let tag (o : Json) : Json := if cnt0 then (tag1 o).setObjVal! "cnt0" (toJson true) else tag1 o
    let prog ← try Kraken.X64.Parser.parse src catch e =>
      out := out.push (tag (Json.mkObj [("form", key), ("seed", toString seed), ("error", s!"parse: {e}"), ("src", src)])); continue
    let hintF : Nat → Enc.Hint := fun _ => {}
    let got : Label → Option Int64 := fun _ => some (Int64.ofNat gotAddr)
    match fixSizes prog codeStart hintF got (prog.toArray.map fun _ => 4) with
    | .error e => out := out.push (tag (Json.mkObj [("form", key), ("seed", toString seed), ("error", s!"layout: {e}"), ("src", src)]))
    | .ok sizes =>
      match mkHost prog codeStart sizes got with
      | .error e => out := out.push (tag (Json.mkObj [("form", key), ("seed", toString seed), ("error", s!"host: {e}")]))
      | .ok h =>
        let r ← @runWith h key hintF needs seed choices opts
        out := out ++ (r.map fun j => tag (j.setObjVal! "src" (toJson src)))
  return out

end Lockstep3.Directed
