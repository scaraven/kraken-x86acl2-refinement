import Lockstep3.Core
import NativeRustcX64AtAe85.Code.Common.Memcpy
import NativeRustcX64AtAe85.Code.Common.Memset
import NativeRustcX64AtAe85.Code.Xmss.XmssVerify
import NativeRustcX64AtAe85.Code.Common.KeccakF
import NativeRustcX64AtAe85.Code.Common.Update
import NativeRustcX64AtAe85.Code.Common.Finalize
import NativeRustcX64AtAe85.Code.Xmss.LayerRead
import NativeRustcX64AtAe85.Code.Xmss.WotsLeaf
import KrakenRefinement.Encoder.Hints
import HwVec.Emit

/-!
# leanXMSS functions through the three-way lockstep check (Stage D item 2 (i), (ii))

The eight programs are the vendored copies (`vendor/leanxmss`, the `LeanXmss` library: leanVM's
`RustcIngest` output at ae850bda), so this runs at the repository root
(`lake build Lockstep3 HwVec LeanXmss`, then `lake env lean test/lockstep3/RunXmss.lean`). The
`setup.sh` project, which elaborates them with leanVM's own `RustcIngest`, no longer builds next to
the vendored library (both provide the same module names). Environment: `L3_ELFJSON` (the
`llvm.json` of `test/encoder-vs-elf/run.sh`), `L3_LIST=1` (print the jobs), `L3_JOB=name:idx`,
`L3_NRANDOM`, `L3_MAXSTEPS`, `L3_OUT`, `L3_KMUT`; `HW_VEC_OUT=<file>` [`HW_STRIDE=k`] writes
hardware vectors (`test/hw`) from the trivial-source run instead of the three-source rows.

Layouts.
* `elf6` (part (i)): memcpy, memset, keccak_f, Hasher::update, Hasher::finalize and
  LayerSignature::read at their addresses in the LLVM-built ELF, one Kraken program. Each
  directive takes its ELF size (`.align` its padding); each instruction its first hint (in
  `hintsToTry .llvm` order) whose `Enc.encode` reproduces the ELF bytes. Labels the six functions
  use but do not define (panic entries, the other functions) are label directives at their ELF
  addresses; the round-constant table is a label and a 192-byte data directive at its ELF address;
  gaps are zero-filled data directives (never executed, not loaded into σ, which holds only the
  bytes R names).
* `shift8` (part (ii)): all eight functions, laid out by the encoder (fixed point), with
  xmss_verify placed 8 bytes after its ELF address (its empty first `.align` becomes 8 bytes) and
  one wots_leaf instruction before its empty last `.align` encoded with a 32-bit displacement
  (that `.align` becomes 13 bytes); every other item at its ELF address, moved up by multiples
  of 16 only if it would overlap the previous one (in the recorded run none moved:
  `results/layout.txt`). No `.align` is empty (`mkHost` refuses an instruction of size 0), so the
  program is Encodable (issue I-2 is about the ELF layout).
-/

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Lean KrakenRefinement KrakenRefinement.Check Lockstep3 NativeRustcX64AtAe85

namespace Lockstep3.Xmss

/-! ## ELF facts -/

structure Func where
  name : String
  start : Nat
  insns : Array (Nat × List UInt8)

def parseFunc (j : Json) : Except String Func := do
  let name ← (← j.getObjVal? "name").getStr?
  let start ← (← j.getObjVal? "start").getNat?
  let arr ← (← j.getObjVal? "insns").getArr?
  let insns ← arr.mapM fun x => do
    let a ← (← x.getArrVal? 0).getNat?
    let h ← (← x.getArrVal? 1).getStr?
    pure (a, ← Enc.parseHex h)
  pure { name, start, insns }

def parseMap (j : Json) : Except String (List (String × Nat)) := do
  (← j.getObj?).toList.mapM fun (k, v) => do pure (k, ← v.getNat?)

/-- A directive at its ELF address with its ELF bytes (`test/encoder-vs-elf/Check.lean`'s walk). -/
def place (f : Func) (p : Program) : Except String (List (Directive × Nat × List UInt8)) := do
  let mut cur := f.start
  let mut i := 0
  let mut out := #[]
  for d in p do
    match d with
    | .label _ => out := out.push (d, cur, [])
    | .instr (.regular _ _ (.nopalign a _)) =>
      let n := (a - cur % a) % a
      let mut got : List UInt8 := []
      while got.length < n do
        let some (_, bs) := f.insns[i]? | throw s!"{f.name}: out of ELF instructions in padding"
        got := got ++ bs
        i := i + 1
      if got.length != n then throw s!"{f.name}: padding at {cur} is not {n} bytes"
      out := out.push (d, cur, got)
      cur := cur + n
    | .instr _ =>
      let some (a, bs) := f.insns[i]? | throw s!"{f.name}: out of ELF instructions"
      if a != cur then throw s!"{f.name}: directive at {cur}, ELF instruction at {a}"
      out := out.push (d, cur, bs)
      cur := cur + bs.length
      i := i + 1
    | _ => throw s!"{f.name}: unexpected data directive"
  if i != f.insns.size then throw s!"{f.name}: {f.insns.size - i} ELF instructions left over"
  return out.toList

/-- Keccak-f[1600] round constants, little endian (the ELF's `.Lanon.…5` table). -/
def rc : List Nat :=
  [0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
   0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
   0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
   0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
   0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
   0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

def le (n v : Nat) : List UInt8 := (List.range n).map fun i => (v >>> (8 * i)).toUInt8

def rcBytes : List UInt8 := rc.flatMap (le 8)

def rcLabel : String := ".Lanon.d9de0f74e5092ce4fc2069d197adfd4c.5"

/-! ## Programs and layouts -/

def programs : List (String × Program) :=
  [("memcpy", Common.Memcpy.code), ("memset", Common.Memset.code), ("xmss_verify", Xmss.XmssVerify.code),
   ("keccak_f", Common.KeccakF.code), ("update", Common.Update.code), ("finalize", Common.Finalize.code),
   ("layer_read", Xmss.LayerRead.code), ("wots_leaf", Xmss.WotsLeaf.code)]

def entryOf (p : Program) : String := match p.head? with | some (.label l) => l | _ => ""

/-- A directive of a combined program, with its size, ELF bytes (if from the ELF) and hint. -/
structure Dir where
  d : Directive
  size : Nat
  elf : Option (List UInt8) := none
  hint : Enc.Hint := {}

instance : Inhabited Dir := ⟨{ d := .label "", size := 0 }⟩

/-- An item of a combined program at an address. -/
structure Item where
  name : String
  addr : Nat
  dirs : List Dir
  /-- Alignment of the item's start, and offset from it (`shift8` moves xmss_verify by 8). -/
  aligned16 : Bool := false
  shiftBy : Nat := 0

def Item.size (it : Item) : Nat := (it.dirs.map (·.size)).foldl (· + ·) 0

/-- Concatenate items in address order with zero-filled data directives in the gaps; also the
index of each item's first directive (items in address order). -/
def assembleIdx (items : List Item) : Except String (Array Dir × Nat × List (Item × Nat)) := do
  let items := items.toArray.qsort (fun a b => a.addr < b.addr) |>.toList
  let some first := items.head? | throw "no items"
  let mut cur := first.addr
  let mut out : Array Dir := #[]
  let mut idx : List (Item × Nat) := []
  for it in items do
    if it.addr < cur then throw s!"item {it.name} at {hex it.addr} overlaps the previous one (ends {hex cur})"
    if it.addr > cur then
      out := out.push { d := .byteArray ⟨(List.replicate (it.addr - cur) (0 : UInt8)).toArray⟩, size := it.addr - cur }
    idx := idx ++ [(it, out.size)]
    out := out ++ it.dirs.toArray
    cur := it.addr + it.size
  return (out, first.addr, idx)

def assemble (items : List Item) : Except String (Array Dir × Nat) := do
  let (out, start, _) ← assembleIdx items
  return (out, start)

structure Prepared where
  /-- name → (ELF address, placed directives with ELF bytes and hints) -/
  funcs : List (String × Nat × List Dir)
  /-- labels the programs use but do not define, at their ELF addresses -/
  ext : List (String × Nat)
  got : List (String × Nat)

def gotFn (got : List (String × Nat)) : Label → Option Int64 :=
  fun l => some (Int64.ofNat ((got.lookup l).getD 0))

/-- Place all eight functions on the ELF and choose each instruction's hint against the ELF
labels (as `test/encoder-vs-elf/Check.lean`). -/
def prepare (funcs : Array Func) (ext : List (String × Nat)) (got : List (String × Nat)) :
    Except String Prepared := do
  let mut placed : List (String × Nat × List (Directive × Nat × List UInt8)) := []
  let mut lbl : Std.HashMap String Nat := {}
  for (l, a) in ext do lbl := lbl.insert l a
  for (n, p) in programs do
    let some f := funcs.find? (·.name == entryOf p) | throw s!"no ELF symbol {entryOf p}"
    let pl ← place f p
    for (d, a, _) in pl do
      if let .label l := d then lbl := lbl.insert l a
    placed := placed ++ [(n, f.start, pl)]
  let L : Labels := ⟨fun l => Int64.ofNat (lbl.getD l 0), gotFn got⟩
  let mut out := []
  for (n, a0, pl) in placed do
    let mut ds := []
    for (d, a, bs) in pl do
      match d with
      | .instr i =>
        let h := (Enc.hintsToTry .llvm).find? (fun h => Enc.encode L (Int64.ofNat a) bs.length h i == some bs)
        match h with
        | some h => ds := ds ++ [{ d, size := bs.length, elf := some bs, hint := h : Dir }]
        | none =>
          if bs.isEmpty then ds := ds ++ [{ d, size := 0, elf := some bs : Dir }]   -- I-2: empty .align
          else throw s!"{n} at {hex a}: {Kraken.X64.ATT.directive d}: no hint reproduces the ELF bytes"
      | _ => ds := ds ++ [{ d, size := 0 : Dir }]
    out := out ++ [(n, a0, ds)]
  let defined := placed.flatMap fun (_, _, pl) => pl.filterMap fun (d, _, _) => match d with | .label l => some l | _ => none
  return { funcs := out, ext := ext.filter fun (l, _) => !defined.contains l, got }

def extItems (pr : Prepared) (defined : List String) (off : Nat → Nat) : List Item :=
  pr.ext.filterMap fun (l, a) =>
    if defined.contains l then none
    else if l == rcLabel then some { name := l, addr := a, dirs := [{ d := .label l, size := 0 }, { d := .byteArray ⟨rcBytes.toArray⟩, size := 192 }] }
    else some { name := l, addr := a + off a, dirs := [{ d := .label l, size := 0 }] }

/-- Part (i): the six Encodable functions at their ELF addresses, ELF sizes. -/
def elf6 (pr : Prepared) : Except String (Array Dir × Nat) := do
  let names := ["memcpy", "memset", "keccak_f", "update", "finalize", "layer_read"]
  let fs := pr.funcs.filter fun (n, _, _) => names.contains n
  let defined := fs.flatMap fun (_, _, ds) => ds.filterMap fun x => match x.d with | .label l => some l | _ => none
  -- the other two functions' entry labels stay at their ELF addresses as plain labels
  let items := fs.map (fun (n, a, ds) => ({ name := n, addr := a, dirs := ds } : Item)) ++ extItems pr defined (fun _ => 0) ++
    (pr.funcs.filter fun (n, _, _) => !names.contains n).filterMap fun (n, a, ds) =>
      match ds.head? with
      | some { d := .label l, .. } => some { name := n, addr := a, dirs := [{ d := .label l, size := 0 }] }
      | _ => none
  assemble items

/-- Part (ii): all eight functions, xmss_verify 8 bytes after its ELF address, one wots_leaf
instruction before the empty last `.align` with a 32-bit displacement; other items at their ELF
addresses, moved up by multiples of 16 only on overlap; sizes by the encoder (fixed point). Returns the layout and the changed
wots_leaf instruction's text. -/
def shift8 (pr : Prepared) : Except String (Array Dir × Nat × Array Nat × String) := do
  let defined := pr.funcs.flatMap fun (_, _, ds) => ds.filterMap fun x => match x.d with | .label l => some l | _ => none
  -- wots_leaf: the last instruction before its last (empty) `.align` whose disp32 form is longer
  let some (_, wa, wds) := pr.funcs.find? (·.1 == "wots_leaf") | throw "no wots_leaf"
  let some lastAlign := (List.range wds.length).reverse.find? fun k =>
      match wds[k]!.d with | .instr (.regular _ _ (.nopalign _ _)) => true | _ => false
    | throw "no align in wots_leaf"
  let L0 : Labels := ⟨fun _ => some 0, gotFn pr.got⟩
  let some kChange := (List.range lastAlign).reverse.find? fun k =>
      match wds[k]!.d with
      | .instr i@(.regular _ _ op) =>
        (match op with | .nopalign _ _ => false | .nop _ => false | _ => true) &&
        let h0 := wds[k]!.hint
        match Enc.encodeAt L0 0 { h0 with disp := Enc.Choice.long } i, Enc.encodeAt L0 0 h0 i with
        | some a, some b => a.length == b.length + 3
        | _, _ => false
      | _ => false
    | throw "no wots_leaf instruction with a longer disp32 form"
  let changed := Kraken.X64.ATT.directive wds[kChange]!.d
  let dk := wds[kChange]!
  let hk := dk.hint
  let wds' := wds.set kChange { dk with hint := { hk with disp := Enc.Choice.long } }
  let funcs := pr.funcs.map fun (n, a, ds) => if n == "wots_leaf" then (n, a, wds') else (n, a, ds)
  let _ := wa
  -- items with ELF addresses; offsets recomputed until stable
  let mkIt (n : String) (a : Nat) (ds : List Dir) : Item :=
    { name := n, addr := a, dirs := ds, aligned16 := true, shiftBy := if n == "xmss_verify" then 8 else 0 }
  let base : List Item := funcs.map (fun (n, a, ds) => mkIt n a ds) ++
    (extItems pr defined (fun _ => 0)).map fun it => if it.name == rcLabel then it else { it with aligned16 := true }
  let mut items := base
  let elfAddr (n : String) : Nat := (base.find? (·.name == n)).map (·.addr) |>.getD 0
  for _ in List.range 20 do
    let (dirs, start, idx) ← assembleIdx items
    let prog := dirs.toList.map (·.d)
    let hintF : Nat → Enc.Hint := fun k => (dirs[k]?.map (·.hint)).getD {}
    let init := dirs.map fun x => if x.size == 0 then (match x.d with | .instr _ => 1 | _ => 0) else x.size
    let sz ← fixSizes prog start hintF (gotFn pr.got) init
    -- each item at its ELF address (+ its shift) moved up by multiples of 16 past the previous
    -- item's end, with the encoder's sizes for this layout
    let mut prevEnd := 0
    let mut moved := false
    let mut placed : List Item := []
    for (old, k) in idx do
      let ds : List Dir := (old.dirs.zip (List.range old.dirs.length)).map fun ((x : Dir), j) => { x with size := sz[k + j]! }
      let it : Item := { old with dirs := ds }
      let mut a := elfAddr it.name + it.shiftBy
      if it.aligned16 then
        while a < prevEnd do a := a + 16
      else if a < prevEnd then throw s!"{it.name} overlaps the previous item"
      if a != old.addr || it.size != old.size then moved := true
      placed := placed ++ [{ it with addr := a }]
      prevEnd := a + it.size
    items := placed
    if !moved then
      let (dirs, start) ← assemble items
      let prog := dirs.toList.map (·.d)
      let hintF : Nat → Enc.Hint := fun k => (dirs[k]?.map (·.hint)).getD {}
      let sz ← fixSizes prog start hintF (gotFn pr.got) (dirs.map (·.size))
      if sz != dirs.map (·.size) then throw "shift8: sizes changed after placement"
      return (dirs, start, sz, changed)
  throw "shift8 layout did not converge"

/-! ## Start states (leanVM's preconditions, satisfiability round 2's argument choices) -/

def rsp0 : Nat := 0x7ffecafee1f8
def ra : Nat := 0x400800
def heap : Nat := 0x7ffe00001000

structure Spec where
  name : String
  func : String
  layout : String := "elf6"
  /-- stack bytes below rsp0 (leanVM's stack bound plus 128) and heap bytes -/
  stack : Nat
  heapLen : Nat
  gots : List String := []
  init : Bool → Rng ((Reg64s → Reg64s) × List (Nat × List UInt8)) := fun _ => pure (id, [])

def setR (l : List (Reg64 × Nat)) (rs : Reg64s) : Reg64s :=
  l.foldl (fun rs (r, v) => rs.set64 r (BitVec.ofNat 64 v)) rs

def pick (rand : Bool) (x lo hi : Nat) : Rng Nat :=
  if rand then do pure (lo + (← below (hi - lo + 1))) else pure x

def specs : List Spec := [
  { name := "memcpy", func := "memcpy", stack := 128, heapLen := 0x400, init := fun rand => do
      let n ← pick rand 21 0 96
      let dst := heap + (← pick rand 0 0 100); let src := heap + 0x200 + (← pick rand 1 0 100)
      pure (setR [(.rdi, dst), (.rsi, src), (.rdx, n)], []) },
  { name := "memset", func := "memset", stack := 128, heapLen := 0x400, init := fun rand => do
      let n ← pick rand 19 0 96
      let v ← if rand then bits 64 else pure 0x12a5
      pure (setR [(.rdi, heap + 3 + (← pick rand 0 0 100)), (.rsi, v), (.rdx, n)], []) },
  { name := "keccak_f", func := "keccak_f", stack := 288 + 128, heapLen := 0x100, init := fun _ => do
      pure (setR [(.rdi, heap)], []) },
  { name := "update", func := "update", stack := 400 + 128, heapLen := 0x600, gots := ["memcpy"], init := fun rand => do
      let pos ← pick rand 5 0 135
      let len ← pick rand 17 0 (135 - pos)
      pure (setR [(.rdi, heap), (.rsi, heap + 0x200 + (← pick rand 0 0 64)), (.rdx, len)], [(heap + 336, le 8 pos)]) },
  { name := "update_absorb", func := "update", stack := 400 + 128, heapLen := 0x600, gots := ["memcpy"], init := fun rand => do
      let pos ← pick rand 100 0 135
      let len ← pick rand 60 (136 - pos) (300 - pos)
      pure (setR [(.rdi, heap), (.rsi, heap + 0x200 + (← pick rand 0 0 64)), (.rdx, len)], [(heap + 336, le 8 pos)]) },
  { name := "finalize", func := "finalize", stack := 672 + 128, heapLen := 0x400, gots := ["memcpy", "memset"], init := fun rand => do
      let pos ← pick rand 77 0 135
      pure (setR [(.rdi, heap + 0x200), (.rsi, heap)], [(heap + 336, le 8 pos)]) },
  { name := "layer_read", func := "layer_read", stack := 1936 + 128, heapLen := 0xc00, gots := ["memcpy"], init := fun rand => do
      let r ← pick rand 4 0 100
      pure (setR [(.rdi, heap), (.rsi, heap + 0x500)], [(heap + 0x500, le 8 (heap + 0x600) ++ le 8 (1200 + r))]) },
  { name := "xmss_verify", func := "xmss_verify", layout := "shift8", stack := 7392 + 128, heapLen := 0xb00,
    gots := ["memcpy", "memset"], init := fun _ => do
      pure (setR [(.rdi, heap), (.rsi, heap + 0x40), (.rdx, heap + 0x100)], []) },
  { name := "wots_leaf", func := "wots_leaf", layout := "shift8", stack := 4032 + 128, heapLen := 0x800,
    gots := ["memcpy", "memset"], init := fun rand => do
      let layer ← pick rand 0 0 1
      let e ← pick rand 3 0 255
      pure (setR [(.rdi, heap), (.rsi, heap + 0x100), (.rdx, layer), (.rcx, e), (.r8, heap + 0x200), (.r9, 32)],
        [(rsp0 + 8, le 8 (heap + 0x300) ++ le 8 (heap + 0x400))]) }]

def putBytes (m : DataMem) (a : Nat) (bs : List UInt8) : DataMem :=
  (bs.zip (List.range bs.length)).foldl (fun m (b, i) => m.insert (BitVec.ofNat 64 (a + i)) b) m

/-- The start state: random (or patterned, for the base state) registers, flags, zmms, stack and
heap; `[rsp0] = ra`; the spec's arguments; round constants and GOT slots (holding the callees'
label addresses) in dmem. -/
def startState (sp : Spec) (rand : Bool) (lbl : String → Nat) (gotAddr : String → Nat) :
    Rng (MachineState × List (BitVec 64)) := do
  let mut regs : Reg64s := {}
  for r in allReg64 do
    let v ← if rand then bits 64 else pure (0x1111111111111111 * (1 + allReg64.idxOf r % 15))
    regs := regs.set64 r (BitVec.ofNat 64 v)
  regs := regs.set64 .rsp (BitVec.ofNat 64 rsp0)
  let (f, extra) ← sp.init rand
  regs := f regs
  let mut z : RegZmms := {}
  if rand then
    for i in List.range 32 do
      z := z.set512 (match i with
        | 0 => .mm0 | 1 => .mm1 | 2 => .mm2 | 3 => .mm3 | 4 => .mm4 | 5 => .mm5 | 6 => .mm6 | 7 => .mm7
        | 8 => .mm8 | 9 => .mm9 | 10 => .mm10 | 11 => .mm11 | 12 => .mm12 | 13 => .mm13 | 14 => .mm14
        | 15 => .mm15 | 16 => .mm16 | 17 => .mm17 | 18 => .mm18 | 19 => .mm19 | 20 => .mm20 | 21 => .mm21
        | 22 => .mm22 | 23 => .mm23 | 24 => .mm24 | 25 => .mm25 | 26 => .mm26 | 27 => .mm27 | 28 => .mm28
        | 29 => .mm29 | 30 => .mm30 | _ => .mm31) (BitVec.ofNat 512 (← bits 512))
  let fl ← (List.range 6).mapM fun _ => if rand then coin else pure false
  let status : StatusFlags := ⟨fl[0]!, fl[1]!, fl[2]!, fl[3]!, fl[4]!, fl[5]!⟩
  let stackLo := rsp0 - sp.stack
  let stackBytes ← if rand then bytes (sp.stack + 32) else pure ((List.range (sp.stack + 32)).map fun i => (i * 7 + 3).toUInt8)
  let heapBytes ← if rand then bytes sp.heapLen else pure ((List.range sp.heapLen).map fun i => (i * 13 + 5).toUInt8)
  let mut dm : DataMem := putBytes (putBytes ∅ stackLo stackBytes) heap heapBytes
  dm := putBytes dm rsp0 (le 8 ra)
  for (a, bs) in extra do dm := putBytes dm a bs
  let rcA := lbl rcLabel
  dm := putBytes dm rcA rcBytes
  for g in sp.gots do dm := putBytes dm (gotAddr g) (le 8 (lbl g))
  let L := ((List.range (sp.stack + 32)).map (stackLo + ·) ++ (List.range sp.heapLen).map (heap + ·) ++
    (List.range 192).map (rcA + ·) ++ sp.gots.flatMap (fun g => (List.range 8).map (gotAddr g + ·))).map (BitVec.ofNat 64)
  pure (⟨{ regs, zmms := z, status, df := false, dmem := dm }, Int64.ofNat (lbl sp.func)⟩, L)

/-! ## Jobs -/

def runJob [Host] (sp : Spec) (idx : Nat) (hintF : Nat → Enc.Hint) (got : List (String × Nat))
    (opts : Opts) (layoutInfo : Json) (choices : List String := ["trivial", "ones", "random"]) :
    IO (Array Json) := do
  let enc := encodableB Enc.enc hintF
  let code : List (BitVec 64 × UInt8) := codeList Enc.enc hintF
  let labels : Labels := inferInstance
  let lbl (l : String) : Nat :=
    -- function names of `specs` are program entry labels
    let l' := ((programs.find? (·.1 == l)).map (entryOf ·.2)).getD l
    (labels.label! l').toBitVec.toNat
  let gotAddr (g : String) : Nat := (got.lookup g).getD 0
  let seed : UInt64 := mix (1000003 * (hash sp.name) + idx.toUInt64)
  let ((s0, L), _) := (startState sp (idx != 0) lbl gotAddr).run seed
  let mut out := #[]
  for ch in choices do
    let t0 ← IO.monoMsNow
    let j ← runChoice ch seed fun c => lockstep sp.name hintF code L s0 c { opts with stopPcs := [ra] }
    let t1 ← IO.monoMsNow
    out := out.push (Json.mkObj [("spec", sp.name), ("layout", sp.layout), ("start_state", idx), ("seed", toString seed),
      ("choice", ch), ("encodable", enc), ("code_bytes", code.length), ("ms", t1 - t0), ("layout_info", layoutInfo), ("result", j)])
    IO.eprintln s!"{sp.name} {idx} {ch}: {(j.getObjValD "stop")} ({t1 - t0} ms)"
  return out

def parseKMut (s : String) : Option KMut := KMut.parse s

def xmssMain : IO Unit := do
  let some path ← IO.getEnv "L3_ELFJSON" | throw (IO.userError "L3_ELFJSON not set")
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let funcs ← IO.ofExcept ((← IO.ofExcept (j.getObjValAs? (Array Json) "funcs")).mapM parseFunc)
  let ext ← IO.ofExcept (parseMap (← IO.ofExcept (j.getObjVal? "labels")))
  let got ← IO.ofExcept (parseMap (← IO.ofExcept (j.getObjVal? "got")))
  let nRandom := ((← IO.getEnv "L3_NRANDOM").getD "3").toNat!
  if (← IO.getEnv "L3_LIST").isSome then
    for sp in specs do
      for i in List.range (nRandom + 1) do IO.println s!"JOB {sp.name} {i}"
    return
  let some job ← IO.getEnv "L3_JOB" | throw (IO.userError "L3_JOB not set")
  let (name, idx) := match job.splitOn ":" with | [n, i] => (n, i.toNat!) | _ => ("", 0)
  let some sp := specs.find? (·.name == name) | throw (IO.userError s!"unknown spec {name}")
  let maxSteps := ((← IO.getEnv "L3_MAXSTEPS").getD "200000").toNat!
  let kmutS ← IO.getEnv "L3_KMUT"
  let kmut := kmutS.bind parseKMut
  let pr ← IO.ofExcept (prepare funcs ext got)
  let (dirs, start, sizes, info) ← if sp.layout == "elf6" then do
      let (dirs, start) ← IO.ofExcept (elf6 pr)
      pure (dirs, start, dirs.map (·.size), Json.mkObj [("layout", "elf6"), ("start", hex start)])
    else do
      let (dirs, start, sz, changed) ← IO.ofExcept (shift8 pr)
      pure (dirs, start, sz, Json.mkObj [("layout", "shift8"), ("start", hex start), ("wots_leaf_disp32", changed)])
  let prog := dirs.toList.map (·.d)
  let hintF : Nat → Enc.Hint := fun k => (dirs[k]?.map (·.hint)).getD {}
  let h ← IO.ofExcept (mkHost prog start sizes (gotFn got))
  if (← IO.getEnv "L3_LAYOUT").isSome then
    -- the layout: each program's entry label at its address here and in the ELF, and the
    -- sizes of every `.align` (none is 0, or `mkHost` would have refused the program)
    let L := Kraken.Executable.labels ((mkLayout prog start sizes).apply prog) (gotFn got)
    for (n, p) in programs do
      let a := (L.label! (entryOf p)).toBitVec.toNat
      let e := ((funcs.find? (·.name == entryOf p)).map (·.start)).getD 0
      IO.println s!"{sp.layout} {n} {entryOf p} at {hex a} (ELF {hex e}, {if a ≥ e then "+" else "-"}{if a ≥ e then a - e else e - a})"
    let aligns := (dirs.toList.zip (List.range dirs.size)).filterMap fun (x, k) =>
      match x.d with | .instr (.regular _ _ (.nopalign _ _)) => some sizes[k]! | _ => none
    IO.println s!"{sp.layout} align sizes: {aligns}"
    return
  -- for elf6: Enc bytes = ELF bytes for every instruction (counted), labels = ELF symbols
  let elfCheck : Json := Id.run do
    let mut eq : Nat := 0; let mut ne : Nat := 0
    let mut addr := start
    for (x, k) in dirs.toList.zip (List.range dirs.size) do
      if let (.instr i, some bs) := (x.d, x.elf) then
        let L := Kraken.Executable.labels ((mkLayout prog start sizes).apply prog) (gotFn got)
        if Enc.encode L (Int64.ofNat addr) sizes[k]! x.hint i == some bs then eq := eq + 1 else ne := ne + 1
      addr := addr + sizes[k]!
    return Json.mkObj [("enc_equals_elf", eq), ("enc_differs_from_elf", ne)]
  let info := info.setObjVal! "elf_bytes" elfCheck
  let out := (← IO.getEnv "L3_OUT").getD s!"xmss.{name}.{idx}.jsonl"
  let hdl ← IO.FS.Handle.mk out .write
  -- HW_VEC_OUT (test/hw): write a hardware vector at every HW_STRIDE-th step, one choice source
  let rs ← match ← IO.getEnv "HW_VEC_OUT" with
    | none =>
      @runJob h sp idx hintF got { maxSteps, kmut, blockEval := kmut.isNone } info ["trivial", "ones", "random"]
    | some vf => do
      let stride := ((← IO.getEnv "HW_STRIDE").getD "1").toNat!
      let out ← IO.FS.Handle.mk vf .write
      let tags ← IO.mkRef (Json.mkObj [("suite", toJson "xmss"), ("spec", toJson sp.name),
        ("start_state", toJson idx)])
      let cx : HwVec.Ctx := { out, info := tags, step := ← IO.mkRef 0, stride, count := ← IO.mkRef 0 }
      @runJob h sp idx hintF got { maxSteps, blockEval := false, onStep := some (HwVec.hook cx) } info ["trivial"]
  let tagK (r : Json) : Json := match kmutS with | some m => r.setObjVal! "kmut" (toJson m) | none => r
  for r in rs do hdl.putStrLn (tagK r).compress

end Lockstep3.Xmss

#eval Lockstep3.Xmss.xmssMain
