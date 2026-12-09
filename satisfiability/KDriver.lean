/-
Kraken side of the satisfiability harness.

Run inside a built copy of upstream Kraken (566929d1, nightly-2026-09-21):
  lake env lean --run KDriver.lean att   <prog> <out.s>
  lake env lean --run KDriver.lean serve <prog> <layout.txt>

`att` prints the program in AT&T syntax (Kraken's own `Kraken.X64.ATT` printer, one directive
per line), preceded by a marker label `__k_<i>:` before directive `i` and one after the last,
so the per-directive encoded sizes can be read back from the object file's symbol table.

`serve` builds the Layout given in <layout.txt> (start address and one size per directive
index, taken from GNU as), prints the initial state, then answers one request per line:
  STEP <json state>   ->  one `Executable.step` from that state, run under three `undefined`
                          oracles; prints the oracle-0 result and the fields on which the three
                          results differ (the wildcard mask).
The driver is stateless between requests: the orchestrator feeds back the state to continue from.
-/
import Kraken.X64.Examples.Memcpy
import Kraken.X64.Examples.CallConv.SysVInc
import Kraken.X64.Examples.CallConv.Win64Inc
import Kraken.X64.Examples.CallConv.Win64Spill
import Kraken.X64.PrintATT
import Kraken.X64.Parser
import Kraken.X64.Semantics
import Lean.Data.Json

open Kraken (Labels label? gotSlot? label! gotSlot!)
open Lean Kraken.X64.Parser

namespace KDriver

/-! ## Programs

`Examples.Memcpy.memcpy` and the three `CallConv` programs are imported (they are public).
The programs of `Kraken/X64/Examples/Examples.lean` are private to that module (it has no
`public section`), so their source text is copied here verbatim and elaborated by the same
`⸨prog| … ⸩` elaborator. -/

def swap : Program := ⸨prog|
  xor %rbx, %rax
  xor %rax, %rbx
  xor %rbx, %rax⸩

def p2 : Program := ⸨prog|
start:
  mov $1, %rax
  xor %rax, %rax
  jnz start
  mov $2, %rax⸩

def p2_jump : Program := ⸨prog|
  mov $2, %rax
loop:
  sub $1, %rax
  jnz loop
  mov $42, %rax⸩

def p3: Program := ⸨prog|
init:
  mov $2, %rdx             -- rdx: current result = 2
start:
  sub $0, %rbx             -- TEST: zf = (rbx == 0)
  jz _end                 -- end loop if rbx == 0
  mulx %rdx, %rdx, %rax    -- BODY: rdx := rdx * rdx
  sub $1, %rbx              -- rbx -= 1
  jmp start               -- go back to test & loop body
_end:
  nop⸩

def p5 := ⸨prog|start: mov $2, %rax
dec %rax
start2:
dec %rax⸩

def p6 := ⸨prog|push %rax
mov $0, %rax
pop %rax⸩

def p7 : Program := ⸨prog|
start:
  nop 5
  nop 3
end:
  movl size(%rip), %eax
  jmp done
size:
  .long end - start
done:
⸩

def move_2_regs_to_heap := ⸨prog|
    movq %rax, (%rdi)
    movq %rcx, 8(%rdi)
    movq (%rdi), %r12
    movq 8(%rdi), %r13
⸩

def sib_example := ⸨prog|
    movq $42, %rax
    movq %rax, (%rdi, %r15, 8)
    movq $0, %rax
    movq (%rdi, %r15, 8), %rax⸩

def alu_mem_example := ⸨prog|
    movq $42, %rax
    movq %rax, 136(%rdx)
    movq $100, %rcx
    addq 136(%rdx), %rcx⸩

def dynamic_stack_example := ⸨prog|
    movq $99, -8(%rsp)
    movq %rsp, %rbp
    leaq -1024(%rsp, %r9, 8), %rsp
    movq $42, %rax
    movq %rax, 16(%rsp, %r15, 8)
    movq $0, %rax
    movq 16(%rsp, %r15, 8), %rax
    movq %rbp, %rsp
    movq -8(%rsp), %rbx⸩

/-- A program of our own (not from Kraken) that exercises flags, carries, shifts with
undefined flags, `mul`, `setcc`/`cmovcc`, `rep movsb` and `push`/`pop`: the Kraken examples
above barely touch the status flags. -/
def flags_mix : Program := ⸨prog|
flags_mix:
  movq $-1, %rax
  addq $1, %rax
  adcq $0, %rbx
  sbbq %rcx, %rdx
  setc %r8b
  cmovzq %rbx, %r9
  shlq $3, %r10
  shrq $1, %r10
  sarq %cl, %r11
  rolq $7, %r12
  imulq %r13, %r14
  mulq %rsi
  bswapq %r15
  negq %rdi
  incl %ebp
  decw %bx
  andq $0x0f0f, %rax
  orq %rdx, %rcx
  xorq %rax, %rax
  testq %r9, %r9
  pushq %r10
  popq %r11
  leaq 16(%rsp), %rsi
  leaq -64(%rsp), %rdi
  movq $5, %rcx
  rep movsb
  ret⸩

/-! ## Initial states -/

/-- Little-endian bytes of `v`, `n` of them. -/
def le (n : Nat) (v : Nat) : List UInt8 := (List.range n).map fun i => (v >>> (8 * i)).toUInt8

/-- `bs` stored from address `a` on top of `m`. -/
def put (m : Mem 64) (a : Nat) (bs : List UInt8) : Mem 64 :=
  Mem.storeBytes m (BitVec.ofNat 64 a) bs

/-- The stack top used by every program: canonical, in the lower half, `≡ 8 (mod 16)` as at a
procedure entry (so `movaps` on `rsp - 24` in `Win64Spill` is aligned). -/
def rsp0 : Nat := 0x7ffecafee1f8
/-- The return address left at `[rsp0]`: canonical and outside the code. -/
def ra : Nat := 0x400800
/-- The stack mapping: 1088 bytes below `rsp0` and 64 above; `[rsp0]` holds `ra`. -/
def stackMem : Mem 64 :=
  put (put ∅ (rsp0 - 1088) ((List.range (1088 + 64)).map fun i => (i * 7 + 3).toUInt8)) rsp0
    (le 8 ra)

def baseRegs : Reg64s :=
  { rax := 0x1111111111111111, rbx := 0x2222222222222222, rcx := 0x3333333333333333,
    rdx := 0x4444444444444444, rsi := 0x5555555555555555, rdi := 0x6666666666666666,
    rsp := rsp0.toUInt64, rbp := 0x7777777777777777, r8 := 0x8888888888888888,
    r9 := 0x9999999999999999, r10 := 0xaaaaaaaaaaaaaaaa, r11 := 0xbbbbbbbbbbbbbbbb,
    r12 := 0xcccccccccccccccc, r13 := 0xdddddddddddddddd, r14 := 0xeeeeeeeeeeeeeeee,
    r15 := 0x0f0f0f0f0f0f0f0f }

def baseZmms : RegZmms :=
  { zmm0 := BitVec.ofNat 512 0x0123456789abcdef_fedcba9876543210_0011223344556677_8899aabbccddeeff,
    zmm1 := BitVec.ofNat 512 (2 ^ 300 + 12345), zmm15 := BitVec.ofNat 512 (2 ^ 511 + 1),
    zmm31 := BitVec.ofNat 512 0xdeadbeef }

/-- A mix of set and clear flags, so that "flags unchanged" is visible; DF clear (ABI). -/
def baseData : MachineData :=
  { regs := baseRegs, zmms := baseZmms, status := ⟨true, false, true, false, true, false⟩,
    df := false, dmem := stackMem }

def heap : Nat := 0x7ffe00001000

structure Spec where
  name : String
  prog : Program
  /-- Entry label, or `none` for the layout start. -/
  entry : Option String
  /-- The initial data, given label addresses. -/
  init : (String → Option Int64) → MachineData

def specs : List Spec := [
  ⟨"memcpy", Examples.Memcpy.memcpy, some "memcpy", fun _ =>
    let src := heap + 0x100; let dst := heap
    { baseData with
      regs := { baseRegs with rdi := dst.toUInt64, rsi := src.toUInt64, rdx := 13 }
      dmem := put (put stackMem src ((List.range 13).map fun i => (0x41 + i).toUInt8)) dst
        (List.replicate 13 0xee) }⟩,
  ⟨"memcpy_n0", Examples.Memcpy.memcpy, some "memcpy", fun _ =>
    { baseData with regs := { baseRegs with rdi := heap.toUInt64, rsi := (heap + 0x100).toUInt64, rdx := 0 } }⟩,
  ⟨"swap", swap, none, fun _ => baseData⟩,
  ⟨"p2", p2, some "start", fun _ => baseData⟩,
  ⟨"p2_jump", p2_jump, none, fun _ => baseData⟩,
  ⟨"p3", p3, some "init", fun _ => { baseData with regs := { baseRegs with rbx := 3 } }⟩,
  ⟨"p5", p5, some "start", fun _ => baseData⟩,
  ⟨"p6", p6, none, fun _ => baseData⟩,
  ⟨"p7", p7, some "start", fun lbl =>
    -- The loader's job (the hypothesis `h_mem` of `p7_correct`): the word at `size` holds
    -- `end - start` in data memory.
    let size := (lbl "size").get!.toUInt64.toNat
    let v := ((lbl "end").get! - (lbl "start").get!).toInt
    { baseData with dmem := Mem.storeInt stackMem (BitVec.ofNat 64 size) 4 v }⟩,
  ⟨"move_2_regs_to_heap", move_2_regs_to_heap, none, fun _ =>
    { baseData with regs := { baseRegs with rdi := heap.toUInt64 },
                    dmem := put stackMem heap (List.replicate 16 0) }⟩,
  ⟨"sib_example", sib_example, none, fun _ =>
    { baseData with regs := { baseRegs with rdi := heap.toUInt64, r15 := 3 },
                    dmem := put stackMem (heap + 24) (List.replicate 8 0x5a) }⟩,
  ⟨"alu_mem_example", alu_mem_example, none, fun _ =>
    { baseData with regs := { baseRegs with rdx := heap.toUInt64 },
                    dmem := put stackMem (heap + 136) (List.replicate 8 0) }⟩,
  ⟨"dynamic_stack_example", dynamic_stack_example, none, fun _ =>
    { baseData with regs := { baseRegs with r9 := 0, r15 := 2 } }⟩,
  ⟨"sysv_inc", CallConv.SysVInc.prog, some "sysv_caller", fun _ =>
    { baseData with regs := { baseRegs with rdi := 41 } }⟩,
  ⟨"win64_inc", CallConv.Win64Inc.prog, some "win64_caller", fun _ =>
    { baseData with regs := { baseRegs with rcx := 41 } }⟩,
  ⟨"win64_spill", CallConv.Win64Spill.prog, some "win64_spill", fun _ => baseData⟩,
  ⟨"flags_mix", flags_mix, some "flags_mix", fun _ =>
    { baseData with regs := { baseRegs with rcx := 0x41 } }⟩
]

/-! ## JSON -/

def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

def parseHex (s : String) : Except String Nat := do
  let s := if s.startsWith "0x" then (s.drop 2).toString else s
  s.foldl (fun acc c => do
    let a ← acc
    let d ← if '0' ≤ c ∧ c ≤ '9' then pure (c.toNat - '0'.toNat)
      else if 'a' ≤ c ∧ c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10)
      else if 'A' ≤ c ∧ c ≤ 'F' then pure (c.toNat - 'A'.toNat + 10)
      else throw s!"bad hex digit {c}"
    pure (a * 16 + d)) (pure 0)

def regNames : List String :=
  ["rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rsp", "rbp",
   "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]
def reg64s : List Reg64 :=
  [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
def mms : List RegMm :=
  [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13,
   .mm14, .mm15, .mm16, .mm17, .mm18, .mm19, .mm20, .mm21, .mm22, .mm23, .mm24, .mm25, .mm26,
   .mm27, .mm28, .mm29, .mm30, .mm31]
def flagNames : List String := ["cf", "pf", "af", "zf", "sf", "of"]

def flagList (f : StatusFlags) : List Bool := [f.cf, f.pf, f.af, f.zf, f.sf, f.of]

/-- `Std.ExtHashMap` cannot be enumerated, so a memory is listed over a known domain `dom`
(the data-memory domain is invariant under Kraken steps; `serve` checks the sizes agree). -/
def memList (m : Mem 64) (dom : List Nat) : List (Nat × Nat) :=
  dom.filterMap fun a => (m.get? (BitVec.ofNat 64 a)).map fun v => (a, v.toNat)

/-- Candidate addresses for the initial domains: the stack mapping and the heap buffers. -/
def candidates : List Nat :=
  (List.range (1088 + 64)).map (· + (rsp0 - 1088)) ++ (List.range 0x200).map (· + heap)

def stateJson (dom : List Nat) (s : MachineState) : Json :=
  let d := s.data
  Json.mkObj [
    ("pc", hex s.pc.toUInt64.toNat),
    ("regs", Json.arr ((reg64s.map fun r => Json.str (hex (d.regs.get64 r).toNat)).toArray)),
    ("zmm", Json.arr ((mms.map fun r => Json.str (hex (d.zmms.get512 r).toNat)).toArray)),
    ("flags", Json.arr ((flagList d.status).map Json.bool).toArray),
    ("df", Json.bool d.df),
    ("mem", Json.arr ((memList d.dmem dom).map fun (a, v) =>
      Json.arr #[Json.str (hex a), Json.num v]).toArray)]

def getHex (j : Json) : Except String Nat := do parseHex (← j.getStr?)

def stateOfJson (j : Json) : Except String MachineState := do
  let pc ← getHex (← j.getObjVal? "pc")
  let regs ← (← (← j.getObjVal? "regs").getArr?).toList.mapM getHex
  let zmm ← (← (← j.getObjVal? "zmm").getArr?).toList.mapM getHex
  let flags ← (← (← j.getObjVal? "flags").getArr?).toList.mapM (·.getBool?)
  let df ← (← j.getObjVal? "df").getBool?
  let mem ← (← (← j.getObjVal? "mem").getArr?).toList.mapM fun e => do
    let a ← getHex (← e.getArrVal? 0); let v ← (← e.getArrVal? 1).getNat?; pure (a, v)
  unless regs.length = 16 ∧ zmm.length = 32 ∧ flags.length = 6 do throw "bad state shape"
  let rs := (reg64s.zip regs).foldl (fun (rs : Reg64s) (r, v) => rs.set64 r (BitVec.ofNat 64 v)) {}
  let zs := (mms.zip zmm).foldl (fun (zs : RegZmms) (r, v) => zs.set512 r (BitVec.ofNat 512 v)) {}
  let st : StatusFlags := ⟨flags[0]!, flags[1]!, flags[2]!, flags[3]!, flags[4]!, flags[5]!⟩
  let dmem : Mem 64 := mem.foldl (fun m (a, v) => m.insert (BitVec.ofNat 64 a) v.toUInt8) ∅
  pure ⟨{ regs := rs, zmms := zs, status := st, df, dmem }, Int64.ofNat pc⟩

/-! ## Running one step under an `undefined` oracle -/

/-- Value number `k` of oracle `o`: 0 = all zero / false, 1 = all ones / true, 2 = a mixed
pattern that differs between successive choices. -/
def pattern (o k : Nat) : Nat :=
  match o with
  | 0 => 0
  | 1 => 2 ^ 512 - 1
  | _ => (0x9e3779b97f4a7c15f39cc0605cedc834 * (k + 1) + 0x5851f42d4c957f2d) % 2 ^ 512

def chooseVal {α : Type} (t : NondetSupportingType α) (o k : Nat) : α :=
  match t with
  | .bool => (pattern o k) % 2 == 1 || (o == 2 && k % 2 == 0)
  | .statusFlags => let h := BitVec.ofNat 6 (pattern o k); ⟨h[0], h[1], h[2], h[3], h[4], h[5]⟩
  | .bitvec _ => BitVec.ofNat _ (pattern o k)
  | .avx_bitvec _ => BitVec.ofNat _ (pattern o k)

inductive Outcome
  | ok (s : MachineState) (nUndef : Nat)
  | err (msg : String)

instance : Inhabited Outcome := ⟨.err ""⟩

partial def runEff (L : Labels) (o k : Nat) : Effects → Outcome
  | .done s => .ok s k
  | .unimplemented m => .err s!"unimplemented: {m}"
  | .resolve_label l c =>
    match L.label? l with
    | some a => runEff L o k (c a)
    | none => .err s!"unresolved label {l}"
  | .gp_unaligned a w => .err s!"gp_unaligned {hex a.toNat} {w}"
  | .nonmem_load _ a w _ => .err s!"nonmem_load {hex a.toNat} {w.bytes}"
  | .nonmem_store _ a _ _ => .err s!"nonmem_store {hex a.toNat}"
  | @Effects.undefined _ t c => runEff L o (k + 1) (c (chooseVal t o k))
  | .require_read_access _ ok => runEff L o k (ok ())
  | .require_write_access _ ok => runEff L o k (ok ())
  | .require_exec_access _ ok => runEff L o k (ok ())

/-- The fields on which two states differ. -/
def diffFields (dom : List Nat) (a b : MachineState) : List String :=
  let pc := if a.pc == b.pc then [] else ["pc"]
  let regs := (List.zip regNames reg64s).filterMap fun (n, r) =>
    if a.data.regs.get64 r == b.data.regs.get64 r then none else some n
  let zmm := (List.zip (List.range 32) mms).filterMap fun (i, r) =>
    if a.data.zmms.get512 r == b.data.zmms.get512 r then none else some s!"zmm{i}"
  let fl := ((flagNames.zip (flagList a.data.status)).zip (flagList b.data.status)).filterMap
    fun ((n, x), y) => if x == y then none else some n
  let df := if a.data.df == b.data.df then [] else ["df"]
  let mem := dom.filterMap fun k =>
      if a.data.dmem.get? (BitVec.ofNat 64 k) == b.data.dmem.get? (BitVec.ofNat 64 k) then none
      else some s!"mem:{hex k}"
  pc ++ regs ++ zmm ++ fl ++ df ++ mem

/-! ## Layout -/

def mkLayout (p : Program) (start : Int64) (sizes : Array Nat) : Kraken.Layout p where
  start := start
  instrSize i := max 1 (sizes.getD i 1)
  instrSize_pos i := Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)

/-! ## Corpus functions

Functions extracted from the leanVM rustc corpus (`extract_fn.py`), parsed at run time by
Kraken's own parser (`Kraken.X64.Parser.parse`). The read-only data they reference is part of
the program as data directives; as a loader would, the initial data memory holds the bytes of
every data directive. -/

/-- The value of a data word's constant, given label addresses. -/
def evalConst (L : String → Option Int64) : ConstExpr → Option Int64
  | .label l => L l
  | .int64 i => some i
  | .add a b => do pure ((← evalConst L a) + (← evalConst L b))
  | .sub a b => do pure ((← evalConst L a) - (← evalConst L b))
  | _ => none

/-- The bytes of every data directive at its layout address (the loader's image of rodata). -/
def dataImage (p : Program) (L : String → Option Int64) (addrOf : Nat → Int64) : List (Nat × UInt8) :=
  (p.zip (List.range p.length)).flatMap fun (d, i) =>
    let a := (addrOf i).toUInt64.toNat
    match d with
    | .word n e => match evalConst L e with
      | some v => (le n v.toUInt64.toNat).zip (List.range n) |>.map fun (b, k) => (a + k, b)
      | none => []
    | .byteArray arr => arr.toList.zip (List.range arr.size) |>.map fun (b, k) => (a + k, b)
    | _ => []

/-- Initial registers for the corpus functions (SysV arguments in rdi, rsi, rdx). -/
def corpusInit : String → Option (Reg64s × List (Nat × List UInt8))
  | "corpus_memcpy" => some ({ baseRegs with rdi := heap.toUInt64, rsi := (heap + 0x101).toUInt64, rdx := 21 },
      [(heap, List.replicate 21 0xee), (heap + 0x101, (List.range 21).map (·.toUInt8 + 0x30))])
  | "corpus_memset" => some ({ baseRegs with rdi := (heap + 3).toUInt64, rsi := 0x12a5, rdx := 19 },
      [(heap + 3, List.replicate 19 0xee)])
  | "corpus_keccak_f" => some ({ baseRegs with rdi := heap.toUInt64 },
      [(heap, (List.range 200).map fun i => (i * 37 + 11).toUInt8)])
  | _ => none

/-- The aligned (8-byte) paths of the same functions, from the same source files. -/
def corpusAlias : String → Option (String × Reg64s × List (Nat × List UInt8))
  | "corpus_memcpy_aligned" => some ("corpus_memcpy",
      { baseRegs with rdi := heap.toUInt64, rsi := (heap + 0x100).toUInt64, rdx := 24 },
      [(heap, List.replicate 24 0xee), (heap + 0x100, (List.range 24).map (·.toUInt8 + 0x30))])
  | "corpus_memset_aligned" => some ("corpus_memset",
      { baseRegs with rdi := heap.toUInt64, rsi := 0x5a, rdx := 32 }, [(heap, List.replicate 32 0xee)])
  | _ => none

def corpusSpec (n : String) : IO (Option Spec) := do
  let (file, init) := match corpusAlias n with
    | some (f, r, m) => (f, some (r, m))
    | none => (n, corpusInit n)
  let some (regs, mem) := init | return none
  let dir := (← IO.getEnv "SAT_DIR").getD "."
  let text ← IO.FS.readFile s!"{dir}/corpus-fns/{file}.s"
  let prog ← Kraken.X64.Parser.parse text
  let entry := prog.findSome? fun d => match d with | .label l => some l | _ => none
  return some ⟨n, prog, entry, fun _ =>
    { baseData with regs, dmem := mem.foldl (fun m (a, bs) => put m a bs) stackMem }⟩

def corpusNames : List String :=
  ["corpus_memcpy", "corpus_memcpy_aligned", "corpus_memset", "corpus_memset_aligned",
   "corpus_keccak_f"]

def findSpec (n : String) : IO Spec := do
  if let some s := specs.find? (·.name == n) then return s
  if let some s ← corpusSpec n then return s
  throw (IO.userError s!"unknown program {n}")

/-- Printing a directive for GNU as. Kraken's printer gives `nop n` for an `n`-byte no-op,
which GNU as reads as `nop` with a memory operand at absolute address `n`; `.nops n` is the
GNU as spelling. Every other directive is Kraken's own printing. -/
def asmDirective : Directive → String
  | .instr (.regular _ _ (.nop n)) => if n ≤ 1 then "nop" else s!".nops {n}"
  | d => Kraken.X64.ATT.directive d

def kindOf : Directive → String
  | .instr _ => "i" | .label _ => "l" | .byteArray _ => "d" | .word _ _ => "d"

def att (spec : Spec) (out : String) : IO Unit := do
  let p := spec.prog
  let mut lines : Array String := #[".text"]
  for (d, i) in p.zip (List.range p.length) do
    lines := lines.push s!"__k_{i}:"
    lines := lines.push ("  " ++ asmDirective d)
  lines := lines.push s!"__k_{p.length}:"
  IO.FS.writeFile out ("\n".intercalate lines.toList ++ "\n")
  IO.FS.writeFile (out ++ ".kinds") ("\n".intercalate (p.map kindOf) ++ "\n")

def readLayout (path : String) : IO (Int64 × Array Nat) := do
  let ls := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  let mut start : Nat := 0
  let mut sizes : Array Nat := #[]
  for l in ls do
    match l.splitOn " " with
    | ["start", h] => start ← IO.ofExcept (parseHex h)
    | ["size", _, n] => sizes := sizes.push n.toNat!
    | _ => throw (IO.userError s!"bad layout line {l}")
  pure (Int64.ofNat start, sizes)

def serve (spec : Spec) (layoutPath : String) : IO Unit := do
  let (start, sizes) ← readLayout layoutPath
  let p := spec.prog
  let _l := mkLayout p start sizes
  let e := p.toExecutable
  let L := Executable.labels e
  -- Sanity: Kraken's sizes of data directives must agree with the assembler's.
  for i in List.range p.length do
    match p[i]? with
    | some (.instr _) => pure ()
    | _ => unless _l.size i == sizes.getD i 0 do
        throw (IO.userError s!"directive {i}: Kraken size {_l.size i} ≠ assembled {sizes.getD i 0}")
  let pc0 := match spec.entry with
    | some l => (L.label? l).getD start
    | none => start
  let d0 := spec.init L.label?
  -- The loader's image of the program's data directives joins the data memory (for `p7` the
  -- spec already put the same bytes there).
  let dmem := (dataImage p L.label? e.addrOf).foldl
    (fun m (a, b) => m.insert (BitVec.ofNat 64 a) b) d0.dmem
  let d0 := { d0 with dmem }
  let s0 : MachineState := ⟨d0, pc0⟩
  let progAddrs := (List.range (e.program.map (·.size)).sum).map (· + start.toUInt64.toNat)
  let dom0 := (candidates ++ progAddrs).filter fun a => s0.data.dmem.contains (BitVec.ofNat 64 a)
  unless dom0.length == s0.data.dmem.size do
    throw (IO.userError s!"initial dmem has {s0.data.dmem.size} bytes, {dom0.length} found")
  let labels := (p.filterMap fun d => match d with | .label l => some l | _ => none).map
    fun l => (l, Json.str (hex ((L.label? l).getD 0).toUInt64.toNat))
  let out ← IO.getStdout
  out.putStrLn (Json.compress (Json.mkObj [("init", stateJson dom0 s0),
    ("labels", Json.mkObj labels), ("end", hex (e.addrOf p.length).toUInt64.toNat)]))
  out.flush
  let inp ← IO.getStdin
  repeat
    let line ← inp.getLine
    if line.isEmpty then break
    let line := line.trimAscii.toString
    unless line.startsWith "STEP " do
      out.putStrLn "{\"error\":\"bad request\"}"; out.flush; continue
    let j ← IO.ofExcept (Json.parse (line.drop 5).toString)
    let s ← IO.ofExcept (stateOfJson j)
    let dom := s.data.dmem.size
    let dom ← IO.ofExcept do
      let mem ← (← j.getObjVal? "mem").getArr?
      mem.toList.mapM fun e => do getHex (← e.getArrVal? 0)
    let _ := dom
    let ds := e.directivesAtAddress s.pc
    let text := ds.filterMap fun d => if d.size > 0 then some (asmDirective d.directive) else none
    if ds.all (·.size == 0) then
      out.putStrLn (Json.compress (Json.mkObj [("done", true)])); out.flush; continue
    let rs := [0, 1, 2].map fun o => runEff L o 0 (Executable.step e s .done)
    let resp := match rs with
      | [.ok a k, .ok b _, .ok c _] =>
        let mask := (diffFields dom a b ++ diffFields dom a c).eraseDups
        -- Kraken stores only where `loadInt` succeeds, so the domain must not change.
        let sizes := [a, b, c].map (·.data.dmem.size)
        Json.mkObj [("ok", true), ("state", stateJson dom a), ("mask", toJson mask),
          ("nundef", k), ("instr", toJson text),
          ("domain_kept", toJson (sizes.all (· == dom.length)))]
      | _ =>
        let msgs := rs.map fun r => match r with | .ok _ _ => "ok" | .err m => m
        Json.mkObj [("ok", false), ("error", toJson msgs), ("instr", toJson text)]
    out.putStrLn (Json.compress resp); out.flush

end KDriver

def main (args : List String) : IO Unit := do
  match args with
  | ["att", n, out] => KDriver.att (← KDriver.findSpec n) out
  | ["serve", n, lay] => KDriver.serve (← KDriver.findSpec n) lay
  | ["list"] => for s in KDriver.specs.map (·.name) ++ KDriver.corpusNames do IO.println s
  | _ => throw (IO.userError "usage: att <prog> <out.s> | serve <prog> <layout> | list")
