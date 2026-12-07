import Out
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions Register
instance : SailChoice := ⟨trivialChoiceSource⟩

/-! x86isa side of issue 1: the same bytes as ForkRet/UpstreamRet, run from the related state
(GPRs equal, rip = Kraken pc = 0x20, dmem bytes at memKey a, code byte at 0x20), in the
choice-generic model vendored in kraken-refinement (v4.36), with the satisfiability harness's
UserMode64 setup (copied from test/ModelSmoke.lean). -/

def setup (code : List (BitVec 8)) (rip0 : Nat) (gprs : List (Nat × BitVec 64))
    (mem : List (Nat × BitVec 8)) : SailM Unit := do
  sail_model_init ()
  writeReg app_view true
  writeReg ms_reg false
  writeReg fault_reg false
  writeReg enable_peripherals false
  writeReg handle_exceptions false
  writeReg inhibit_interrupts_one_instruction false
  writeReg implicit_supervisor_access false
  writeReg rflags 0x2
  for i in List.range 16 do write_rgfi i 0
  for (r, v) in gprs do write_rgfi r v
  initialise_64_bit_mode ()
  let cr := (← readReg ctrs)
  writeReg ctrs (cr.set! 4 (cr[4]! ||| 0x600))
  write_rip (BitVec.ofNat 48 rip0)
  for (b, i) in code.zip (List.range code.length) do
    PreSail.writeByte (rip0 + i) b
  for (a, b) in mem do PreSail.writeByte (a % 2 ^ 48) b

def showErr : Sail.Error exception → String
  | .User (.Emsg m) => s!"model exception: {m}"
  | e => e.print

/-- little-endian bytes of `v` at `a` -/
def le64 (a v : Nat) : List (Nat × BitVec 8) :=
  (List.range 8).map fun i => (a + i, BitVec.ofNat 8 (v / 256 ^ i))

def runOne (name : String) (code : List (BitVec 8)) (gprs : List (Nat × BitVec 64))
    (mem : List (Nat × BitVec 8)) : IO Unit := do
  let prog : SailM (BitVec 64 × BitVec 48 × Bool × Bool) := do
    setup code 0x20 gprs mem
    x86_fetch_decode_execute ()
    pure (← rgfi 4, ← read_rip (), ← readReg ms_reg, ← readReg fault_reg)
  match prog.run (default : SequentialState RegisterType trivialChoiceSource) with
  | .ok (sp, ip, ms, f) _ =>
    IO.println s!"{name}: OK rsp={sp.toHex} rip={ip.toHex} ms_reg={ms} fault_reg={f}"
  | .error e _ => IO.println s!"{name}: ERROR {showErr e}"

def main' : IO Unit := do
  -- control: ret to canonical 0x30
  runOne "ret, [rsp=0x1000]=0x30 (control)" [0xc3] [(4, 0x1000)] (le64 0x1000 0x30)
  -- Kraken: ForkRet.ret_to_noncanonical (pc' = 0x0000800000000000)
  runOne "ret, [rsp=0x1000]=0x0000800000000000" [0xc3] [(4, 0x1000)] (le64 0x1000 0x800000000000)
  -- Kraken: ForkRet.ret_rsp_noncanonical (rsp' = 0x0000800000000000, pc' = 0x20)
  runOne "ret, rsp=0x00007ffffffffff8, [rsp]=0x20" [0xc3] [(4, 0x7ffffffffff8)] (le64 0x7ffffffffff8 0x20)
  -- Kraken: ForkRet.jmp_to_noncanonical
  runOne "jmp *%rax, rax=0x0000800000000000" [0xff, 0xe0] [(0, 0x800000000000), (4, 0x1000)] []
  -- not proved in Lean on the Kraken side, same Semantics.lean code path (.call tgt)
  runOne "call *%rax, rax=0x0000800000000000" [0xff, 0xd0] [(0, 0x800000000000), (4, 0x1000)] (le64 0xff8 0)
  -- pop %rax at the top of the canonical lower half (Kraken .pop: rsp + 8, no check)
  runOne "pop %rax, rsp=0x00007ffffffffff8" [0x58] [(4, 0x7ffffffffff8)] (le64 0x7ffffffffff8 0x55)

#eval main'
