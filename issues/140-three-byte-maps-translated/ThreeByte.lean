import Out
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions Register
instance : SailChoice := ⟨trivialChoiceSource⟩

/-! Issue I-140: the model executes the legacy three-byte maps since round 4 stage U1.

Run with `lake env lean issues/140-three-byte-maps-translated/ThreeByte.lean`. The state set-up
is `test/ModelSmoke.lean`'s (64-bit app view, CR4.OSFXSR/OSXMMEXCPT set), plus the bytes
01 02 .. 08 at 0x401100. -/

def setup (code : List (BitVec 8)) (rip0 : Nat) (gprs : List (Nat × BitVec 64)) : SailM Unit := do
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
  for i in List.range 8 do
    PreSail.writeByte (0x401100 + i) (BitVec.ofNat 8 (i + 1))

def showErr : Sail.Error exception → String
  | .User (.Emsg m) => s!"model exception: {m}"
  | e => e.print

def runOne (name : String) (code : List (BitVec 8)) (gprs : List (Nat × BitVec 64)) : IO Unit := do
  let prog : SailM (BitVec 64 × BitVec 48 × BitVec 32) := do
    setup code 0x401000 gprs
    x86_fetch_decode_execute ()
    pure (← rgfi 0, ← read_rip (), ← readReg rflags)
  match prog.run (default : SequentialState RegisterType trivialChoiceSource) with
  | .ok (a, ip, fl) _ => IO.println s!"{name}: rax={a.toHex} rip={ip.toHex} rflags={fl.toHex}"
  | .error e _ => IO.println s!"{name}: ERROR {showErr e}"

def cases : IO Unit := do
  -- movbe rax, [rbx] (48 0f 38 f0 03), rbx = 0x401100
  runOne "movbe rax,[rbx]" [0x48, 0x0f, 0x38, 0xf0, 0x03] [(3, 0x401100)]
  -- adcx rax, rbx (66 48 0f 38 f6 c3), CF = 0
  runOne "adcx rax,rbx" [0x66, 0x48, 0x0f, 0x38, 0xf6, 0xc3] [(0, 2), (3, 3)]
  -- U2's forms: pshufb xmm0,xmm1 (66 0f 38 00 c1), sha256msg1 xmm0,xmm1 (0f 38 cc c1),
  -- palignr xmm0,xmm1,4 (66 0f 3a 0f c1 04)
  runOne "pshufb xmm0,xmm1" [0x66, 0x0f, 0x38, 0x00, 0xc1] []
  runOne "sha256msg1 xmm0,xmm1" [0x0f, 0x38, 0xcc, 0xc1] []
  runOne "palignr xmm0,xmm1,4" [0x66, 0x0f, 0x3a, 0x0f, 0xc1, 0x04] []

#eval cases
