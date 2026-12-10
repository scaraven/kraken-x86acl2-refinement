import Out
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions Register
instance : SailChoice := ⟨trivialChoiceSource⟩

/-! Copied from sail-x86-from-acl2/lean/Smoke.lean (v4.29), adapted to the choice-generic
model at `⟨trivialChoiceSource⟩`; the expected output is the v4.29 run, verbatim.

Smoke test: execute a few bytes of x86-64 code on the regenerated x86isa model
in app-view, 64-bit mode. -/

/-- Set up 64-bit app-view state, load `code` at `rip0`, set GPRs. -/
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
  -- As a Linux user process sees it: CR4.OSFXSR (bit 9) and CR4.OSXMMEXCPT
  -- (bit 10) set, CR0.EM = 0.  Without them x86isa raises #UD on SSE.
  let cr := (← readReg ctrs)
  writeReg ctrs (cr.set! 4 (cr[4]! ||| 0x600))
  write_rip (BitVec.ofNat 48 rip0)
  for (b, i) in code.zip (List.range code.length) do
    PreSail.writeByte (rip0 + i) b

def showErr : Sail.Error exception → String
  | .User (.Emsg m) => s!"model exception: {m}"
  | e => e.print

def runOne (name : String) (code : List (BitVec 8)) (gprs : List (Nat × BitVec 64)) : IO Unit := do
  let prog : SailM (BitVec 64 × BitVec 64 × BitVec 48 × BitVec 32) := do
    setup code 0x401000 gprs
    x86_fetch_decode_execute ()
    pure (← rgfi 0, ← rgfi 3, ← read_rip (), ← readReg rflags)
  match prog.run (default : SequentialState RegisterType trivialChoiceSource) with
  | .ok (a, b, ip, fl) _ =>
    IO.println s!"{name}: rax={a.toHex} rbx={b.toHex} rip={ip.toHex} rflags={fl.toHex}"
  | .error e _ => IO.println s!"{name}: ERROR {showErr e}"

def runXmm (name : String) (code : List (BitVec 8)) (x0 x1 : BitVec 128) : IO Unit := do
  let prog : SailM (BitVec 128 × BitVec 48) := do
    setup code 0x401000 []
    wx128 0 x0
    wx128 1 x1
    x86_fetch_decode_execute ()
    pure (← rx128 0, ← read_rip ())
  match prog.run (default : SequentialState RegisterType trivialChoiceSource) with
  | .ok (r, ip) _ => IO.println s!"{name}: xmm0={r.toHex} rip={ip.toHex}"
  | .error e _ => IO.println s!"{name}: ERROR {showErr e}"

def smoke : IO Unit := do
  -- add rax, rbx (48 01 d8)
  runOne "add rax,rbx 2+3" [0x48, 0x01, 0xd8] [(0, 2), (3, 3)]
  -- add rax, rbx with signed overflow: 0x7fff...ffff + 1
  runOne "add rax,rbx ovf" [0x48, 0x01, 0xd8] [(0, 0x7fffffffffffffff), (3, 1)]
  -- sub rax, rbx -> zero (48 29 d8)
  runOne "sub rax,rbx =0" [0x48, 0x29, 0xd8] [(0, 5), (3, 5)]
  -- paddd xmm0, xmm1 (66 0f fe c1): lanes wrap mod 2^32
  runXmm "paddd xmm0,xmm1" [0x66, 0x0f, 0xfe, 0xc1]
    0x00000004_00000003_00000002_ffffffff 0x00000010_00000020_00000030_00000001
  -- pshufd xmm0, xmm1, 0x1b (66 0f 70 c1 1b): reverse the lanes
  runXmm "pshufd xmm0,xmm1,1b" [0x66, 0x0f, 0x70, 0xc1, 0x1b]
    0 0x44444444_33333333_22222222_11111111
  -- addps xmm0, xmm1 (0f 58 c1): FP arithmetic, out of slice (expect model error)
  runXmm "addps xmm0,xmm1" [0x0f, 0x58, 0xc1] 0 0

/--
info: add rax,rbx 2+3: rax=0000000000000005 rbx=0000000000000003 rip=000000401003 rflags=00000006
add rax,rbx ovf: rax=8000000000000000 rbx=0000000000000001 rip=000000401003 rflags=00000896
sub rax,rbx =0: rax=0000000000000000 rbx=0000000000000005 rip=000000401003 rflags=00000046
paddd xmm0,xmm1: xmm0=00000014000000230000003200000000 rip=000000401004
pshufd xmm0,xmm1,1b: xmm0=11111111222222223333333344444444 rip=000000401005
addps xmm0,xmm1: ERROR model exception: Model error: X86-ADDPS/SUBPS/MULPS/DIVPS/MAXPS/MINPS-OP/EN-RM not in translated slice
-/
#guard_msgs in
#eval smoke

/-! Three-byte maps `0F 38` / `0F 3A`, which the model translates. On this file's start state,
MOVBE, ADCX and ADOX execute; a MOVBE register operand is #UD; CRC32 is ACL2's own stub; the
opcodes of the six legacy forms of stage U2 (`KR/Manual/Sim/LegacyDispatch.lean`, `U2Op3`),
with register ModRM `C1` and no REX, F2 or F3 byte, reach "Opcode Unimplemented", the arm
`xstepM` relies on, both with and without the `66` prefix. The one exception is `0F 3A 0E`
without `66`, for which the SDM lists no form: the model raises #UD. -/
def smoke3 : IO Unit := do
  -- adcx rax, rbx (66 48 0f 38 f6 c3), CF = 0
  runOne "adcx rax,rbx" [0x66, 0x48, 0x0f, 0x38, 0xf6, 0xc3] [(0, 0xffffffffffffffff), (3, 2)]
  -- adox rax, rbx (f3 48 0f 38 f6 c3), OF = 0
  runOne "adox rax,rbx" [0xf3, 0x48, 0x0f, 0x38, 0xf6, 0xc3] [(0, 0xffffffffffffffff), (3, 2)]
  -- movbe rax, [rbx] (48 0f 38 f0 03, then 3 data bytes), rbx = rip: loads the 8 bytes at rip,
  -- byte-reversed
  runOne "movbe rax,[rbx]" [0x48, 0x0f, 0x38, 0xf0, 0x03, 0x11, 0x22, 0x33] [(3, 0x401000)]
  -- movbe with a register operand (48 0f 38 f0 c3): #UD
  runOne "movbe rax,rbx" [0x48, 0x0f, 0x38, 0xf0, 0xc3] []
  -- crc32 eax, bl (f2 0f 38 f0 c3)
  runOne "crc32 eax,bl" [0xf2, 0x0f, 0x38, 0xf0, 0xc3] []
  runOne "pshufb xmm0,xmm1" [0x66, 0x0f, 0x38, 0x00, 0xc1] []
  runOne "pshufb mm0,mm1" [0x0f, 0x38, 0x00, 0xc1] []
  runOne "sha256rnds2" [0x0f, 0x38, 0xcb, 0xc1] []
  runOne "66 sha256rnds2" [0x66, 0x0f, 0x38, 0xcb, 0xc1] []
  runOne "sha256msg1" [0x0f, 0x38, 0xcc, 0xc1] []
  runOne "sha256msg2" [0x0f, 0x38, 0xcd, 0xc1] []
  runOne "pblendw" [0x66, 0x0f, 0x3a, 0x0e, 0xc1, 0x00] []
  runOne "66 sha256msg1" [0x66, 0x0f, 0x38, 0xcc, 0xc1] []
  runOne "66 sha256msg2" [0x66, 0x0f, 0x38, 0xcd, 0xc1] []
  runOne "pblendw no 66" [0x0f, 0x3a, 0x0e, 0xc1, 0x00] []
  runOne "palignr xmm0,xmm1" [0x66, 0x0f, 0x3a, 0x0f, 0xc1, 0x00] []
  runOne "palignr mm0,mm1" [0x0f, 0x3a, 0x0f, 0xc1, 0x00] []

/--
info: adcx rax,rbx: rax=0000000000000001 rbx=0000000000000002 rip=000000401006 rflags=00000003
adox rax,rbx: rax=0000000000000001 rbx=0000000000000002 rip=000000401006 rflags=00000802
movbe rax,[rbx]: rax=480f38f003112233 rbx=0000000000401000 rip=000000401005 rflags=00000002
movbe rax,rbx: ERROR model exception: Fault: (:UD)
crc32 eax,bl: ERROR model exception: Model error: CRC32 not modelled
pshufb xmm0,xmm1: ERROR model exception: Model error: Opcode Unimplemented in x86isa!
pshufb mm0,mm1: ERROR model exception: Model error: Opcode Unimplemented in x86isa!
sha256rnds2: ERROR model exception: Model error: Opcode Unimplemented in x86isa!
66 sha256rnds2: ERROR model exception: Model error: Opcode Unimplemented in x86isa!
sha256msg1: ERROR model exception: Model error: Opcode Unimplemented in x86isa!
sha256msg2: ERROR model exception: Model error: Opcode Unimplemented in x86isa!
pblendw: ERROR model exception: Model error: Opcode Unimplemented in x86isa!
66 sha256msg1: ERROR model exception: Model error: Opcode Unimplemented in x86isa!
66 sha256msg2: ERROR model exception: Model error: Opcode Unimplemented in x86isa!
pblendw no 66: ERROR model exception: Fault: (X86-ILLEGAL-INSTRUCTION "#UD Encountered!" START-RIP TEMP-RIP X86)
palignr xmm0,xmm1: ERROR model exception: Model error: Opcode Unimplemented in x86isa!
palignr mm0,mm1: ERROR model exception: Model error: Opcode Unimplemented in x86isa!
-/
#guard_msgs in
#eval smoke3
