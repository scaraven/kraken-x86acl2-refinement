import Out
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions Register

/-! Smoke test: execute a few bytes of x86-64 code on the regenerated x86isa model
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

def addProg : SailM (BitVec 64) := do
  setup [0x48, 0x01, 0xd8] 0x401000 [(0, 2), (3, 3)]
  x86_fetch_decode_execute ()
  rgfi 0

#eval (match addProg.run default with | .ok v _ => v.toNat | .error _ _ => 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
example : (match addProg.run default with | .ok v _ => v.toNat | .error _ _ => 0) = 5 := by
  decide +kernel
