import Out
open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions Register
instance : SailChoice := ⟨trivialChoiceSource⟩

/-! Round 4 stage U1: raw-byte vectors on the vendored model, for instructions Kraken does not
have (so the encoder-based harness cannot emit them): the legacy three-byte forms the model now
executes (MOVBE, ADCX, ADOX) and the MOVMSKPS/PD fix of ACL2 master.

Run from the repository root (`gen.py` writes the case file, see `run.sh`):

  U1_CASES=model-cases.txt lake env lean test/hw/r4-U1/ModelRaw.lean > model.txt

One case per line, fields separated by single spaces (hex without 0x):
  `name nsteps code rax rcx rdx rbx rsp rbp rsi rdi r8 .. r15 rflags dataaddr databytes`
The state set-up is `test/ModelSmoke.lean`'s (64-bit app view, CR4.OSFXSR/OSXMMEXCPT set),
with the 16 GPRs and rflags of the line, `code` at 0x401000 and `databytes` at `dataaddr`.
`nsteps` calls of `x86_fetch_decode_execute`. Output per case:
  `R name ok|error <message>` then, if ok, `G <16 GPRs> <rip> <rflags> <fault_reg> <ms_reg>` and
  `M dataaddr <data block after>`, then `E`. -/

def hexNat (s : String) : Nat :=
  s.foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0

def hexDigit (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87

def hexPairs : List Char → List (BitVec 8)
  | a :: b :: t => BitVec.ofNat 8 (hexDigit a * 16 + hexDigit b) :: hexPairs t
  | _ => []

def hexBytes (s : String) : List (BitVec 8) := hexPairs s.toList

def hex8 (b : BitVec 8) : String :=
  let d (k : Nat) : Char := if k < 10 then Char.ofNat (48 + k) else Char.ofNat (87 + k)
  String.ofList [d (b.toNat / 16), d (b.toNat % 16)]

def showErr : Sail.Error exception → String
  | .User (.Emsg m) => s!"model exception: {m}"
  | e => e.print

def runCase (l : String) : IO Unit := do
  let ws := l.splitOn " "
  let name := ws[0]!
  let n := (ws[1]!).toNat!
  let code := hexBytes ws[2]!
  let gprs := (List.range 16).map fun i => BitVec.ofNat 64 (hexNat ws[3 + i]!)
  let fl := BitVec.ofNat 32 (hexNat ws[19]!)
  let da := hexNat ws[20]!
  let data := hexBytes ws[21]!
  let prog : SailM (List (BitVec 64) × BitVec 48 × BitVec 32 × Bool × Bool × List (BitVec 8)) := do
    sail_model_init ()
    writeReg app_view true
    writeReg ms_reg false
    writeReg fault_reg false
    writeReg enable_peripherals false
    writeReg handle_exceptions false
    writeReg inhibit_interrupts_one_instruction false
    writeReg implicit_supervisor_access false
    for (v, i) in gprs.zip (List.range 16) do write_rgfi i v
    initialise_64_bit_mode ()
    writeReg rflags fl
    let cr := (← readReg ctrs)
    writeReg ctrs (cr.set! 4 (cr[4]! ||| 0x600))
    write_rip (BitVec.ofNat 48 0x401000)
    for (b, i) in code.zip (List.range code.length) do
      PreSail.writeByte (0x401000 + i) b
    for (b, i) in data.zip (List.range data.length) do
      PreSail.writeByte (da + i) b
    for _ in List.range n do
      x86_fetch_decode_execute ()
    let mut out := []
    for i in List.range 16 do
      out := out ++ [← rgfi i]
    let mut mem := []
    for i in List.range data.length do
      mem := mem ++ [← PreSail.readByte (da + i)]
    pure (out, ← read_rip (), ← readReg rflags, ← readReg fault_reg, ← readReg ms_reg, mem)
  match prog.run (default : SequentialState RegisterType trivialChoiceSource) with
  | .ok (g, ip, f, flt, ms, mem) _ =>
    IO.println s!"R {name} ok"
    IO.println ("G " ++ " ".intercalate (g.map (·.toHex)) ++
      s!" {ip.toHex} {f.toHex} {decide (flt = true)} {decide (ms = true)}")
    IO.println s!"M {ws[20]!} {String.join (mem.map hex8)}"
  | .error e _ => IO.println s!"R {name} error {showErr e}"
  IO.println "E"

def main' : IO Unit := do
  let some path ← IO.getEnv "U1_CASES" | throw (IO.userError "U1_CASES not set")
  for l in ((← IO.FS.readFile path).splitOn "\n").filter (· != "") do
    runCase l

#eval main'
