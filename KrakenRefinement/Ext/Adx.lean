import KrakenRefinement.Ext.RmwAny
import KrakenRefinement.Sim.Forms.Adx.Sound

/-!
# Stage P5 (round 4, `Adx`): `adcx`/`adox` in `S_ext`, and their classifier on a test program

* `adx_le_ext`: `S_adx ⊆ S_ext`, by `ext_embed`;
* `progIn_ext_of_adx`: `ProgIn S_ext p` from the Boolean classifier `adxB`;
* `adxProg`: 40 instructions, each of the 8 cells five times: the register forms with distinct
  registers, one register twice, a REX register (`r8`-`r15`) on either side, and the address-size
  tags 32 and 16; the memory forms with the operands `rmwAnyProg` uses (`Ext/RmwAny.lean`:
  rip-relative, absolute, index-only with a 64-bit and a 32-bit index register, base + index) and
  `[r13 + 0x7f0]`, `[rsp + 8]`. `adxProg_classified` checks it by kernel evaluation,
  `adxProg_encodes` that each has an encoding, and `adxB_rejects` that the classifier rejects
  neighbouring forms outside the batch (the 8- and 16-bit forms, which have no encoding;
  four samples in `adx_narrow_unencodable`), a memory source at address size 32 or 16, which
  has one, `adc`).
-/

namespace KrakenRefinement.Ext

open KrakenRefinement.Sim KrakenRefinement.Sim.Classify KrakenRefinement.Sim.Adx
open KrakenRefinement.Sim.Adx.Classify

/-- The batch `S_adx` is contained in `S_ext`. -/
theorem adx_le_ext : ∀ i, S_adx i → S_ext i := by ext_embed

/-- `ProgIn S_ext` from the batch classifier. -/
theorem progIn_ext_of_adx {p : Program} (h : allInstrs adxB p = true) : ProgIn S_ext p :=
  Programs3a20.progIn_mono adx_le_ext (progIn_of_all (fun _ => adxB_sound) h)

/-- `[r13 + 0x7f0]`. -/
abbrev mR13 : AddrExpr := ⟨some (.reg .r13), none, .int64 0x7f0⟩

/-- `[rsp + 8]`. -/
abbrev mRsp : AddrExpr := ⟨some (.reg .rsp), none, .int64 8⟩

/-- 40 instructions of `S_adx`, every cell of the batch five times. -/
def adxProg : Program :=
  [.instr (.regular .W64 .W64 (.adcx (.low .rax .W64) (.reg (.low .rbx .W64)))),
   .instr (.regular .W64 .W64 (.adcx (.low .rcx .W64) (.reg (.low .rcx .W64)))),
   .instr (.regular .W64 .W64 (.adcx (.low .r9 .W64) (.reg (.low .rdx .W64)))),
   .instr (.regular .W32 .W64 (.adcx (.low .rsi .W64) (.reg (.low .r15 .W64)))),
   .instr (.regular .W16 .W64 (.adcx (.low .r12 .W64) (.reg (.low .r13 .W64)))),
   .instr (.regular .W64 .W32 (.adcx (.low .rax .W32) (.reg (.low .rbx .W32)))),
   .instr (.regular .W64 .W32 (.adcx (.low .rdi .W32) (.reg (.low .rdi .W32)))),
   .instr (.regular .W64 .W32 (.adcx (.low .r10 .W32) (.reg (.low .rbp .W32)))),
   .instr (.regular .W32 .W32 (.adcx (.low .rsp .W32) (.reg (.low .r11 .W32)))),
   .instr (.regular .W16 .W32 (.adcx (.low .r14 .W32) (.reg (.low .r8 .W32)))),
   .instr (.regular .W64 .W64 (.adox (.low .rax .W64) (.reg (.low .rbx .W64)))),
   .instr (.regular .W64 .W64 (.adox (.low .rcx .W64) (.reg (.low .rcx .W64)))),
   .instr (.regular .W64 .W64 (.adox (.low .r9 .W64) (.reg (.low .rdx .W64)))),
   .instr (.regular .W32 .W64 (.adox (.low .rsi .W64) (.reg (.low .r15 .W64)))),
   .instr (.regular .W16 .W64 (.adox (.low .r12 .W64) (.reg (.low .r13 .W64)))),
   .instr (.regular .W64 .W32 (.adox (.low .rax .W32) (.reg (.low .rbx .W32)))),
   .instr (.regular .W64 .W32 (.adox (.low .rdi .W32) (.reg (.low .rdi .W32)))),
   .instr (.regular .W64 .W32 (.adox (.low .r10 .W32) (.reg (.low .rbp .W32)))),
   .instr (.regular .W32 .W32 (.adox (.low .rsp .W32) (.reg (.low .r11 .W32)))),
   .instr (.regular .W16 .W32 (.adox (.low .r14 .W32) (.reg (.low .r8 .W32)))),
   .instr (.regular .W64 .W64 (.adcx (.low .rax .W64) (.mem mRip))),
   .instr (.regular .W64 .W64 (.adcx (.low .r8 .W64) (.mem mAbs))),
   .instr (.regular .W64 .W64 (.adcx (.low .rdx .W64) (.mem mIx8))),
   .instr (.regular .W64 .W64 (.adcx (.low .r15 .W64) (.mem mBix))),
   .instr (.regular .W64 .W64 (.adcx (.low .rbx .W64) (.mem mR13))),
   .instr (.regular .W64 .W32 (.adcx (.low .rcx .W32) (.mem mIx4))),
   .instr (.regular .W64 .W32 (.adcx (.low .r11 .W32) (.mem mRsp))),
   .instr (.regular .W64 .W32 (.adcx (.low .rsi .W32) (.mem mRip))),
   .instr (.regular .W64 .W32 (.adcx (.low .rbp .W32) (.mem mAbs))),
   .instr (.regular .W64 .W32 (.adcx (.low .r13 .W32) (.mem mBix))),
   .instr (.regular .W64 .W64 (.adox (.low .rax .W64) (.mem mIx4))),
   .instr (.regular .W64 .W64 (.adox (.low .r8 .W64) (.mem mRsp))),
   .instr (.regular .W64 .W64 (.adox (.low .rdx .W64) (.mem mRip))),
   .instr (.regular .W64 .W64 (.adox (.low .r15 .W64) (.mem mAbs))),
   .instr (.regular .W64 .W64 (.adox (.low .rbx .W64) (.mem mIx8))),
   .instr (.regular .W64 .W32 (.adox (.low .rcx .W32) (.mem mBix))),
   .instr (.regular .W64 .W32 (.adox (.low .r11 .W32) (.mem mR13))),
   .instr (.regular .W64 .W32 (.adox (.low .rsi .W32) (.mem mIx4))),
   .instr (.regular .W64 .W32 (.adox (.low .rbp .W32) (.mem mRsp))),
   .instr (.regular .W64 .W32 (.adox (.low .r13 .W32) (.mem mIx8)))]

/-- The classifier accepts every instruction of `adxProg`. -/
theorem adxProg_classified : allInstrs adxB adxProg = true := by
  decide +kernel

theorem adxProg_progIn : ProgIn S_ext adxProg :=
  progIn_ext_of_adx adxProg_classified

/-- Every instruction of `adxProg` has an encoding (none needs a label), so no form of the batch
is in `S_ext` only vacuously through `Encodable`. -/
theorem adxProg_encodes :
    (adxProg.all fun d => match d with
      | .instr i => (Enc.encodeAt ⟨fun _ => none, fun _ => none⟩ 0x401000 {} i).isSome
      | _ => true) = true := by
  decide +kernel

/-- The classifier rejects neighbouring forms outside the batch. -/
theorem adxB_rejects :
    [Instr.regular .W64 .W16 (.adcx (.low .rax .W16) (.reg (.low .rbx .W16))),
     .regular .W64 .W8 (.adox (.low .rax .W8) (.reg (.low .rbx .W8))),
     .regular .W64 .W16 (.adcx (.low .rax .W16) (.mem mAbs)),
     .regular .W32 .W64 (.adcx (.low .rax .W64) (.mem mIx8)),
     .regular .W32 .W32 (.adox (.low .rax .W32) (.mem mBix)),
     .regular .W16 .W64 (.adox (.low .rax .W64) (.mem mAbs)),
     .regular .W64 .W64 (.adc (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rbx .W64))))].all
      (fun i => !adxB i) = true := by
  decide +kernel

/-- Four sample `adcx`/`adox` forms at 8 or 16 bits have no encoding (the ISA has no such form;
the encoder refuses every one, `Encoder/Core.lean`, the `adcx`/`adox` arms). -/
theorem adx_narrow_unencodable :
    [Instr.regular .W64 .W16 (.adcx (.low .rax .W16) (.reg (.low .rbx .W16))),
     .regular .W64 .W8 (.adcx (.low .rax .W8) (.mem mAbs)),
     .regular .W64 .W16 (.adox (.low .rax .W16) (.mem mIx8)),
     .regular .W64 .W8 (.adox (.low .rax .W8) (.reg (.low .rbx .W8)))].all
      (fun i => (Enc.encodeAt ⟨fun _ => none, fun _ => none⟩ 0x401000 {} i).isNone) = true := by
  decide +kernel

/-- A memory source at address size 32 has an encoding (`67` prefix): the batch leaves out an
encodable form, which `headline_ext` then does not cover. -/
theorem adx_aw32_encodable :
    [Instr.regular .W32 .W64 (.adcx (.low .rax .W64) (.mem mIx8)),
     .regular .W32 .W32 (.adox (.low .rax .W32) (.mem mBix))].all
      (fun i => (Enc.encodeAt ⟨fun _ => none, fun _ => none⟩ 0x401000 {} i).isSome) = true := by
  decide +kernel

end KrakenRefinement.Ext
