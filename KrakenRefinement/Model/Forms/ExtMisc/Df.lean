import KrakenRefinement.Model.Decode
import KrakenRefinement.Model.Common

/-!
# E4 `ExtMisc`, model side: `cld` (`FC`) and `std` (`FD`)

* `dispatch_FC`, `dispatch_FD`: the one-byte dispatch;
* `df_step`: the whole step of `FC`/`FD` at `pc`: rflags bit 10 (DF) becomes `b`, `rip` moves by 1.
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model

namespace KrakenRefinement.Model.ExtMisc

variable [SailChoice]

set_option maxRecDepth 4000 in
theorem dispatch_FC (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0xFC#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_cmc_clc_stc_cld_std pm sr tr pf rex 0xFC#8 modrm sib) := rfl

set_option maxRecDepth 4000 in
theorem dispatch_FD (pm sr tr pf rex modrm sib) :
    one_byte_opcode_execute pm sr tr pf rex 0xFD#8 modrm sib =
      (do if ((0xF0#8 == (_get_prefixes_lck pf)) : Bool) then x86_fault "(:UD)" else pure ()
          x86_cmc_clc_stc_cld_std pm sr tr pf rex 0xFD#8 modrm sib) := rfl

/-- `cld` (`FC`, `b = 0`) or `std` (`FD`, `b = 1`) at `pc`: the DF bit of rflags becomes `b` and
`rip` moves to `pc + 1`. -/
theorem df_step {σ : XState} (h : UserMode64 σ) {pc : BitVec 64}
    (hrip : σ.regs.get? .rip = some pc) (hc : ∀ k ≤ 1, Canonical (pc + BitVec.ofNat 64 k))
    {op : BitVec 8} (hop : op = 0xFC#8 ∨ op = 0xFD#8) (hb0 : σ.mem[memKey pc]? = some op)
    {f : BitVec 32} (hf : σ.regs.get? .rflags = some f) :
    (x86_fetch_decode_execute ()).run σ = .ok ()
      { σ with regs := (σ.regs.insert .rflags (_update_rflagsbits_df f
          (if op = 0xFC#8 then 0#1 else 1#1))).insert .rip (pc + BitVec.ofNat 64 1) } := by
  have hc1 : Canonical (pc + BitVec.ofNat 64 1) := hc 1 (by omega)
  have hlog := h.log_register_writes
  rcases hop with rfl | rfl
  · rw [fde_plain_run h hrip hc hb0 (by decide) (by decide) (by decide) (by decide) (by decide),
      dispatch_FC]
    simp +decide only [run_bind, ↓reduceIte, x86_cmc_clc_stc_cld_std, readReg_run hf,
      writeReg_run]
    exact write_iptr_run hc1 (by rw [get?_insert_ne (by decide)]; exact hlog)
  · rw [fde_plain_run h hrip hc hb0 (by decide) (by decide) (by decide) (by decide) (by decide),
      dispatch_FD]
    simp +decide only [run_bind, ↓reduceIte, x86_cmc_clc_stc_cld_std, readReg_run hf,
      writeReg_run]
    exact write_iptr_run hc1 (by rw [get?_insert_ne (by decide)]; exact hlog)

end KrakenRefinement.Model.ExtMisc
