import KrakenRefinement.Model.Forms.NarrowMem.Store
import KrakenRefinement.Model.Lib.Addr32
import KrakenRefinement.Model.Forms.Rep.Arith

/-!
# String instructions, model side: `n`-byte memory accesses and address-size registers

* `rme_sizeN_run`, `wme_sizeN_run`: `rme_size`/`wme_size` at `n ∈ {1, 2, 4, 8}` bytes;
* `rgfi_sizeA_run`, `write_rgfi_sizeA_run`: a GPR read and write at address size `a ∈ {4, 8}`;
* `select_segment_register_str`: the segment of a string instruction (no ModRM) is DS (3).
-/

open Sail Sail.ConcurrencyInterfaceV1 Out Out.Functions
open KrakenRefinement.Model KrakenRefinement.Model.NarrowMem

namespace KrakenRefinement.Model.Rep

variable [SailChoice]

theorem rme_sizeN_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) (n : Nat) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    {x : BitVec 64} (hc : ∀ k < n, Canonical (x + BitVec.ofNat 64 k)) (f : Nat → BitVec 8)
    (hmem : ∀ k < n, σ.mem[memKey (x + BitVec.ofNat 64 k)]? = some (f k)) (seg : Nat)
    (hs : (seg == 4 || seg == 5) = false) (rx : String) :
    (rme_size .Mode_64bit n x seg rx false { mem_ptr? := false }).run σ =
      .ok (Sail.BitVec.zeroExtend (rbAcc n f n) 256) σ := by
  rcases hn with rfl | rfl | rfl | rfl
  · exact rme_size1_run h hrip (by simpa using hc 0 (by decide)) f
      (by simpa using hmem 0 (by decide)) seg hs rx false _
  · exact rme_size2_run h hrip (fun k hk => hc k (by omega)) f hmem seg hs rx _
  · exact rme_size4_run h hrip (fun k hk => hc k (by omega)) f hmem seg hs rx
  · exact rme_size8_run h hrip (fun k hk => hc k (by omega)) f hmem seg hs rx _

theorem wme_sizeN_run {σ : XState} (h : UserMode64 σ) {r : BitVec 64}
    (hrip : σ.regs.get? .rip = some r) (n : Nat) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    {x : BitVec 64} (hc : ∀ k < n, Canonical (x + BitVec.ofNat 64 k)) (seg : Nat)
    (hs : (seg == 4 || seg == 5) = false) (v : BitVec 128) (kw) :
    (wme_size .Mode_64bit n x seg v false kw).run σ =
      .ok () { σ with mem := wrN n σ.mem x (v.setWidth (8 * n)) } := by
  rcases hn with rfl | rfl | rfl | rfl
  · exact wme_size1_run h hrip (by simpa using hc 0 (by decide)) seg hs v false kw
  · exact wme_size2_run h hrip (fun k hk => hc k (by omega)) seg hs v kw
  · exact wme_size4_run h hrip (fun k hk => hc k (by omega)) seg hs v kw
  · exact wme_size8_run h hrip (fun k hk => hc k (by omega)) seg hs v kw

theorem rgfi_sizeA_run (a : Nat) (ha : a = 4 ∨ a = 8) (i : BitVec 4) (rex : BitVec 8)
    {σ : XState} {v : BitVec 64} (hv : gprGet? σ.regs (regOfIdx i) = some v) :
    (rgfi_size (bits_of_int (a : Int) 4) i rex).run σ = .ok (ptrOf a v) σ := by
  rcases ha with rfl | rfl
  · rw [show ((4 : Nat) : Int) = 4 from rfl, rgfi_size4_run, hv]; rfl
  · rw [show ((8 : Nat) : Int) = 8 from rfl, rgfi_size8_run, hv]; rfl

theorem write_rgfi_sizeA_run (a : Nat) (ha : a = 4 ∨ a = 8) (i : BitVec 4) (v : BitVec 64)
    (rex : BitVec 8) {σ : XState} (hlog : σ.regs.get? .log_register_writes = some false) :
    (write_rgfi_size (bits_of_int (a : Int) 4) i v rex).run σ =
      .ok () { σ with regs := gprSet σ.regs (regOfIdx i) (ptrOf a v) } := by
  rcases ha with rfl | rfl
  · exact write_rgfi_size4_run i v rex hlog
  · exact write_rgfi_size8_run i v rex hlog

theorem select_segment_register_str {pf : BitVec 52} (hseg : _get_prefixes_seg pf = 0)
    (hadr : _get_prefixes_adr pf = 0 ∨ _get_prefixes_adr pf = 0x67#8) (σ : XState) :
    (select_segment_register .Mode_64bit pf 0#2 0#3 0#8).run σ = .ok 3 σ := by
  rcases hadr with hadr | hadr
  · rw [select_segment_register_pf hseg hadr]; rfl
  · rw [Addr32.select_segment_register_pf67 hseg hadr]; rfl

end KrakenRefinement.Model.Rep
