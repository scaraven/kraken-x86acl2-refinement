import KrakenRefinement.Programs.Layout
import NativeRustcX64At3a20.Code.Common.Memcpy
import NativeRustcX64At3a20.Code.Common.Memset
import NativeRustcX64At3a20.Code.Xmss.XmssVerify
import NativeRustcX64At3a20.Code.Common.KeccakF
import NativeRustcX64At3a20.Code.Common.Update
import NativeRustcX64At3a20.Code.Common.Finalize
import LeanXmss3a20Elf.Elf

/-!
# The six leanXMSS programs of leanVM PR #990's head 3a2085219b, with their ELF facts

Each `ElfFn` pairs leanVM's program at 3a2085219b (`NativeRustcX64At3a20.*.code`: the text leanVM's
`ingest_x64` generates, under a renamed namespace, vendored by
`scripts/import-leanxmss.sh --commit 3a2085219b --ns NativeRustcX64At3a20 --out vendor/leanxmss3a20`
(infix module `NativeRustcX64At3a20.Infix`),
`vendor/leanxmss3a20/PROVENANCE`) with the ELF facts of its function in the ELF that leanVM's own
link recipe builds (`LeanXmss3a20Elf.Elf`, `scripts/leanvm-elf.sh` and
`scripts/import-leanxmss.py --gen 3a20`, `vendor/leanxmss3a20/LeanXmss3a20Elf/PROVENANCE`). At
this head leanVM's `verify_correct` is about xmss_verify with five callees: memcpy, memset,
keccak_f, Hasher::update and Hasher::finalize (wots_leaf and LayerSignature::read are inlined).
-/

namespace KrakenRefinement.Programs3a20

open KrakenRefinement.Programs NativeRustcX64At3a20 LeanXmss3a20Elf

/-- An `ElfFn` of this generation, from a program whose first directive is its entry label. -/
def mkFn (code : Program) (entry : String) (start : Nat) (insns : List (Nat × List Nat)) : ElfFn :=
  { code, entry, start, insns, symbols := Elf.symbols, got := Elf.gotSlots }

def memcpyFn : ElfFn := mkFn Common.Memcpy.code "memcpy" Elf.memcpyStart Elf.memcpyInsns
def memsetFn : ElfFn := mkFn Common.Memset.code "memset" Elf.memsetStart Elf.memsetInsns
def xmssVerifyFn : ElfFn :=
  mkFn Xmss.XmssVerify.code "xmss_verify" Elf.xmssVerifyStart Elf.xmssVerifyInsns
def keccakFFn : ElfFn :=
  mkFn Common.KeccakF.code "_RNvCsndc0WgnAaH_9keccak2568keccak_f" Elf.keccakFStart Elf.keccakFInsns
def updateFn : ElfFn :=
  mkFn Common.Update.code "_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update" Elf.updateStart
    Elf.updateInsns
def finalizeFn : ElfFn :=
  mkFn Common.Finalize.code "_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize" Elf.finalizeStart
    Elf.finalizeInsns

/-- The six programs, in the ELF's address order. -/
def fns : List ElfFn := [memcpyFn, memsetFn, xmssVerifyFn, keccakFFn, updateFn, finalizeFn]

end KrakenRefinement.Programs3a20
