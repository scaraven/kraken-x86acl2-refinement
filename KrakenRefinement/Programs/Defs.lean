import KrakenRefinement.Programs.Layout
import NativeRustcX64AtAe85.Code.Common.Memcpy
import NativeRustcX64AtAe85.Code.Common.Memset
import NativeRustcX64AtAe85.Code.Xmss.XmssVerify
import NativeRustcX64AtAe85.Code.Common.KeccakF
import NativeRustcX64AtAe85.Code.Common.Update
import NativeRustcX64AtAe85.Code.Common.Finalize
import NativeRustcX64AtAe85.Code.Xmss.LayerRead
import NativeRustcX64AtAe85.Code.Xmss.WotsLeaf
import LeanXmssElf.Llvm

/-!
# The eight leanXMSS programs with their ELF facts

Each `ElfFn` pairs leanVM's program (`NativeRustcX64AtAe85.*.code`: leanVM's `NativeRustcX64.*.code`
under a renamed prefix, vendored by `scripts/import-leanxmss.sh --ns NativeRustcX64AtAe85 --infix
NativeRustcX64AtAe85.Infix`, `vendor/leanxmss/PROVENANCE`) with the ELF facts of its function in
the LLVM-built ELF (`LeanXmssElf.Llvm`, vendored by `scripts/import-leanxmss.py`,
`vendor/leanxmss/LeanXmssElf/PROVENANCE`). The programs are leanVM's, unchanged.
-/

namespace KrakenRefinement.Programs

open NativeRustcX64AtAe85 LeanXmssElf

/-- An `ElfFn` from a program whose first directive is its entry label. -/
def mkFn (code : Program) (entry : String) (start : Nat) (insns : List (Nat × List Nat)) : ElfFn :=
  { code, entry, start, insns, symbols := Llvm.symbols, got := Llvm.gotSlots }

def memcpyFn : ElfFn := mkFn Common.Memcpy.code "memcpy" Llvm.memcpyStart Llvm.memcpyInsns
def memsetFn : ElfFn := mkFn Common.Memset.code "memset" Llvm.memsetStart Llvm.memsetInsns
def xmssVerifyFn : ElfFn :=
  mkFn Xmss.XmssVerify.code "xmss_verify" Llvm.xmssVerifyStart Llvm.xmssVerifyInsns
def keccakFFn : ElfFn :=
  mkFn Common.KeccakF.code "_RNvCsndc0WgnAaH_9keccak2568keccak_f" Llvm.keccakFStart Llvm.keccakFInsns
def updateFn : ElfFn :=
  mkFn Common.Update.code "_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update" Llvm.updateStart
    Llvm.updateInsns
def finalizeFn : ElfFn :=
  mkFn Common.Finalize.code "_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize" Llvm.finalizeStart
    Llvm.finalizeInsns
def layerReadFn : ElfFn :=
  mkFn Xmss.LayerRead.code "_RNvMs_NtCs7Pyp4CbMBld_9lean_xmss6schemeNtB4_14LayerSignature4read"
    Llvm.layerReadStart Llvm.layerReadInsns
def wotsLeafFn : ElfFn :=
  mkFn Xmss.WotsLeaf.code "_RNvNtCs7Pyp4CbMBld_9lean_xmss4wots9wots_leaf" Llvm.wotsLeafStart
    Llvm.wotsLeafInsns

end KrakenRefinement.Programs
