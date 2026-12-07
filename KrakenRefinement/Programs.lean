import KrakenRefinement.Programs.Layout
import KrakenRefinement.Programs.Defs
import KrakenRefinement.Programs.EncMemcpy
import KrakenRefinement.Programs.EncMemset
import KrakenRefinement.Programs.EncKeccakF
import KrakenRefinement.Programs.EncUpdate
import KrakenRefinement.Programs.EncFinalize
import KrakenRefinement.Programs.EncLayerRead
import KrakenRefinement.Programs.I2
import KrakenRefinement.Programs.Forms
import KrakenRefinement.Programs.ProgInHost

/-!
# The eight leanXMSS programs (Stage C3-prep, `doc/evidence/programs.md`)

* `Defs`: leanVM's eight programs (vendored, `vendor/leanxmss/`) with the facts of the LLVM ELF.
* `Layout`: the real layout and host of each, and the checker for `Encodable`.
* `Enc*`: `Encodable Enc.enc (fun _ => {})` at the real layout for memcpy, memset, keccak_f,
  Hasher::update, Hasher::finalize and LayerSignature::read.
* `I2`: xmss_verify and wots_leaf are not `Encodable` at their ELF layout (issue I-2).
* `Forms`: the `ProgIn` scaffold and the per-batch report.
* `ProgInHost`: `ProgIn S f.code → ProgIn S f.prog` (the host program adds no instruction).
-/
