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
import KrakenRefinement.Programs.Six
import KrakenRefinement.Programs.Rodata
import KrakenRefinement.Programs.Start
import KrakenRefinement.Programs.Census
import KrakenRefinement.Programs.ProgInXmss

/-!
# The eight leanXMSS programs (Stage C3-prep, `doc/evidence/programs.md`)

* `Defs`: leanVM's eight programs (vendored, `vendor/leanxmss/`) with the facts of the LLVM ELF.
* `Layout`: the layout in the locally linked ELF and the host of each (`Image`, `ElfFn`), and the checker for `Encodable`.
* `Enc*`: `Encodable Enc.enc (fun _ => {})` at the layout of the locally linked ELF for memcpy, memset, keccak_f,
  Hasher::update, Hasher::finalize and LayerSignature::read.
* `I2`: xmss_verify and wots_leaf are not `Encodable` at their ELF layout (issue I-2).
* `Six`: one host with the six bodies at their ELF addresses (`sixHost`), `Encodable`, so that a
  call from one of them to another lands on code rather than on a gap.
* `Forms`: the `ProgIn` scaffold (`programs`, `nowB`, instruction counts).
* `Census`: kernel counts of each `S_xmss` classifier over the eight programs (plan §2 table),
  pairwise disjointness, and that `xmssB` accepts every instruction
  (report by mnemonic: `scripts/leanxmss-report.lean`).
* `ProgInXmss`: `ProgIn S_xmss` for the eight programs, each single-function host and `sixHost`.
* `ProgInHost`: `ProgIn S f.code → ProgIn S f.prog` (the host program adds no instruction).
* `Rodata`: the ELF's `.rodata` bytes; its first 24 words are the FIPS 202 Keccak round
  constants (checked against the LFSR definition).
* `Start`: the six start states on `sixHost` (stack, GOT, argument buffer, `.rodata`) and `R` for
  them (stages D0, E1).
-/
