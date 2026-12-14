# Stage D0: the start relation is satisfiable for the six programs

This closes item 4 of `doc/evidence/programs.md` §6 on the Kraken side: the start state's data memory holds the GOT
slots, and `R` holds for concrete start states of the six encodable programs on `sixHost`.

## 1. What is proved (standard axioms only)

| Declaration | File | Statement |
|---|---|---|
| `rTotal (E : Encoder) : RTotalStatement E` | `KrakenRefinement/Statement/RTotal.lean` | `RTotalStatement` exactly as defined in `Statement/Main.lean`, for every encoder |
| `startMem_range` | `KrakenRefinement/Programs/Start.lean` | every address of `startMem` is in `[0x2001c8, 0x2002a0)` (`.rodata`, added in stage E1) or in `[0x205eb0, 2^47)`; `startMem_lt`: below `2^47` |
| `six_byteAddr_lt`, `six_byteAddr_ge` | same | every code byte of `sixHost` (any hints) is in `[0x2015c0, 0x205eb0)` (`ge`: E1, from `six_base` and `six_head_noInstr`, both `decide +kernel`) |
| `startMem_canonical`, `startMem_codeDisjoint` | same | the `rTotal` hypotheses on the data memory |
| `start_pc` | same | `start<p>.pc = sixImage.labels.label <p>Fn.entry`, for the six programs |
| `start_addrOf` | same | `start<p>.pc = Host.addrOf k` under `sixHost`, where `k` is the index of `six_<p>_infix` (7, 40, 84, 702, 811, 897) |
| `startState_R`, `start_R` | same | `∃ σ, @R _ sixHost Enc.enc (fun _ => {}) start<p> σ` for each of the six, for every `SailChoice` with `Nonempty SailChoice.src.α` |
| `startMem_got_load`, `start_got` | same | `Mem.loadInt dmem 0x207b50 8 = some 0x2015e0` and `Mem.loadInt dmem 0x207b58 8 = some 0x201640` in every start state |
| `startMem_load_got` | same | `(d.load 0x207b50 .W64 ret).All P ↔ (ret 0x2015e0 d).All P` (and the same for `0x207b58`) when `d.dmem = startMem`, which is the Kraken side of the `CallGot` step |
| `startMem_ret_load` | same | the return address `0x2015c0` is the 8-byte value at rsp |
| `start_ret` | same | `sixImage.labels.label "_start" = 0x2015c0 = Host.addrOf 4` under `sixHost`, and directive 4 is a 16-byte `byteArray` (data, not an instruction) |
| `start_gotSlot`, `start_gotLabel` | same | `Host.gotSlot` under `sixHost` is `0x207b50` for memcpy and `0x207b58` for memset; `sixImage.labels.label` is `0x2015e0` for memcpy and `0x201640` for memset (`decide +kernel`) |
| `start_got_host` | same | in every start state, `Mem.loadInt dmem (Host.gotSlot f).toBitVec 8 = some (label f).toInt` under `sixHost`, for `f` memcpy and memset |
| `start_pc_host` | same | `start_pc` over the `Labels` instance `sixHost` derives (through `sixHost_labels`) |
| `startMem_buf`, `startMem_args` | same | the argument buffer `[0x1000_0000, 0x1000_2000)` is in `startMem`; so are `buf + i` and `buf2 + i` for `i < 64` |
| `keccakRC_eq_lfsr`, `rodata_rc`, `rodata_bytes_lt` (E1) | `Programs/Rodata.lean` | the 24 literals `keccakRC` equal FIPS 202 §3.2.5's round constants computed by Algorithms 5 and 6; the first 24 little-endian words of the vendored `.rodata` are `keccakRC`; the vendored numbers are bytes (`decide +kernel`) |
| `startMem_getElem?_rodata`, `startMem_rc_load` (E1) | `Programs/Start.lean` | the `.rodata` bytes are in `startMem`; `Mem.loadInt startMem (0x2001c8 + 8 i) 8 = some keccakRC[i]` for `i < 24` |
| `startMem_load_rc`, `startKeccakF_rc0` (E1) | same | Kraken's `d.load (0x2001c8 + 8 i) .W64 ret` continues with `keccakRC[i]` when `d.dmem = startMem`; in `startKeccakF` the load at `0x2001c8` reads 1 |
| `rodata_label` (E1) | same | `sixImage.labels.label ".Lanon.d9de…5" = 0x2001c8`, the address of the vendored `.rodata` |

Axiom audit: `lake env lean test/d0-start/Axioms.lean` prints `[propext, Classical.choice, Quot.sound]` or a subset
(`[propext]` or none for the kernel-decided `Rodata.lean` facts) for every declaration above. That file also contains `example : ∀ E, RTotalStatement E := rTotal`, so the type of
`rTotal` is checked against the definition in `Main.lean`, not against a copy.

`RTotalStatement` is true as stated. No statement was changed and no counterexample was found.

## 2. The construction of σ in `rTotal` (DESIGN §3.7, followed)

* Registers: `regsOf (regVal s) allRegisters`, which is the `userInitVal` register file of `UserInit.lean` with the
  16 GPRs, `zmms`, `rip` and `rflags` replaced by Kraken's values. rflags is `flagWord`, which is `0x202` (bit 1, and IF
  as in `userInitVal`) with the seven tracked bits set from `status` and `df`. `flagWord_bits`, proved by `decide`
  over the 128 Boolean inputs, gives the seven `FlagsAgree` bits and the three bits `UserMode64` requires.
  `regVal_untracked` shows that every register outside `Tracked` keeps `userInitVal`.
* Memory: `insertAll (dataList l ++ codeList E hints)`, a fold of `insert`. `codeList` holds
  `(memKey (byteAddr k j), byte)` for every code byte, and `dataList l` holds `(memKey a, v)` for every pair of a list
  `l` that represents `dmem` (`exists_list_iff`). `Std.ExtHashMap` cannot be iterated, so `l` comes from a
  representative of the quotient. This uses only `Quot.ind`, by `obtain ⟨d⟩ := m` and induction on the quotient `d`; the goal is a `Prop`.
* Each key has one value (`modelList_functional`):
  * `memKey_inj`: `memKey` is injective on canonical addresses, because a canonical address is the sign extension of
    its low 48 bits. memKey is not injective in general.
  * Data addresses are canonical by hypothesis. Code addresses are canonical by `canonical_byteAddr`, from
    `Encodable` (length = `instrSize`) and `CodeFits` (`j ≤ instrSize`).
  * A data key and a code key never coincide: they would give equal addresses, and `CodeDisjoint` forbids that.
  * Two code keys at one address carry the same byte, by `CodeConsistent`.
* `getElem?_insertAll`: if a list has a single value at a key, the fold has that value there. `MemAgree` and `CodeAt`
  follow from it.
* The choice state comes from `Nonempty SailChoice.src.α`. The remaining fields are the same as in `userState`.

## 3. The start states (`Programs/Start.lean`)

`startState pc rdi rsi rdx := ⟨{ regs := { rsp := 0x7FFF_0000_7000, rdi, rsi, rdx }, dmem := startMem }, pc⟩`. All other
registers, the flags and the zmms are 0, which is Kraken's default.

`startMem = stackBytes.At 0x7FFF_0000_0000 ∪ gotBytes.At 0x207b50 ∪ bufBytes.At 0x1000_0000 ∪ rodataBytes.At 0x2001c8`:

| Region | Range | Contents |
|---|---|---|
| stack | `[0x7FFF_0000_0000, 0x7FFF_0000_8000)` | zero, except the return address `0x2015c0` (`_start`) at rsp = `0x7FFF_0000_7000`. That leaves 28 KiB below rsp (LayerSignature::read uses 1936 bytes plus its calls) and 4 KiB above it |
| GOT | `[0x207b50, 0x207b60)` | memcpy's ELF symbol value `0x2015e0`, then memset's `0x201640` (little-endian) |
| argument buffer | `[0x1000_0000, 0x1000_2000)` | zero |
| `.rodata` (E1) | `[0x2001c8, 0x2002a0)` | the 216 bytes of the ELF's `.rodata` (`vendor/leanxmss/LeanXmssElf/Rodata.lean`, sha256 of the bytes in `PROVENANCE`): the 24 Keccak round constants keccak_f loads (192 bytes), then a 24-byte table used only by a function outside the eight programs |

| State | pc (ELF start) | rdi | rsi | rdx |
|---|---|---|---|---|
| `startMemcpy` | `0x2015e0` | buf | buf+0x1000 | 64 |
| `startMemset` | `0x201640` | buf | 0 | 64 |
| `startKeccakF` | `0x204e30` | buf | 0 | 0 |
| `startUpdate` | `0x205750` | buf | buf+0x1000 | 64 |
| `startFinalize` | `0x205930` | buf+0x1000 | buf | 0 |
| `startLayerRead` | `0x205b00` | buf | buf+0x1000 | 64 |

`CodeDisjoint` is proved by a range argument per region. `six_end` (`decide +kernel`) shows that `sixImage.base` plus
the total size is `0x205eb0`. `byteAddr_toNat_lt`, a generic `[Host]` lemma, shows that every code byte lies below the
program's end when the end does not wrap; `byteAddr_toNat_ge` (E1) that a code byte of directive `k` lies at or above
the address of every directive `m ≤ k`. `sixHost`'s program starts at `0x2001c8` (`six_base`), but its first four
directives are data arrays and labels over `.rodata` and the gap below `.text` (`six_head_noInstr`), and they take
`0x2015c0 - 0x2001c8` bytes, so every code byte is at or above `0x2015c0`. `.rodata` ends at `0x2002a0 < 0x2015c0`,
and every other data address is at least `0x207b50 > 0x205eb0`. No byte of the stack, GOT or buffer is enumerated:
the data-memory facts use `mem_At_iff` and `get?_At` from Kraken's `Mem.lean`; the round-constant loads are decided
over the 216 `.rodata` bytes only (`rodata_words_load`).

## 4. Costs

Measured after round 1 with `/usr/bin/time` on `lake env lean <file>`, on a shared 48-core host with other builds running:

| File | Lines | user CPU-s | wall-s | max RSS |
|---|---|---|---|---|
| `KrakenRefinement/Statement/RTotal.lean` | 249 | 1.52 | 1.17 | 1.73 GB |
| `KrakenRefinement/Programs/Start.lean` | 417 | 9.75 | 9.63 | 2.20 GB |
| `test/d0-start/Axioms.lean` | 30 | 0.39 | 0.66 | 1.68 GB |

Check: `timeout 3600 lake build KrakenRefinement.Statement.RTotal KrakenRefinement.Programs.Start` reports
`Build completed successfully (252 jobs)`, with `Programs.Start` built in 6.1 s at the first review and 11 s after
round 1 added `start_gotSlot`, `start_gotLabel` and `start_ret` (three more `decide +kernel` over the same program). Most of `Start.lean`'s time was not
profiled per declaration. Its first two `decide +kernel` proofs (`six_end`, `start_addrOf`) run over the same `exeProg` that
`six_noWrap` already evaluates.

## 5. Modelling choices and limits

* `RTotalStatement` and `R` are universally quantified over start states. The six witnesses show only that the start
  relation is not vacuous at the functions' entry addresses (in the layout of the locally linked ELF). They are not leanVM's preconditions: the buffer sizes, the
  argument values (whether rdx is a length or unused, which pointer is `self`/`out`) and the zeroed contents are
  assumptions read off the assembly prologues, not off leanVM's specifications. No run of any program from these states
  is claimed. For example, nothing here shows that the buffers are large enough for the programs' accesses, or that a
  pointer a function loads from the (zeroed) buffer lands in the data memory.
* Stage E1 added `.rodata`. Before it, keccak_f, and every path of update, finalize and layer_read into it, got stuck
  in Kraken at the first round-constant load (`0x2001c8` was outside `startMem`), so no `Eventually` proof reaching
  past it existed from these states. Now the rip-relative addresses the six programs form are all in `startMem`: by
  inspection of the vendored code (grep for `RegOrRip.rip`), they are the round-constant label (keccak_f, twice) and the
  GOT slots of memcpy and memset (update, finalize, layer_read). `.rodata` is ordinary data memory here: Kraken's
  `dmem` has no permissions, so a store into it would succeed in Kraken and in the model's app view alike.
* The return address `0x2015c0` is the `_start` label, where directive 4, a 16-byte data array, starts (`start_ret`), so
  after a `ret` to it Kraken has no step. This is intended: the headline's postcondition is "returned to the caller".
* The GOT values are the ELF symbol values of memcpy and memset (`LeanXmssElf.Llvm.symbols`), which are the labels
  `sixImage.labels` gives them (`start_gotLabel`), stored at the slots `sixHost`'s `gotSlot` gives (`start_gotSlot`).
  If `LeanXmssElf.Llvm.gotSlots` or the symbols change, those two lemmas fail. The bytes of the ELF's `.got` section are
  not read or compared here.
* rdx is a length (64) or unused (0), not a pointer, and rsi is 0 for memset and keccak_f. `startMem_args` shows that
  every pointer argument (`buf`, `buf2`) and the 64 bytes after it lie in `startMem`. The roles of the arguments of
  update, finalize and layer_read are read off their prologues.
* `byteAddr_toNat_lt` repeats, for a general `[Host]`, the argument of the private `codeBytes_span` in
  `Programs/Layout.lean`. Merging them needs `Layout.lean`, outside this stage's file list.
* The rflags word in σ sets IF (bit 9), as `userInitVal` does. `UserMode64` does not constrain bit 9.
* `Statement.lean` (the aggregator) does not import `Statement/RTotal.lean`, because it was outside this stage's file
  list; `Programs.lean` imports `Start.lean` and `Rodata.lean` (since stages C3/D and E1), and `Headline.lean` imports
  `Start.lean`, so the default build checks both.
* The model side of the `CallGot` step (that `MemAgree` puts the GOT bytes at their keys in σ) follows from `R`, and
  through `start_R` the start states have such an `R`. No model step is executed here.
