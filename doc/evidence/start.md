# Stage D0: the start relation is satisfiable for the six programs

This closes item 4 of `doc/evidence/programs.md` §6 on the Kraken side: the start state's data memory holds the GOT
slots, and `R` holds for concrete start states of the six encodable programs on `sixHost`.

## 1. What is proved (standard axioms only)

| Declaration | File | Statement |
|---|---|---|
| `rTotal (E : Encoder) : RTotalStatement E` | `KrakenRefinement/Statement/RTotal.lean` | `RTotalStatement` exactly as defined in `Statement/Main.lean`, for every encoder |
| `startMem_range` | `KrakenRefinement/Programs/Start.lean` | every address of `startMem` is in `[0x205eb0, 2^47)` |
| `six_byteAddr_lt` | same | every code byte of `sixHost` (any hints) is below `0x205eb0` |
| `startMem_canonical`, `startMem_codeDisjoint` | same | the `rTotal` hypotheses on the data memory |
| `start_pc` | same | `start<p>.pc = sixImage.labels.label <p>Fn.entry`, for the six programs |
| `start_addrOf` | same | `start<p>.pc = Host.addrOf k` under `sixHost`, where `k` is the index of `six_<p>_infix` (7, 40, 84, 702, 811, 897) |
| `startState_R`, `start_R` | same | `∃ σ, @R _ sixHost Enc.enc (fun _ => {}) start<p> σ` for each of the six, for every `SailChoice` with `Nonempty SailChoice.src.α` |
| `startMem_got_load`, `start_got` | same | `Mem.loadInt dmem 0x207b50 8 = some 0x2015e0` and `Mem.loadInt dmem 0x207b58 8 = some 0x201640` in every start state |
| `startMem_load_got` | same | `(d.load 0x207b50 .W64 ret).All P ↔ (ret 0x2015e0 d).All P` (and the same for `0x207b58`) when `d.dmem = startMem`, which is the Kraken side of the `CallGot` step |
| `startMem_ret_load` | same | the return address `0x2015c0` is the 8-byte value at rsp |

Axiom audit: `lake env lean test/d0-start/Axioms.lean` prints `[propext, Classical.choice, Quot.sound]` for all eleven
declarations above. That file also contains `example : ∀ E, RTotalStatement E := rTotal`, so the type of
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
  representative of the quotient. This uses only `Quot.ind` through `ExtDHashMap.inductionOn`; the goal is a `Prop`.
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

`startMem = stackBytes.At 0x7FFF_0000_0000 ∪ gotBytes.At 0x207b50 ∪ bufBytes.At 0x1000_0000`:

| Region | Range | Contents |
|---|---|---|
| stack | `[0x7FFF_0000_0000, 0x7FFF_0000_8000)` | zero, except the return address `0x2015c0` (`_start`) at rsp = `0x7FFF_0000_7000`. That leaves 28 KiB below rsp (LayerSignature::read uses 1936 bytes plus its calls) and 4 KiB above it |
| GOT | `[0x207b50, 0x207b60)` | memcpy's ELF symbol value `0x2015e0`, then memset's `0x201640` (little-endian) |
| argument buffer | `[0x1000_0000, 0x1000_2000)` | zero |

| State | pc (ELF start) | rdi | rsi | rdx |
|---|---|---|---|---|
| `startMemcpy` | `0x2015e0` | buf | buf+0x1000 | 64 |
| `startMemset` | `0x201640` | buf | 0 | 64 |
| `startKeccakF` | `0x204e30` | buf | 0 | 0 |
| `startUpdate` | `0x205750` | buf | buf+0x1000 | 64 |
| `startFinalize` | `0x205930` | buf+0x1000 | buf | 0 |
| `startLayerRead` | `0x205b00` | buf | buf+0x1000 | 64 |

`CodeDisjoint` is proved by a range argument. `six_end` (`decide +kernel`) shows that `sixImage.base` plus the total
size is `0x205eb0`. `byteAddr_toNat_lt`, a generic `[Host]` lemma, shows that every code byte lies below the
program's end when the end does not wrap. Every data address is at least `0x207b50 > 0x205eb0`. No byte of `startMem`
is enumerated: the data-memory facts use `mem_At_iff` and `get?_At` from Kraken's `Mem.lean`.

## 4. Costs

Measured with `/usr/bin/time` on `lake env lean <file>`, on a shared 48-core host with other builds running:

| File | Lines | user CPU-s | wall-s | max RSS |
|---|---|---|---|---|
| `KrakenRefinement/Statement/RTotal.lean` | 246 | 1.52 | 1.12 | 1.72 GB |
| `KrakenRefinement/Programs/Start.lean` | 330 | 6.16 | 6.05 | 2.19 GB |
| `test/d0-start/Axioms.lean` | 21 | 0.36 | 0.62 | 1.68 GB |

Check: `timeout 3600 lake build KrakenRefinement.Statement.RTotal KrakenRefinement.Programs.Start` reports
`Build completed successfully (252 jobs)`, with `Programs.Start` built in 6.1 s. Most of `Start.lean`'s time was not
profiled per declaration. Its two `decide +kernel` proofs (`six_end`, `start_addrOf`) run over the same `exeProg` that
`six_noWrap` already evaluates.

## 5. Modelling choices and limits

* `RTotalStatement` and `R` are universally quantified over start states. The six witnesses show only that the start
  relation is not vacuous for the real entry points. They are not leanVM's preconditions: the buffer sizes, the
  argument values (whether rdx is a length or unused, which pointer is `self`/`out`) and the zeroed contents are
  assumptions read off the assembly prologues, not off leanVM's specifications. No run of any program from these states
  is claimed. For example, nothing here shows that the buffers are large enough for the programs' accesses.
* The return address `0x2015c0` lies over a gap of `sixHost`, so after a `ret` to it Kraken has no step. This is
  intended: the headline's postcondition is "returned to the caller".
* The GOT values are the ELF symbol values of memcpy and memset (`LeanXmssElf.Llvm.symbols`). The bytes of the ELF's
  `.got` section are not read or compared here.
* The rflags word in σ sets IF (bit 9), as `userInitVal` does. `UserMode64` does not constrain bit 9.
* `Statement.lean` (the aggregator) does not import `Statement/RTotal.lean`, and `Programs.lean` does not import
  `Start.lean`, because those files are outside this stage's file list. The check builds both modules by name.
* The model side of the `CallGot` step (that `MemAgree` puts the GOT bytes at their keys in σ) follows from `R`, and
  through `start_R` the start states have such an `R`. No model step is executed here.
