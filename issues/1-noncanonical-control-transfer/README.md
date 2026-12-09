# Issue 1: Kraken transfers control to, and moves RSP to, non-canonical addresses

Status: CONFIRMED on both Kraken targets (proved in Lean) and in the x86isa model (executed).

**Correction (hardware test, `hw/`).** Only the branch-target half is a Kraken bug. On real
hardware (AMD Zen 4) a near `jmp`/`call`/`ret` to a non-canonical target raises #GP at the branch,
as x86isa says. A non-canonical RSP after `ret`/`pop` does **not** fault: the fault (#SS) comes on
the next stack access, which Kraken also rejects when `dmem` is canonical. So `ret_rsp_noncanonical`
is correct x86 behaviour. The `:NON-CANONICAL-STACK-ADDRESS` model errors below are x86isa being
stricter than hardware. See `hw/README.md` and DESIGN §7 I-1a/I-1b.

Kraken's `ret`, `jmp r/m`, `call r/m` (and `push`/`pop`/`call`/`ret` for RSP) take any 64-bit value.
There is no canonicity check (`Kraken/X64/Semantics.lean`, `.ret` / `.jmp` / `.call` / `.push` / `.pop`
in `Operation.interp`, the same code upstream and in the fork). x86isa raises #GP on a non-canonical
return, jump or call target. It raises a model error (`:NON-CANONICAL-STACK-ADDRESS`, `add_to_sptr`)
when RSP would become non-canonical.

## Files

| file | where it is checked | what |
|---|---|---|
| `ForkRet.lean` | kraken-refinement (kevaundray fork 6930e39c, Lean v4.36.0) | `ret_to_noncanonical_eventually`: `Eventually (step1 retExe) (pc = 0x0000800000000000) ⟨sBad, 0x20⟩`; `ret_rsp_noncanonical`: after `ret` from rsp = 0x00007ffffffffff8, rsp = 0x0000800000000000; `jmp_to_noncanonical`: `jmp *%rax` with rax = 0x0000800000000000. Each holds for every `[Layout] [Labels]`. |
| `UpstreamRet.lean` | a built copy of upstream Kraken 566929d1 (nightly-2026-09-21) | The same three, plus `ret_to_noncanonical_eventually'`, stated over `retProg.toExecutable` for a `Layout retProg` |
| `XRet.lean` | kraken-refinement's vendored, choice-generic x86isa (v4.36) | The same bytes from the related state (rip = Kraken pc = 0x20, GPRs equal, dmem bytes at `memKey`), with the setup of the satisfiability harness (UserMode64) |
| `XRet_v429.lean` | sail-x86-from-acl2/lean (v4.29) copy | The same as `XRet.lean`, on the v4.29 model |
| `repro.sh`, `repro.out` | | Command and output |

No `sorry`, no `native_decide`. `#print axioms` lists only `propext, Classical.choice, Quot.sound`.

## Rerun

`$SCRATCH` stands for the development session's scratch directory (outside the repository, not
kept); `RUN` must hold the `sat-work/` checkouts named below.

```sh
RUN=$SCRATCH/lifecycle-design
(cd /home/devops/riscv-fuzz/kraken-refinement && timeout 1200 lake build Out)   # once: root module of the vendored model
./repro.sh $RUN/sat-work/kraken $RUN/sat-work/x86lean
```

## Output (repro.out)

```
== Kraken fork 6930e39c (v4.36.0)
'ret_to_noncanonical_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
'ret_rsp_noncanonical' depends on axioms: [propext, Classical.choice, Quot.sound]
'jmp_to_noncanonical' depends on axioms: [propext, Classical.choice, Quot.sound]
== Kraken upstream 566929d1
'ret_to_noncanonical_eventually'' depends on axioms: [propext, Classical.choice, Quot.sound]
'ret_rsp_noncanonical' depends on axioms: [propext, Classical.choice, Quot.sound]
'jmp_to_noncanonical' depends on axioms: [propext, Classical.choice, Quot.sound]
== x86isa model, vendored v4.36 (needs: lake build Out)
ret, [rsp=0x1000]=0x30 (control): OK rsp=0000000000001008 rip=000000000030 ms_reg=false fault_reg=false
ret, [rsp=0x1000]=0x0000800000000000: ERROR model exception: Fault: (!!FAULT-FRESH :GP 0 :BAD-RETURN-ADDRESS TOS)
ret, rsp=0x00007ffffffffff8, [rsp]=0x20: ERROR model exception: Model error: :NON-CANONICAL-STACK-ADDRESS
jmp *%rax, rax=0x0000800000000000: ERROR model exception: Fault: (!!FAULT-FRESH :GP 0 :BAD-RETURN-ADDRESS JMP-ADDR)
call *%rax, rax=0x0000800000000000: ERROR model exception: Fault: (!!FAULT-FRESH :GP 0 :BAD-RETURN-ADDRESS CALL-RIP)
pop %rax, rsp=0x00007ffffffffff8: ERROR model exception: Model error: :NON-CANONICAL-STACK-ADDRESS
```
The v4.29 model prints the same six lines.

`call *%rax` and `pop` were run only on the x86isa side. On the Kraken side they use the same
unchecked arithmetic (`.call`: `jmp (.ofBitVec a)`; `.pop`: `rsp + w.bytesv`), but this folder
has no Lean proof for those two.

## Round 2 (2026-12-09)

Extension round 2 found 7 more vectors of the branch-target class, and no new kind:
`test/hw/s7/run.out`, cases `jmp_m_*`: the second step, a `ret` at the target of a `jmp [m]`
(rip-relative, absolute and five address-size-32 operands), where nothing was pushed. The CPU stops with
SIGSEGV, `si_code` 128, address 0 (a #GP), the model faults and Kraken returns (`doc/design/EXTEND-2.md`,
"Round 2 summary"). `ret` is in no round-2 batch.
