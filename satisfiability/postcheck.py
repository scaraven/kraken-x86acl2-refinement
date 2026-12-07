#!/usr/bin/env python3
"""Checks the final (related) states against each program's intended postcondition, computed
independently in Python (for keccak_f: a reference Keccak-f[1600]). The final Kraken state is
R-related to the final x86isa state (checked by run.py), so these are facts about both.

Usage: postcheck.py <work dir>
"""
import json, os, sys

REG = ["rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rsp", "rbp",
       "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]
RSP0, RA, HEAP = 0x7ffecafee1f8, 0x400800, 0x7ffe00001000
M64 = (1 << 64) - 1


def load(work, p):
    j = json.load(open(os.path.join(work, f"{p}.states.json")))
    def norm(s):
        return {"pc": int(s["pc"], 16), **{r: int(v, 16) for r, v in zip(REG, s["regs"])},
                "zmm": [int(z, 16) for z in s["zmm"]], "mem": {int(a, 16): v for a, v in s["mem"]}}
    return norm(j["init"]), norm(j["final"])


def mem(s, a, n):
    return bytes(s["mem"][a + i] for i in range(n))


def keccak_f(lanes):
    RC = [0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
          0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
          0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
          0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
          0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
          0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]
    ROT = [[0, 36, 3, 41, 18], [1, 44, 10, 45, 2], [62, 6, 43, 15, 61], [28, 55, 25, 21, 56],
           [27, 20, 39, 8, 14]]
    rol = lambda v, n: ((v << n) | (v >> (64 - n))) & M64 if n else v
    A = [[lanes[x + 5 * y] for y in range(5)] for x in range(5)]
    for rc in RC:
        C = [A[x][0] ^ A[x][1] ^ A[x][2] ^ A[x][3] ^ A[x][4] for x in range(5)]
        D = [C[(x - 1) % 5] ^ rol(C[(x + 1) % 5], 1) for x in range(5)]
        A = [[A[x][y] ^ D[x] for y in range(5)] for x in range(5)]
        B = [[0] * 5 for _ in range(5)]
        for x in range(5):
            for y in range(5):
                B[y][(2 * x + 3 * y) % 5] = rol(A[x][y], ROT[x][y])
        A = [[B[x][y] ^ ((~B[(x + 1) % 5][y]) & B[(x + 2) % 5][y]) for y in range(5)] for x in range(5)]
        A[0][0] ^= rc
    return [A[i % 5][i // 5] for i in range(25)]


def checks(p, s0, s1):
    ret = s1["pc"] == RA and s1["rsp"] == RSP0 + 8
    if p in ("memcpy",):
        return ret and mem(s1, HEAP, 13) == mem(s0, HEAP + 0x100, 13) and s1["rax"] == HEAP
    if p == "memcpy_n0":
        return ret and s1["rax"] == HEAP
    if p == "corpus_memcpy":
        return ret and mem(s1, HEAP, 21) == mem(s0, HEAP + 0x101, 21) and s1["rax"] == HEAP
    if p == "corpus_memcpy_aligned":
        return ret and mem(s1, HEAP, 24) == mem(s0, HEAP + 0x100, 24) and s1["rax"] == HEAP
    if p == "corpus_memset":
        return ret and mem(s1, HEAP + 3, 19) == bytes([0xa5] * 19) and s1["rax"] == HEAP + 3
    if p == "corpus_memset_aligned":
        return ret and mem(s1, HEAP, 32) == bytes([0x5a] * 32) and s1["rax"] == HEAP
    if p == "corpus_keccak_f":
        lanes0 = [int.from_bytes(mem(s0, HEAP + 8 * i, 8), "little") for i in range(25)]
        lanes1 = [int.from_bytes(mem(s1, HEAP + 8 * i, 8), "little") for i in range(25)]
        callee = all(s1[r] == s0[r] for r in ("rbx", "rbp", "r12", "r13", "r14", "r15"))
        return ret and callee and lanes1 == keccak_f(lanes0)
    if p == "swap":
        return s1["rax"] == s0["rbx"] and s1["rbx"] == s0["rax"]
    if p == "p2":
        return s1["rax"] == 2
    if p == "p2_jump":
        return s1["rax"] == 42
    if p == "p3":
        return s1["rdx"] == 2 ** (2 ** 3)
    if p == "p5":
        return s1["rax"] == 0
    if p == "p6":
        return s1["rax"] == s0["rax"] and s1["rsp"] == s0["rsp"]
    if p == "p7":
        return s1["rax"] == 8
    if p == "move_2_regs_to_heap":
        return s1["r12"] == s0["rax"] and s1["r13"] == s0["rcx"]
    if p == "sib_example":
        return s1["rax"] == 42 and mem(s1, HEAP + 24, 8) == (42).to_bytes(8, "little")
    if p == "alu_mem_example":
        return s1["rcx"] == 142
    if p == "dynamic_stack_example":
        return s1["rax"] == 42 and s1["rbx"] == 99 and s1["rsp"] == s0["rsp"]
    if p in ("sysv_inc", "win64_inc"):
        return ret and s1["rax"] == 42
    if p == "win64_spill":
        lo = (1 << 128) - 1
        return ret and s1["zmm"][1] & lo == s0["zmm"][0] & lo
    if p == "flags_mix":
        return ret and mem(s1, RSP0 - 64, 5) == mem(s0, RSP0 + 16, 5)
    return None


def main(work):
    res = {}
    for f in sorted(os.listdir(work)):
        if f.endswith(".states.json"):
            p = f[: -len(".states.json")]
            s0, s1 = load(work, p)
            res[p] = checks(p, s0, s1)
            print(f"{p:24s} postcondition {res[p]}")
    json.dump(res, open(os.path.join(work, "postcheck.json"), "w"), indent=1)


if __name__ == "__main__":
    main(sys.argv[1])
