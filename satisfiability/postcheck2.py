#!/usr/bin/env python3
"""Round 2: check every run's final (R-related) state against the program's intended result,
computed independently in Python from the run's own initial state (so it works for the random
start states too). Keccak-f[1600] and the Hasher sponge are reference implementations here.

Usage: postcheck2.py <work dir>   (reads <prog>.summary.json, writes postcheck2.json)
"""
import json, os, sys
from postcheck import keccak_f, REG, RSP0, RA, HEAP, M64

RATE = 136


def norm(s):
    return {"pc": int(s["pc"], 16), **{r: int(v, 16) for r, v in zip(REG, s["regs"])},
            "zmm": [int(z, 16) for z in s["zmm"]], "mem": {int(a, 16): v for a, v in s["mem"]}}


def mem(s, a, n):
    return bytes(s["mem"][a + i] for i in range(n))


def lanes(b):
    return [int.from_bytes(b[8 * i:8 * i + 8], "little") for i in range(len(b) // 8)]


def unlanes(ls):
    return b"".join(x.to_bytes(8, "little") for x in ls)


def absorb(state, buf, pos, data):
    """Hasher::update as the Rust source does it: fill the 136-byte buffer, permute when full."""
    state, buf = bytearray(state), bytearray(buf)
    i = 0
    while i < len(data):
        k = min(RATE - pos, len(data) - i)
        buf[pos:pos + k] = data[i:i + k]
        pos += k; i += k
        if pos == RATE:
            st = lanes(bytes(state))
            for j, b in enumerate(lanes(bytes(buf))):
                st[j] ^= b
            state = bytearray(unlanes(keccak_f(st)))
            pos = 0
    return bytes(state), bytes(buf), pos


def checks(p, s0, s1):
    ret = s1["pc"] == RA and s1["rsp"] == RSP0 + 8
    callee = all(s1[r] == s0[r] for r in ("rbx", "rbp", "r12", "r13", "r14", "r15"))
    if p in ("memcpy", "corpus_memcpy", "corpus_memcpy_aligned"):
        n = s0["rdx"]
        return ret and mem(s1, s0["rdi"], n) == mem(s0, s0["rsi"], n) and s1["rax"] == s0["rdi"]
    if p == "memcpy_n0":
        return ret and s1["rax"] == s0["rdi"]
    if p in ("corpus_memset", "corpus_memset_aligned"):
        n = s0["rdx"]
        return ret and mem(s1, s0["rdi"], n) == bytes([s0["rsi"] & 0xff] * n) and s1["rax"] == s0["rdi"]
    if p == "corpus_keccak_f":
        a = s0["rdi"]
        return ret and callee and lanes(mem(s1, a, 200)) == keccak_f(lanes(mem(s0, a, 200)))
    if p in ("corpus_hasher_update", "corpus_hasher_update_absorb"):
        h, n = s0["rdi"], s0["rdx"]
        pos = int.from_bytes(mem(s0, h + 336, 8), "little")
        st, buf, pos1 = absorb(mem(s0, h, 200), mem(s0, h + 200, RATE), pos, mem(s0, s0["rsi"], n))
        return (ret and callee and s1["rax"] == h and mem(s1, h, 200) == st and
                mem(s1, h + 200, pos1) == buf[:pos1] and int.from_bytes(mem(s1, h + 336, 8), "little") == pos1)
    if p == "corpus_hasher_finalize":
        out, h = s0["rdi"], s0["rsi"]
        pos = int.from_bytes(mem(s0, h + 336, 8), "little")
        block = bytearray(mem(s0, h + 200, pos) + bytes(RATE - pos))
        block[pos] ^= 1; block[RATE - 1] ^= 0x80
        st = lanes(mem(s0, h, 200))
        for j, b in enumerate(lanes(bytes(block))):
            st[j] ^= b
        digest = unlanes(keccak_f(st))[:32]
        return ret and callee and mem(s1, out, 32) == digest and mem(s1, h, 344) == mem(s0, h, 344)
    if p == "swap":
        return s1["rax"] == s0["rbx"] and s1["rbx"] == s0["rax"]
    if p == "p2":
        return s1["rax"] == 2
    if p == "p2_jump":
        return s1["rax"] == 42
    if p == "p3":
        return s1["rdx"] == pow(2, 2 ** s0["rbx"], 1 << 64)
    if p == "p5":
        return s1["rax"] == 0
    if p == "p6":
        return s1["rax"] == s0["rax"] and s1["rsp"] == s0["rsp"]
    if p == "p7":
        return s1["rax"] == 8
    if p == "move_2_regs_to_heap":
        return (s1["r12"] == s0["rax"] and s1["r13"] == s0["rcx"] and
                mem(s1, s0["rdi"], 16) == s0["rax"].to_bytes(8, "little") + s0["rcx"].to_bytes(8, "little"))
    if p == "sib_example":
        return s1["rax"] == 42 and mem(s1, s0["rdi"] + 8 * s0["r15"], 8) == (42).to_bytes(8, "little")
    if p == "alu_mem_example":
        return s1["rcx"] == 142 and mem(s1, s0["rdx"] + 136, 8) == (42).to_bytes(8, "little")
    if p == "dynamic_stack_example":
        return s1["rax"] == 42 and s1["rbx"] == 99 and s1["rsp"] == s0["rsp"]
    if p == "sysv_inc":
        return ret and s1["rax"] == (s0["rdi"] + 1) & M64
    if p == "win64_inc":
        return ret and s1["rax"] == (s0["rcx"] + 1) & M64
    if p == "win64_spill":
        lo = (1 << 128) - 1
        return ret and s1["zmm"][1] & lo == s0["zmm"][0] & lo
    if p == "flags_mix":
        return ret and mem(s1, RSP0 - 64, 5) == mem(s0, RSP0 + 16, 5)
    return None


def main(work):
    res, bad = {}, []
    for f in sorted(os.listdir(work)):
        if not f.endswith(".summary.json"):
            continue
        j = json.load(open(os.path.join(work, f)))
        p = j["prog"]
        for r in j["runs"]:
            x = r["result"]
            if j["expect"] == "i1":
                ok = bool(x["i1"]) and x["kraken_steps"] == 1
            elif j["expect"] == "kraken-false":
                ok = x["kraken_error"] is not None and x["kraken_error"]["x86_one_step"].startswith("ok")
            else:
                ok = checks(p, norm(x["init"]), norm(x["final"]))
            res[f"{p}/{r['run']}"] = ok
            if ok is not True:
                bad.append(f"{p}/{r['run']}")
    json.dump(res, open(os.path.join(work, "postcheck2.json"), "w"), indent=1)
    vals = list(res.values())
    print(f"postconditions: {vals.count(True)} true, {vals.count(False)} false, {vals.count(None)} not defined, of {len(vals)}")
    for b in bad:
        print("  not true:", b, res[b])


if __name__ == "__main__":
    main(sys.argv[1])
