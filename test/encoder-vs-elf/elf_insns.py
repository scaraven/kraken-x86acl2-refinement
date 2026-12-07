#!/usr/bin/env python3
"""Extract from a linked x86-64 ELF what Check.lean needs, as JSON on stdout:
  funcs:  every .text function symbol with the address and bytes of each instruction in it
          (llvm-objdump instruction boundaries);
  labels: values of labels the eight Kraken programs reference but do not define: the
          function symbols, and the Keccak round-constant table `.Lanon.d9de...5` (a local
          rodata symbol the linker drops; found by its contents);
  got:    the GOT slots of `memcpy` and `memset` (the .got words holding their addresses).

Usage: elf_insns.py ELF LLVM_OBJDUMP
"""
import json, re, struct, subprocess, sys

elf, objdump = sys.argv[1:3]


def run(*args):
    return subprocess.run(args, capture_output=True, text=True, check=True).stdout


syms = {}
for line in run(objdump, "-t", elf).splitlines():
    m = re.match(r"^([0-9a-f]{16}) .{7} (\S+)\s+([0-9a-f]{16}) (?:\.hidden )?(\S+)$", line)
    if m and m.group(2) == ".text":
        syms[m.group(4)] = (int(m.group(1), 16), int(m.group(3), 16))

insns = []
for line in run(objdump, "-d", "-j", ".text", elf).splitlines():
    m = re.match(r"^\s*([0-9a-f]+):\s((?:[0-9a-f]{2} ?)+) *(\t|$)", line)
    if m:
        insns.append((int(m.group(1), 16), m.group(2).replace(" ", "")))

funcs = [{"name": n, "start": s, "size": z, "insns": [[a, h] for a, h in insns if s <= a < s + z]}
         for n, (s, z) in sorted(syms.items(), key=lambda kv: kv[1][0])]


def section(name):
    for l in run(objdump, "-h", elf).splitlines():
        f = l.split()
        if len(f) > 3 and f[1] == name:
            data = subprocess.run(["objcopy", "-O", "binary", f"--only-section={name}", elf,
                                   "/dev/stdout"], capture_output=True, check=True).stdout
            return int(f[3], 16), data
    raise SystemExit(f"no section {name}")


# Keccak-f[1600] round constants (FIPS 202), little-endian.
RC = [0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
      0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
      0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
      0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
      0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
      0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]
ro_vma, ro = section(".rodata")
off = ro.find(struct.pack("<24Q", *RC))
assert off >= 0 and ro.find(struct.pack("<24Q", *RC), off + 1) < 0, "round constants not found once"

got_vma, got = section(".got")
slots = {}
for name in ("memcpy", "memset"):
    words = [struct.unpack_from("<Q", got, i)[0] for i in range(0, len(got), 8)]
    hits = [i for i, w in enumerate(words) if w == syms[name][0]]
    assert len(hits) == 1, f"GOT slot of {name}: {hits}"
    slots[name] = got_vma + 8 * hits[0]

labels = {n: a for n, (a, _) in syms.items()}
labels[".Lanon.d9de0f74e5092ce4fc2069d197adfd4c.5"] = ro_vma + off
json.dump({"labels": labels, "got": slots, "funcs": funcs}, sys.stdout)
