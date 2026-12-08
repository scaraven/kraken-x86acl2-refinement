#!/usr/bin/env python3
"""Vendor the ELF facts of the eight leanXMSS functions as a Lean module.

Reads a linked x86-64 ELF of leanVM's signatures-x86_64.s (built as test/encoder-vs-elf/run.sh
builds `xmss_llvm`) through test/encoder-vs-elf/elf_insns.py (llvm-objdump instruction
boundaries, the Keccak round-constant label, the GOT slots of memcpy/memset), and writes:

  OUTDIR/LeanXmssElf/Llvm.lean: for each of the eight functions its start address and every
    instruction's (address, bytes); every label value the eight programs may reference (the
    .text function symbols and the round-constant table); the GOT slots.
  OUTDIR/LeanXmssElf/Rodata.lean: the address and bytes of the ELF's `.rodata` section (read
    from the ELF's section headers here, not through llvm-objdump). The six programs of
    `sixHost` load from it only through the Keccak round-constant label.
  OUTDIR/LeanXmssElf/PROVENANCE: sha256 of the ELF (with `--gen 3a20`: of its loadable image,
    `llvm-objcopy -O binary`, not of the file), of the JSON, of the two Lean files and of the
    `.rodata` bytes, the llvm-objdump version, the command.

Nothing here decides a layout: KrakenRefinement/Programs/Layout.lean walks each Kraken program
over these instructions (as test/encoder-vs-elf/Check.lean does) inside the kernel.

With `--gen 3a20` it does the same for the six functions of leanVM PR #990's head 3a2085219b
(xmss_verify with its five callees) in an ELF built by scripts/leanvm-elf.sh (leanVM's own link
recipe), writing OUTDIR/LeanXmss3a20Elf/{Elf,Rodata}.lean (namespaces `LeanXmss3a20Elf.Elf`,
`LeanXmss3a20Elf.Rodata`) and its PROVENANCE.

Usage: import-leanxmss.py ELF OUTDIR [LLVM_OBJDUMP] [--gen 3a20]
"""
import hashlib
import json
import os
import struct
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)
ELF_INSNS = os.path.join(REPO, "test", "encoder-vs-elf", "elf_insns.py")
DEFAULT_OBJDUMP = os.path.expanduser(
    "~/.rustup/toolchains/nightly-2026-10-03-x86_64-unknown-linux-gnu/lib/rustlib/"
    "x86_64-unknown-linux-gnu/bin/llvm-objdump")

# The eight programs: Lean name used in Layout.lean, ELF symbol (= the program's first label).
FUNCS = [
    ("memcpy", "memcpy"),
    ("memset", "memset"),
    ("xmssVerify", "xmss_verify"),
    ("keccakF", "_RNvCsndc0WgnAaH_9keccak2568keccak_f"),
    ("update", "_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update"),
    ("finalize", "_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize"),
    ("layerRead", "_RNvMs_NtCs7Pyp4CbMBld_9lean_xmss6schemeNtB4_14LayerSignature4read"),
    ("wotsLeaf", "_RNvNtCs7Pyp4CbMBld_9lean_xmss4wots9wots_leaf"),
]


# Per generation: Lean namespace root, module name of the instruction facts, the functions, the
# ELF's description for the generated headers, and how it was built.
GENS = {
    "ae850bda": {
        "root": "LeanXmssElf", "mod": "Llvm", "funcs": FUNCS, "what": "eight",
        "elf": "the LLVM-built ELF `xmss_llvm`",
        "built": ["ELF: xmss_llvm", "  built by test/encoder-vs-elf/run.sh (LLVM 23.1.1 MC via rustc 1.99.1 global_asm!,",
                  "  rust-lld --no-relax) from leanVM ae850bda signatures-x86_64.s"],
        "outname": "vendor/leanxmss",
        "image": False,
    },
    "3a20": {
        "root": "LeanXmss3a20Elf", "mod": "Elf", "funcs": FUNCS[:6], "what": "six",
        "elf": "the ELF `xmss_x86_64` built by leanVM's recipe (`scripts/leanvm-elf.sh`)",
        "built": ["ELF: xmss_x86_64", "  built by scripts/leanvm-elf.sh (leanVM 3a2085219b run/xmss-check.sh `link_xmss_elf x86_64",
                  "  -Wa,-mrelax-relocations=no`: clang 23.1.1, llvm-objcopy, rust-lld --no-relax) from leanVM",
                  "  3a2085219b signatures-x86_64.s; tool versions and hashes in ELF-PROVENANCE"],
        "outname": "vendor/leanxmss3a20",
        # Name the ELF by its loadable image: the file's sha256 depends on the directory
        # scripts/leanvm-elf.sh ran from (clang's DW_AT_comp_dir), the image's does not.
        "image": True,
    },
}


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def lean_str(s):
    assert all(c.isalnum() or c in "._$" for c in s), s
    return '"' + s + '"'


def elf_section(data, name):
    """(sh_addr, bytes) of the PROGBITS section `name` of a little-endian ELF64 file."""
    assert data[:4] == b"\x7fELF" and data[4] == 2 and data[5] == 1, "not a little-endian ELF64"
    shoff, = struct.unpack_from("<Q", data, 0x28)
    shentsize, shnum, shstrndx = struct.unpack_from("<HHH", data, 0x3a)

    def sh(i):
        # sh_name, sh_type, sh_flags, sh_addr, sh_offset, sh_size
        return struct.unpack_from("<IIQQQQ", data, shoff + i * shentsize)

    stroff = sh(shstrndx)[4]
    hits = []
    for i in range(shnum):
        nm, typ, _, addr, off, size = sh(i)
        end = data.index(b"\0", stroff + nm)
        if data[stroff + nm:end].decode() == name:
            assert typ == 1, f"{name} is not PROGBITS"
            hits.append((addr, data[off:off + size]))
    assert len(hits) == 1, f"{len(hits)} sections named {name}"
    return hits[0]


def image_sha256(elf, objdump):
    """sha256 of the ELF's loadable image (`llvm-objcopy -O binary`, the llvm-objcopy beside
    llvm-objdump): every allocated section, independent of the debug sections."""
    objcopy = os.path.join(os.path.dirname(objdump), "llvm-objcopy")
    with tempfile.TemporaryDirectory() as t:
        img = os.path.join(t, "image")
        subprocess.run([objcopy, "-O", "binary", elf, img], check=True)
        return sha256(open(img, "rb").read())


def rodata_lean(elf_id, addr, ro, g):
    out = ["/-!\n# The `.rodata` section of the ELF (generated, do not edit)\n",
           f"Generated by `scripts/import-leanxmss.py` from {g['elf']}",
           f"({elf_id}); see `PROVENANCE` beside this file. The bytes",
           "are read from the ELF's section headers (`sh_addr`, `sh_offset`, `sh_size` of `.rodata`).",
           "-/\n", f"namespace {g['root']}.Rodata\n",
           "/-- The virtual address of `.rodata`. -/", f"def start : Nat := {addr:#x}\n",
           f"/-- The {len(ro)} bytes of `.rodata`, in address order. -/",
           "def bytes : List Nat := ["]
    rows = [", ".join(f"0x{b:02x}" for b in ro[i:i + 16]) for i in range(0, len(ro), 16)]
    out.append(",\n".join("  " + r for r in rows))
    out.append("]\n")
    out.append(f"end {g['root']}.Rodata")
    return "\n".join(out) + "\n"


def main():
    args = sys.argv[1:]
    gen = "ae850bda"
    if "--gen" in args:
        i = args.index("--gen")
        gen = args[i + 1]
        del args[i:i + 2]
    if len(args) not in (2, 3) or gen not in GENS:
        sys.exit(__doc__)
    g = GENS[gen]
    elf, outdir = args[0], args[1]
    objdump = args[2] if len(args) == 3 else DEFAULT_OBJDUMP
    raw = subprocess.run([sys.executable, "-I", ELF_INSNS, elf, objdump],
                         capture_output=True, check=True).stdout
    d = json.loads(raw)
    funcs = {f["name"]: f for f in d["funcs"]}
    elf_bytes = open(elf, "rb").read()
    if g["image"]:
        elf_id = f"loadable image sha256 `{image_sha256(elf, objdump)}`"
    else:
        elf_id = f"sha256 `{sha256(elf_bytes)}`"
    out = []
    w = out.append
    w(f"/-!\n# ELF facts of the {g['what']} leanXMSS functions (generated, do not edit)\n")
    w(f"Generated by `scripts/import-leanxmss.py` from {g['elf']}")
    w(f"({elf_id}); see `PROVENANCE` beside this file.")
    w("Addresses are virtual addresses; bytes are as llvm-objdump splits them into instructions.\n-/\n")
    w(f"namespace {g['root']}.{g['mod']}\n")
    for lean, sym in g["funcs"]:
        f = funcs[sym]
        assert f["insns"] and f["insns"][0][0] == f["start"], sym
        w(f"/-- ELF symbol `{sym}`. -/")
        w(f"def {lean}Start : Nat := {f['start']:#x}\n")
        w(f"/-- Every instruction of `{sym}` (llvm-objdump boundaries): address and bytes. -/")
        w(f"def {lean}Insns : List (Nat × List Nat) := [")
        rows = []
        for a, h in f["insns"]:
            bs = ", ".join(f"0x{h[i:i + 2]}" for i in range(0, len(h), 2))
            rows.append(f"  ({a:#x}, [{bs}])")
        w(",\n".join(rows))
        w("]\n")
    labels = sorted(d["labels"].items(), key=lambda kv: (kv[1], kv[0]))
    w(f"/-- The value of every label the {g['what']} programs may reference without defining it: the\n"
      "`.text` function symbols and the Keccak round-constant table, sorted by address. -/")
    w("def symbols : List (String × Nat) := [")
    w(",\n".join(f"  ({lean_str(k)}, {v:#x})" for k, v in labels))
    w("]\n")
    w("/-- The GOT slots: the `.got` word holding each function's address. -/")
    w("def gotSlots : List (String × Nat) := [")
    w(",\n".join(f"  ({lean_str(k)}, {v:#x})" for k, v in sorted(d["got"].items())))
    w("]\n")
    w(f"end {g['root']}.{g['mod']}")
    text = "\n".join(out) + "\n"
    od = os.path.join(outdir, g["root"])
    os.makedirs(od, exist_ok=True)
    with open(os.path.join(od, g["mod"] + ".lean"), "w") as fh:
        fh.write(text)
    ro_addr, ro = elf_section(elf_bytes, ".rodata")
    rc = d["labels"][".Lanon.d9de0f74e5092ce4fc2069d197adfd4c.5"]
    assert ro_addr <= rc and rc + 192 <= ro_addr + len(ro), "round constants outside .rodata"
    ro_text = rodata_lean(elf_id, ro_addr, ro, g)
    with open(os.path.join(od, "Rodata.lean"), "w") as fh:
        fh.write(ro_text)
    ver = subprocess.run([objdump, "--version"], capture_output=True, text=True).stdout
    ver = next((l.strip() for l in ver.splitlines() if "version" in l.lower()), "unknown")
    with open(os.path.join(od, "PROVENANCE"), "w") as fh:
        if g["image"]:
            fh.write(f"{g['built'][0]}, {elf_id.replace('`', '')} (llvm-objcopy -O binary; the file's own\n"
                     "  sha256 depends on the build directory and is not recorded here)\n")
        else:
            fh.write(f"{g['built'][0]}, sha256 {sha256(elf_bytes)}\n")
        for line in g["built"][1:]:
            fh.write(line + "\n")
        fh.write(f"elf_insns.py JSON sha256: {sha256(raw)}\n")
        fh.write(f"llvm-objdump: {ver}\n")
        fh.write(f"command: scripts/import-leanxmss.py <ELF> {g['outname']} [LLVM_OBJDUMP]"
                 f"{'' if gen == 'ae850bda' else ' --gen ' + gen}\n")
        fh.write(f"{g['mod']}.lean sha256: {sha256(text.encode())}\n")
        fh.write(f".rodata: sh_addr {ro_addr:#x}, {len(ro)} bytes, sha256 {sha256(ro)}\n")
        fh.write(f"Rodata.lean sha256: {sha256(ro_text.encode())}\n")
    print(f"wrote {os.path.join(od, g['mod'] + '.lean')} and Rodata.lean")


if __name__ == "__main__":
    main()
