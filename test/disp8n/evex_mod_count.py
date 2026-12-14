"""Count the EVEX cases of a sweep-k run by address size and ModRM.mod.

Usage: python3 -I test/disp8n/evex_mod_count.py WORK/runner.in
(WORK is the directory given to test/hw/sweep-k/run.sh; column 2 of runner.in is the bytes run.)
"""
import collections
import sys

PREFIXES = (0x66, 0x67, 0xF2, 0xF3, 0x2E, 0x36, 0x3E, 0x26, 0x64, 0x65)


def main():
    count = collections.Counter()
    total = 0
    for line in open(sys.argv[1]):
        b = bytes.fromhex(line.split("\t")[1])
        i = 0
        while b[i] in PREFIXES:
            i += 1
        if b[i] != 0x62:
            continue
        total += 1
        count[(32 if 0x67 in b[:i] else 64, b[i + 5] >> 6)] += 1
    print(f"EVEX cases {total}")
    for (aw, mod), n in sorted(count.items()):
        print(f"address size {aw} mod {mod:02b}: {n}")
    print(f"mod 01 total: {sum(n for (aw, mod), n in count.items() if mod == 1)}")


if __name__ == "__main__":
    main()
