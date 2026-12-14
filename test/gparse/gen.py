#!/usr/bin/env python3
"""Gate G-parse generator: AT&T x86-64 assembler text from a grammar, with lexical variation.

Usage: gen.py SEED N OUT        writes OUT/cases.jsonl (N cases)

Each case is one line of text `text`. The generator draws an abstract instruction (a Kraken
`syntax` rule of `Kraken/X64/Parser/Syntax.lean` with operands, or an assembler spelling of
one) and renders it three times:
  text    with the drawn lexical axes (number bases and leading zeros, `_`, signs, case,
          whitespace, comments, alternative spellings, memory-operand spellings, directives);
  canon   the same meaning (as GNU as reads `text`) in the plain spelling Kraken's printer uses:
          lower case, decimal numbers, explicit `$`, one space; `null` when Kraken has no
          syntax for the meaning (a segment override, `.byte`, ...);
  kcanon  only where the generator predicts that Kraken reads `text` differently from the
          assemblers (a leading-zero literal: Kraken reads `010` as 10, GNU as and LLVM MC as
          8): the plain spelling of Kraken's predicted reading.
`tags` name the axes and the family (for the per-rule tallies of classify.py); `k` is the
case's offset inside its section (as in G-enc). The labels a case may name are its own
`cN_b` (before it), `cN_f` (after it), `cN_l` (defined by the case), `farL` (another section)
and `ext` (a GOT slot). The output depends on SEED and N only (own xorshift64* PRNG).
"""
import json
import os
import sys

MASK = (1 << 64) - 1


class Rng:
    def __init__(self, seed):
        self.x = (seed | 1) & MASK

    def next(self):
        x = self.x
        x ^= x >> 12
        x ^= (x << 25) & MASK
        x ^= x >> 27
        self.x = x
        return (x * 0x2545F4914F6CDD1D) & MASK

    def rand(self, n):
        return self.next() % max(n, 1)

    def chance(self, p):  # percent
        return self.rand(1000) < int(p * 10)

    def pick(self, xs):
        return xs[self.rand(len(xs))]

    def wpick(self, pairs):
        tot = sum(w for w, _ in pairs)
        r = self.rand(tot)
        for w, v in pairs:
            if r < w:
                return v
            r -= w
        return pairs[-1][1]


# ---------------------------------------------------------------- registers

R64 = ["rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rsp", "rbp"] + [f"r{i}" for i in range(8, 16)]
R32 = ["eax", "ebx", "ecx", "edx", "esi", "edi", "esp", "ebp"] + [f"r{i}d" for i in range(8, 16)]
R16 = ["ax", "bx", "cx", "dx", "si", "di", "sp", "bp"] + [f"r{i}w" for i in range(8, 16)]
R8 = ["al", "bl", "cl", "dl", "sil", "dil", "spl", "bpl"] + [f"r{i}b" for i in range(8, 16)]
R8H = ["ah", "bh", "ch", "dh"]
REGS = {8: R8, 16: R16, 32: R32, 64: R64}
SUF = {8: "b", 16: "w", 32: "l", 64: "q"}
SUFFIXED = {"add", "adc", "sub", "sbb", "mov", "movabs", "xor", "and", "or", "cmp", "test", "btc",
            "mul", "neg", "dec", "inc", "not", "imul", "shl", "sal", "shr", "sar", "rol", "ror",
            "rcl", "rcr", "shld", "shrd", "push", "pop", "xchg", "bt", "bts"}
CCS = ["o", "no", "z", "e", "nz", "ne", "b", "c", "nae", "ae", "nc", "nb", "a", "nbe", "be", "na",
       "s", "ns", "p", "pe", "np", "po", "l", "nge", "ge", "nl", "le", "ng", "g", "nle"]

INTERESTING = [0, 1, -1, 2, 3, 5, 7, 8, 9, 10, 15, 16, 17, 31, 32, 63, 64, 100, 127, -128, 128,
               -129, 255, 256, -256, 4096, 32767, -32768, 32768, 65535, 65536, 2 ** 31 - 1,
               -2 ** 31, 2 ** 31, 2 ** 32 - 1, 2 ** 32, -2 ** 32, 2 ** 63 - 1, -2 ** 63,
               0x12345678, -0x12345678, 0x123456789abcdef, 0xfffffff0, -16, 0o777, 0o10, 0o17]


class Line:
    """Three parallel renderings (text, canon, kcanon) and tags."""

    def __init__(self, g):
        self.g = g
        self.t, self.c, self.k = [], [], []
        self.tags = []
        self.canon_ok = True
        self.kdiff = False
        self.nosfx = None  # (piece index, default suffix) of a suffix-less mnemonic
        self.sized = False  # a general register operand fixes the operand width

    def add(self, t, c=None, k=None):
        c = t if c is None else c
        self.t.append(t)
        self.c.append(c)
        self.k.append(c if k is None else k)

    def tag(self, x):
        if x not in self.tags:
            self.tags.append(x)

    def nocanon(self, why):
        self.canon_ok = False
        self.tag("nokraken:" + why)

    # whitespace
    def sp(self):  # between mnemonic and operands
        g = self.g.r
        s = g.wpick([(80, " "), (12, "\t"), (5, "   "), (3, " \t")])
        if s != " ":
            self.tag("ws:mnem-sep")
        self.add(s, " ")

    def comma(self):
        g = self.g.r
        before = g.wpick([(93, ""), (7, " ")])
        after = g.wpick([(72, " "), (16, ""), (6, "\t"), (6, "  ")])
        if before or after != " ":
            self.tag("ws:comma")
        self.add(before + "," + after, ", ")

    def inner(self):  # inside parentheses
        if self.g.r.chance(4):
            self.tag("ws:paren")
            self.add(" ", "")

    # numbers
    def num(self, v, ctx="imm", styles=None):
        g = self.g.r
        st = styles or g.wpick([(56, "dec"), (14, "hex"), (4, "HEX"), (6, "oct"), (4, "bin"),
                                (3, "under"), (3, "0o"), (2, "plus"), (2, "spaced"), (1, "char"),
                                (2, "expr"), (1, "bad8"), (1, "tilde"), (1, "hexu")])
        a = abs(v)
        neg = "-" if v < 0 else ""
        cs = str(v)
        ks = None
        if st == "hex":
            t = f"{neg}0x{a:x}"
        elif st == "HEX":
            t = f"{neg}0X{a:X}"
        elif st == "hexu":
            t = f"{neg}0x{a:X}"
        elif st == "oct" and 0 < a < 2 ** 32:
            digs = f"{a:o}"
            t = f"{neg}0{digs}"
            kv = int(digs, 10) * (-1 if v < 0 else 1)
            ks = str(kv)
            if kv != v:
                self.kdiff = True
                self.tag(f"num:octal({ctx})")
            else:
                self.tag("num:octal-same")
        elif st == "bin":
            t = f"{neg}0b{a:b}"
        elif st == "under" and a >= 10:
            d = str(a)
            t = neg + d[0] + "_" + d[1:]
            self.tag("num:underscore")
        elif st == "0o":
            t = f"{neg}0o{a:o}"
            self.tag("num:0o")
        elif st == "plus" and v >= 0:
            t = f"+{a}"
            self.tag("num:plus")
        elif st == "spaced" and v < 0:
            t = f"- {a}"
            self.tag("num:spaced-minus")
        elif st == "char" and 33 <= v <= 126 and chr(v) not in "'\\\"#;":
            t = f"'{chr(v)}'"
            self.tag("num:char")
        elif st == "expr" and a < 2 ** 31:
            b = g.rand(100)
            forms = [f"({v - b}+{b})", f"{v - b}+{b}", f"({v})"]
            if self.t and self.t[-1].endswith(("+", "-")):
                forms = [forms[0], forms[2]]  # after a binary operator the sum needs parentheses
            t = g.pick(forms)
            self.tag("num:expr")
        elif st == "bad8" and v > 0 and any(ch in str(v) for ch in "89"):
            t = "0" + str(v)
            ks = str(v)
            self.tag("num:bad-octal")
        elif st == "tilde" and a < 2 ** 31:
            t = f"~{~v}"
            self.tag("num:tilde")
        else:
            t = str(v)
        if st in ("hex", "HEX", "hexu"):
            self.tag("num:hex")
        if st == "bin":
            self.tag("num:bin")
        self.add(t, cs, ks)

    def mnem(self, kw):
        g = self.g.r
        r = g.rand(100)
        if r < 4:
            self.tag("case:mnem-upper")
            self.add(kw.upper(), kw)
        elif r < 5:
            self.tag("case:mnem-mixed")
            self.add(kw[0].upper() + kw[1:], kw)
        else:
            self.add(kw)

    def reg(self, name):
        g = self.g.r
        if name in R64 + R32 + R16 + R8 + R8H:
            self.sized = True
        r = g.rand(1000)
        if r < 25:
            self.tag("case:reg-upper")
            self.add("%" + name.upper(), "%" + name)
        elif r < 30:
            self.tag("ws:percent")
            self.add("% " + name, "%" + name)
        else:
            self.add("%" + name)

    def render(self):
        if self.nosfx is not None and not self.sized:
            # GNU as and LLVM MC default a suffix-less instruction without a register operand
            # to `l` (`q` for push/pop); the canonical text spells the suffix
            i, d = self.nosfx
            self.c[i] += d
            self.k[i] += d
            self.tag("form:nosuffix-default")
        t = "".join(self.t)
        c = "".join(self.c).strip() if self.canon_ok else None
        k = "".join(self.k).strip() if (self.canon_ok and self.kdiff) else None
        return t, c, k


class Gen:
    def __init__(self, seed):
        self.r = Rng(seed)

    # ---------------------------------------------------------------- operands
    def imm_value(self, w):
        g = self.r
        bits = {8: 8, 16: 16, 32: 32, 64: 32}[w]
        if g.chance(3):
            return g.pick([2 ** bits, -(2 ** (bits - 1)) - 1, 2 ** 40, 2 ** 63 - 1, 2 ** 64 - 1]), True
        lo, hi = -(2 ** (bits - 1)), 2 ** bits - 1
        c = g.rand(4)
        if c == 0:
            v = g.pick([x for x in INTERESTING if lo <= x <= hi])
        elif c == 1:
            v = g.rand(256) - 128
        elif c == 2:
            v = g.rand(64)
        else:
            v = lo + g.rand(hi - lo + 1)
        return v, False

    def imm(self, L, n, w, sym=True, mov64=False):
        g = self.r
        if sym and g.chance(30):
            L.add("$")
            self.symconst(L, n, imm=True)
            return
        if mov64 and g.chance(30):
            v = g.pick([2 ** 63 - 1, -2 ** 63, 0x123456789abcdef, 2 ** 32, 2 ** 64 - 1,
                        g.rand(2 ** 64) - 2 ** 63])
            L.tag("imm:64")
        else:
            v, over = self.imm_value(w)
            if over:
                L.tag("imm:oversize")
        L.add("$")
        L.num(v, "imm")

    def symconst(self, L, n, imm=False):
        """A label constant in one of Kraken's `x64_const` shapes, or an assembler-only one."""
        g = self.r
        c = g.rand(12)
        if c >= 8:  # weigh up the label ± number and label difference shapes
            c = [1, 2, 3, 5][c - 8]
        if c == 0:
            L.add("farL")
        elif c in (1, 2):
            L.add("farL" + g.pick(["+", "-"]))
            L.num(g.rand(64), "symoff")
        elif c == 3:
            L.add(f"c{n}_f-c{n}_b")
        elif c == 4:
            L.add(f"c{n}_f")
        elif c == 5:
            L.add(f"c{n}_f - c{n}_b")
            L.tag("ws:symdiff")
        elif c == 6:
            # assembler-only shapes: number first, or a sum of a label and a parenthesised term
            v = g.rand(64)
            L.add(f"{v}+farL", f"farL+{v}")
            L.tag("const:num-first")
        else:
            L.add(f"farL+(2*{g.rand(16)})")
            L.nocanon("const-expr")

    def disp_num(self):
        g = self.r
        c = g.rand(10)
        if c < 4:
            return g.rand(256) - 128
        if c < 5:
            return 0
        if c < 8:
            return g.rand(2 ** 32) - 2 ** 31
        return g.pick([0x7fffffff, -2 ** 31, 0x1000, -8, 8, 16, 2 ** 31, 2 ** 32 + 8])

    def mem(self, L, n, aw32_ok=True):
        # the registers of an address do not fix the operand width
        sized = L.sized
        self.mem1(L, n, aw32_ok)
        L.sized = sized

    def mem1(self, L, n, aw32_ok):
        g = self.r
        aw = 32 if (aw32_ok and g.chance(7)) else 64
        regs = R32 if aw == 32 else R64
        idxs = [r for r in regs if r not in ("rsp", "esp")]
        if aw == 32:
            L.tag("mem:aw32")
        c = g.rand(40)
        if c < 4:  # rip-relative
            L.tag("mem:rip")
            k = g.rand(5)
            if k == 0:
                L.num(self.disp_num() % 4096 - 2048, "disp")
            elif k == 1:
                L.add("ext@GOTPCREL")
                L.tag("mem:gotpcrel")
            else:
                self.symconst(L, n)
            L.add("(")
            L.inner()
            if aw == 32:
                L.tags.remove("mem:aw32")
                L.nocanon("eip")
            L.reg("eip" if aw == 32 else "rip")
            L.inner()
            L.add(")")
            return
        if c < 6:  # absolute
            L.tag("mem:abs")
            if g.chance(40):
                self.symconst(L, n)
            else:
                L.num(self.disp_num() & 0x7fffffff, "disp")
            return
        if c < 7:  # segment override (no Kraken syntax)
            L.add("%" + g.pick(["fs", "gs", "ds", "es"]) + ":")
            L.nocanon("segment")
        # displacement
        d = g.rand(8)
        if d < 2:
            pass
        elif d < 6:
            L.num(self.disp_num(), "disp")
        elif d < 7:
            self.symconst(L, n)
        else:
            L.add("0" if g.chance(50) else "+0", "0")
        L.add("(")
        L.inner()
        k = g.rand(10)
        if k < 6:
            L.reg(g.pick(regs))
        elif k < 9:
            L.reg(g.pick(regs))
            L.comma()
            L.reg(g.pick(idxs))
            if g.chance(80):
                L.comma()
                L.num(g.pick([1, 2, 4, 8]), "scale", styles=g.wpick([(85, "dec"), (8, "oct"), (7, "hex")]))
            else:
                L.tag("mem:noscale")
        else:
            L.tag("mem:nobase")
            L.add(",", ", ")
            L.reg(g.pick(idxs))
            if g.chance(80):
                L.comma()
                L.num(g.pick([1, 2, 4, 8]), "scale", styles="dec")
        L.inner()
        L.add(")")

    def gpr(self, w, high=True):
        g = self.r
        if w == 8 and high and g.chance(12):
            return g.pick(R8H)
        return g.pick(REGS[w])

    def rm(self, L, n, w, pmem=40):
        if self.r.chance(pmem):
            self.mem(L, n)
            return "m"
        L.reg(self.gpr(w))
        return "r"

    def operand(self, L, n, w, kinds="rmi"):
        g = self.r
        k = g.pick(list(kinds))
        if k == "r":
            L.reg(self.gpr(w))
        elif k == "m":
            self.mem(L, n)
        else:
            self.imm(L, n, w)
        return k

    def wof(self, sfx, default=None):
        g = self.r
        m = {"b": 8, "w": 16, "l": 32, "q": 64}
        if sfx in m:
            w = m[sfx]
            if g.chance(3):  # a register of another width (invalid on purpose)
                return g.pick([8, 16, 32, 64]), True
            return w, False
        return default or g.pick([8, 16, 32, 64]), False

    # ---------------------------------------------------------------- families
    def kw_list(self):
        """(weight, family, stem, suffix) for every affixed keyword and plain rule."""
        out = []
        bwlq = ["", "b", "w", "l", "q"]
        for s in ["add", "adc", "sub", "sbb", "mov", "movabs", "xor", "and", "or", "cmp", "test"]:
            out += [(2 if x == "" else 1, "bin", s, x) for x in bwlq]
        out += [(1, "bin", "btc", x) for x in ["", "w", "l", "q"]]
        for s in ["adcx", "adox"]:
            out += [(1, "rmreg", s, x) for x in ["", "l", "q"]]
        for s in ["tzcnt", "lzcnt", "bsr", "popcnt"]:
            out += [(1, "rmreg", s, x) for x in ["", "w", "l", "q"]]
        out += [(1, "cmov", "cmov" + c, x) for c in CCS for x in ["", "w", "l", "q"]]
        for s in ["mul", "neg", "dec", "inc", "not"]:
            out += [(2 if x == "" else 1, "unary", s, x) for x in bwlq]
        out += [(1, "set", "set" + c, "") for c in CCS]
        out += [(3, "imul", "imul", x) for x in bwlq]
        out += [(1, "mulx", "mulx", x) for x in ["", "l", "q"]]
        out += [(2, "movx", "movsx", ""), (2, "movx", "movzx", "")]
        out += [(1, "ext", "movs", x) for x in ["bw", "bl", "bq", "wl", "wq", "lq", "xd"]]
        out += [(1, "ext", "movz", x) for x in ["bw", "bl", "bq", "wl", "wq"]]
        out += [(2, "lea", "lea", x) for x in bwlq]
        for s, sx in [("movu", ["ps"]), ("vmovu", ["ps"]), ("mova", ["ps"]), ("vmova", ["ps"]),
                      ("vmovdqa", ["", "32", "64"]), ("vmovdqu", ["", "32", "64", "8", "16"]),
                      ("add", ["ps"]), ("sub", ["ps"])]:
            out += [(3, "avx2", s, x) for x in sx]
        out += [(3, "avx2", s, "") for s in ["movdqu", "movdqa", "paddd", "pshufb", "sha256msg1", "sha256msg2"]]
        out += [(3, "sharnds", "sha256rnds2", ""), (3, "sharnds3", "sha256rnds2", ""), (3, "vpaddd", "vpaddd", "")]
        out += [(3, "avximm", s, "") for s in ["pshufd", "palignr", "pblendw", "vprord", "vpsrld"]]
        out += [(3, "vpternlogd", "vpternlogd", ""), (4, "vmovgp", "vmovd", ""), (4, "vmovgp", "vmovq", ""),
                (2, "plain", "vzeroupper", "")]
        out += [(2, "xchg", "xchg", x) for x in bwlq]
        out += [(2, "rorx", "rorx", x) for x in ["", "l", "q"]]
        for s in ["shlx", "shrx", "sarx"]:
            out += [(1, "bmi2", s, x) for x in ["", "l", "q"]]
        for s in ["shl", "sal", "shr", "sar", "rol", "ror", "rcl", "rcr"]:
            out += [(2 if x == "" else 1, "shift", s, x) for x in bwlq]
        for s in ["shld", "shrd"]:
            out += [(1, "shd", s, x) for x in ["", "w", "l", "q"]]
        out += [(1, "bswap", "bswap", x) for x in ["", "l", "q"]]
        for s in ["bt", "bts"]:
            out += [(2 if x == "w" else 1, "bt", s, x) for x in ["", "w", "l", "q"]]
        out += [(2, "push", "push", x) for x in bwlq]
        out += [(2, "pop", "pop", x) for x in bwlq]
        out += [(2, "string", s, x) for s in ["movs", "stos"] for x in ["b", "w", "l", "q"]]
        out += [(1, "jcc", "j" + c, "") for c in CCS]
        out += [(2, "plain", "ret", ""), (2, "plain", "retq", ""), (2, "plain", "cld", ""),
                (2, "plain", "std", ""), (3, "target", "call", ""), (3, "target", "callq", ""),
                (3, "target", "jmp", ""), (3, "target", "jmpq", ""), (2, "plain", "nop", ""),
                (6, "nopn", "nop", ""), (8, "align", ".align", ""), (8, "data", "", ""),
                (3, "label", "", ""), (3, "alias", "", ""), (2, "other", "", "")]
        return out

    def case(self, n):
        g = self.r
        L = Line(self)
        if not hasattr(self, "_kws"):
            self._kws = [(w, (f, s, x)) for (w, f, s, x) in self.kw_list()]
        fam, stem, sfx = g.wpick(self._kws)
        self.stem = stem
        L.tag("fam:" + fam)
        lead = g.wpick([(80, ""), (8, "\t"), (8, "  "), (4, " \t")])
        if lead:
            L.tag("ws:lead")
        L.add(lead, "")
        getattr(self, "f_" + fam)(L, n, stem, sfx)
        if g.chance(3) and fam not in ("label", "data", "align", "other"):
            # a second statement after `;`
            L.tag("sep:semicolon")
            L.add(g.pick([" ; ", ";", " ;\t"]), "; ")
            L.mnem("cld")
        tr = g.rand(100)
        if tr < 6:
            L.tag("comment:hash")
            L.add(g.pick([" # c", "\t# x, y", "#", " # $1, (%rax)"]), "")
        elif tr < 8:
            L.tag("comment:c")
            L.add(" /* c */", "")
        elif tr < 11:
            L.tag("ws:trail")
            L.add(g.pick([" ", "\t", "  "]), "")
        return L.render(), L.tags

    def full(self, L, stem, sfx):
        if sfx == "" and stem in SUFFIXED:
            L.nosfx = (len(L.c), "q" if stem in ("push", "pop") else "l")
        L.mnem(stem + sfx)
        if stem == "movabs":
            # Kraken reads `movabs` as `mov` (the prediction kcanon spells)
            L.k[-1] = "mov" + sfx
            L.kdiff = True
            L.tag("alias:movabs")

    def f_bin(self, L, n, stem, sfx):
        g = self.r
        w, mix = self.wof(sfx)
        if mix:
            L.tag("width:mismatch")
        self.full(L, stem, sfx)
        L.sp()
        if stem == "btc":
            w = 16 if w == 8 else w
            if g.chance(50):
                L.add("$")
                L.num(g.pick([0, 1, 7, 31, 63, 127, 255, -1]), "imm")
            else:
                L.reg(self.gpr(w, high=False))
            L.comma()
            self.rm(L, n, w)
            return
        if stem == "movabs" and g.chance(50):
            # the moffs form (A0-A3): an absolute address and the accumulator of the width; the
            # address fits a disp32, so Enc's ModRM form of Kraken's `mov` exists
            L.tag("form:moffs")
            acc = {8: "al", 16: "ax", 32: "eax", 64: "rax"}[w]
            if g.chance(50):
                L.num(g.rand(2 ** 31), "disp")
                L.comma()
                L.reg(acc)
            else:
                L.reg(acc)
                L.comma()
                L.num(g.rand(2 ** 31), "disp")
            return
        mov64 = stem in ("mov", "movabs") and w == 64
        dst_mem = g.chance(35)
        if dst_mem:
            k = g.wpick([(55, "r"), (40, "i"), (5, "m")])
            if k == "r":
                L.reg(self.gpr(w))
            elif k == "i":
                self.imm(L, n, w)
            else:
                self.mem(L, n)
                L.tag("mem-mem")
            L.comma()
            self.mem(L, n)
        else:
            k = g.wpick([(40, "r"), (35, "i"), (25, "m")])
            if k == "r":
                L.reg(self.gpr(w))
            elif k == "i":
                self.imm(L, n, w, mov64=mov64)
            else:
                self.mem(L, n)
            L.comma()
            L.reg(self.gpr(w))

    def f_rmreg(self, L, n, stem, sfx):
        w, mix = self.wof(sfx, default=self.r.pick([16, 32, 64]))
        self.full(L, stem, sfx)
        L.sp()
        self.rm(L, n, w)
        L.comma()
        L.reg(self.gpr(w, high=False))

    def f_cmov(self, L, n, stem, sfx):
        self.f_rmreg(L, n, stem, sfx)

    def f_unary(self, L, n, stem, sfx):
        w, _ = self.wof(sfx)
        self.full(L, stem, sfx)
        L.sp()
        self.rm(L, n, w)

    def f_set(self, L, n, stem, sfx):
        self.full(L, stem, sfx)
        L.sp()
        self.rm(L, n, 8)

    def f_imul(self, L, n, stem, sfx):
        g = self.r
        w, _ = self.wof(sfx)
        self.full(L, stem, sfx)
        L.sp()
        k = g.rand(4)
        if k == 0:
            self.rm(L, n, w)
        elif k == 1:
            self.rm(L, n, w)
            L.comma()
            L.reg(self.gpr(w, high=False))
        elif k == 2:
            self.imm(L, n, w, sym=False)
            L.comma()
            self.rm(L, n, w)
            L.comma()
            L.reg(self.gpr(w, high=False))
        else:
            L.tag("alias:imul-2op-imm")
            self.imm(L, n, w, sym=False)
            L.comma()
            L.reg(self.gpr(w, high=False))

    def f_mulx(self, L, n, stem, sfx):
        w, _ = self.wof(sfx, default=self.r.pick([32, 64]))
        self.full(L, stem, sfx)
        L.sp()
        self.rm(L, n, w)
        L.comma()
        L.reg(self.gpr(w, high=False))
        L.comma()
        L.reg(self.gpr(w, high=False))

    def f_movx(self, L, n, stem, sfx):
        g = self.r
        ws, wd = g.pick([(8, 16), (8, 32), (8, 64), (16, 32), (16, 64), (32, 64), (32, 32), (16, 16)])
        self.full(L, stem, sfx)
        L.sp()
        if g.chance(15):
            self.mem(L, n)
            L.nocanon("movx-mem")
        else:
            L.reg(self.gpr(ws))
        if ws == wd:
            L.nocanon("movx-same-width")
        L.comma()
        L.reg(self.gpr(wd, high=False))

    def f_ext(self, L, n, stem, sfx):
        g = self.r
        m = {"b": 8, "w": 16, "l": 32, "q": 64, "x": 32}
        ws, wd = m[sfx[0]], {"d": 64}.get(sfx[1], m.get(sfx[1]))
        if g.chance(3):
            wd = g.pick([16, 32, 64])
        self.full(L, stem, sfx)
        L.sp()
        self.rm(L, n, ws)
        L.comma()
        L.reg(self.gpr(wd, high=False))

    def f_lea(self, L, n, stem, sfx):
        w, _ = self.wof(sfx, default=self.r.pick([16, 32, 64]))
        self.full(L, stem, sfx)
        L.sp()
        self.mem(L, n)
        L.comma()
        L.reg(self.gpr(w, high=False))

    # vector
    def vreg(self, L, width=None):
        g = self.r
        kind = width or g.wpick([(34, "xmm"), (33, "ymm"), (33, "zmm")])
        if kind == "xmm":
            # xmm16-31 exist only in EVEX forms: weigh them up in the `v` mnemonics
            p16 = 50 if self.stem.startswith("v") else 17
            L.reg(f"{kind}{16 + g.rand(16) if g.chance(p16) else g.rand(16)}")
        else:  # registers 16-31 of ymm/zmm are rarer in the operand mix: weigh them up
            L.reg(f"{kind}{16 + g.rand(16) if g.chance(50) else g.rand(16)}")
        return kind

    def vop(self, L, n, width, pmem=35):
        if self.r.chance(pmem):
            self.mem(L, n)
            return "m"
        self.vreg(L, width)
        return "r"

    def vwidth(self, stem):
        g = self.r
        if stem in ("movu", "mova", "add", "sub", "movdqu", "movdqa", "paddd", "pshufb",
                    "sha256msg1", "sha256msg2", "sha256rnds2", "pshufd", "palignr", "pblendw"):
            return g.wpick([(80, "xmm"), (10, "ymm"), (10, "zmm")])
        return g.wpick([(34, "xmm"), (33, "ymm"), (33, "zmm")])

    def f_avx2(self, L, n, stem, sfx):
        g = self.r
        w = self.vwidth(stem)
        self.full(L, stem, sfx)
        L.sp()
        if stem in ("movu", "mova", "vmovu", "vmova", "vmovdqa", "vmovdqu", "movdqu", "movdqa") and g.chance(30):
            self.vreg(L, w)
            L.comma()
            self.mem(L, n)
        else:
            self.vop(L, n, w)
            L.comma()
            self.vreg(L, w)

    def f_sharnds(self, L, n, stem, sfx):
        self.full(L, stem, sfx)
        L.sp()
        self.vop(L, n, "xmm")
        L.comma()
        self.vreg(L, "xmm")

    def f_sharnds3(self, L, n, stem, sfx):
        self.full(L, stem, sfx)
        L.sp()
        L.reg("xmm0" if self.r.chance(85) else f"xmm{self.r.rand(16)}")
        L.comma()
        self.vop(L, n, "xmm")
        L.comma()
        self.vreg(L, "xmm")

    def f_vpaddd(self, L, n, stem, sfx):
        w = self.vwidth(stem)
        self.full(L, stem, sfx)
        L.sp()
        self.vop(L, n, w)
        L.comma()
        self.vreg(L, w)
        L.comma()
        self.vreg(L, w)

    def f_avximm(self, L, n, stem, sfx):
        g = self.r
        w = self.vwidth(stem)
        self.full(L, stem, sfx)
        L.sp()
        L.add("$")
        L.num(g.pick([0, 1, 7, 0x1b, 0xe4, 255, g.rand(256), -1, 256]), "imm")
        L.comma()
        self.vop(L, n, w)
        L.comma()
        self.vreg(L, w)

    def f_vpternlogd(self, L, n, stem, sfx):
        g = self.r
        w = self.vwidth(stem)
        self.full(L, stem, sfx)
        L.sp()
        L.add("$")
        L.num(g.rand(256), "imm")
        L.comma()
        self.vop(L, n, w)
        L.comma()
        self.vreg(L, w)
        L.comma()
        self.vreg(L, w)

    def f_vmovgp(self, L, n, stem, sfx):
        g = self.r
        w = 32 if stem == "vmovd" else 64
        self.full(L, stem, sfx)
        L.sp()
        k = g.rand(5)
        if k == 0 and stem == "vmovq":
            self.vreg(L, "xmm")
            L.comma()
            self.vreg(L, "xmm")
        elif k in (0, 1, 2):
            self.vreg(L, "xmm")
            L.comma()
            self.rm(L, n, w)
        else:
            self.rm(L, n, w)
            L.comma()
            self.vreg(L, "xmm")

    def f_plain(self, L, n, stem, sfx):
        self.full(L, stem, sfx)

    def f_xchg(self, L, n, stem, sfx):
        g = self.r
        w, _ = self.wof(sfx)
        self.full(L, stem, sfx)
        L.sp()
        if g.chance(35):
            if g.chance(50):
                self.mem(L, n)
                L.comma()
                L.reg(self.gpr(w))
            else:
                L.reg(self.gpr(w))
                L.comma()
                self.mem(L, n)
        else:
            L.reg(self.gpr(w))
            L.comma()
            L.reg(self.gpr(w))

    def f_rorx(self, L, n, stem, sfx):
        g = self.r
        w, _ = self.wof(sfx, default=g.pick([32, 64]))
        self.full(L, stem, sfx)
        L.sp()
        L.add("$")
        L.num(g.pick([0, 1, 7, 13, 31, 63, 255, g.rand(64)]), "imm")
        L.comma()
        self.rm(L, n, w)
        L.comma()
        L.reg(self.gpr(w, high=False))

    def f_bmi2(self, L, n, stem, sfx):
        g = self.r
        w, _ = self.wof(sfx, default=g.pick([32, 64]))
        self.full(L, stem, sfx)
        L.sp()
        L.reg(self.gpr(w, high=False))
        L.comma()
        self.rm(L, n, w)
        L.comma()
        L.reg(self.gpr(w, high=False))

    def count(self, L):
        g = self.r
        if g.chance(25):
            sized = L.sized
            L.reg("cl")
            L.sized = sized
        else:
            L.add("$")
            L.num(g.pick([1, 1, 0, 2, 3, 4, 7, 8, 13, 31, 32, 63, 64, 255, -1, 256]), "imm")

    def f_shift(self, L, n, stem, sfx):
        g = self.r
        w, _ = self.wof(sfx)
        self.full(L, stem, sfx)
        L.sp()
        if g.chance(25):
            L.tag("form:shift-1op")
        else:
            self.count(L)
            L.comma()
        self.rm(L, n, w)

    def f_shd(self, L, n, stem, sfx):
        w, _ = self.wof(sfx, default=self.r.pick([16, 32, 64]))
        self.full(L, stem, sfx)
        L.sp()
        self.count(L)
        L.comma()
        L.reg(self.gpr(w, high=False))
        L.comma()
        self.rm(L, n, w)

    def f_bswap(self, L, n, stem, sfx):
        w, _ = self.wof(sfx, default=self.r.pick([32, 64]))
        self.full(L, stem, sfx)
        L.sp()
        L.reg(self.gpr(w, high=False))

    def f_bt(self, L, n, stem, sfx):
        g = self.r
        w, _ = self.wof(sfx, default=g.pick([16, 32, 64]))
        self.full(L, stem, sfx)
        L.sp()
        if g.chance(50):
            L.add("$")
            L.num(g.pick([0, 1, 7, 31, 63, 127, 255, -1, g.rand(64)]), "imm")
        else:
            L.reg(self.gpr(w, high=False))
        L.comma()
        if g.chance(15):
            self.mem(L, n)
            L.nocanon("bt-mem")
        else:
            L.reg(self.gpr(w, high=False))

    def f_push(self, L, n, stem, sfx):
        w, _ = self.wof(sfx, default=64)
        self.full(L, stem, sfx)
        L.sp()
        self.operand(L, n, w)

    def f_pop(self, L, n, stem, sfx):
        w, _ = self.wof(sfx, default=64)
        self.full(L, stem, sfx)
        L.sp()
        self.rm(L, n, w)

    def f_string(self, L, n, stem, sfx):
        g = self.r
        p = g.rand(12)
        if p < 3:
            L.mnem("rep")
            L.sp()
        elif p < 4:
            L.mnem("addr32")
            L.sp()
        elif p < 5:
            L.mnem("addr32")
            L.sp()
            L.mnem("rep")
            L.sp()
        elif p < 6:
            L.add(g.pick(["rep; ", "rep;", "rep ; "]), "rep ")
            L.tag("alias:rep-semicolon")
        elif p < 7:
            L.add(g.pick(["repe ", "repz "]), "rep ")
            L.tag("alias:repe")
        self.full(L, stem, sfx)
        if g.chance(10):
            L.tag("alias:string-operands")
            w = {"b": 8, "w": 16, "l": 32, "q": 64}[sfx]
            L.sp()
            if stem == "stos":
                L.add(f"%{REGS[w][0]}, (%rdi)", "")
            else:
                L.add("(%rsi), (%rdi)", "")

    def f_jcc(self, L, n, stem, sfx):
        g = self.r
        L.mnem(stem)
        L.sp()
        L.add(g.pick([f"c{n}_b", f"c{n}_f", "farL"]))

    def f_target(self, L, n, stem, sfx):
        g = self.r
        L.mnem(stem)
        if stem.endswith("q"):
            # Kraken reads `jmpq`/`callq` as `jmp`/`call`
            L.k[-1] = stem[:-1]
            L.kdiff = True
        L.sp()
        k = g.rand(10)
        if k < 3:
            L.add(g.pick([f"c{n}_b", f"c{n}_f", "farL"]))
        elif k < 5:
            L.add(g.pick(["farL", f"c{n}_f"]) + g.pick(["+", "-"]))
            L.num(g.rand(16), "rel")
            L.nocanon("target-label+num")
        elif k < 7:
            L.add("*")
            L.reg(g.pick(R64))
        elif k < 8:
            L.reg(g.pick(R64))
            L.tag("target:reg-nostar")
        else:
            L.add("*")
            self.mem(L, n, aw32_ok=False)

    def f_nopn(self, L, n, stem, sfx):
        g = self.r
        v = g.pick([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 33, 0])
        k = g.rand(3)
        if k == 0:
            L.mnem("nop")
            L.sp()
            L.num(v, "nopn", styles=g.wpick([(80, "dec"), (10, "oct"), (10, "hex")]))
            L.tag("form:nop-n")
        else:
            L.add(".nops", "nop")
            L.sp()
            L.num(v, "nopn", styles=g.wpick([(80, "dec"), (10, "oct"), (10, "hex")]))
            L.tag("alias:.nops")

    def f_align(self, L, n, stem, sfx):
        g = self.r
        a = g.pick([1, 2, 4, 8, 16, 16, 32, 64, 3])
        k = g.rand(10)
        pad = g.pick([None, None, 0x90, 0, 0xcc, 255, 300, -1])
        if k < 6:
            L.add(".align")
            L.sp()
            L.num(a, "align", styles=g.wpick([(80, "dec"), (10, "oct"), (10, "hex")]))
        elif k < 8:
            L.add(".balign", ".align")
            L.sp()
            L.num(a, "align", styles="dec")
            L.tag("alias:.balign")
        else:
            e = g.pick([0, 1, 2, 3, 4, 5, 6])
            L.add(".p2align", ".align")
            L.sp()
            L.add(str(e), str(2 ** e))
            L.tag("alias:.p2align")
        if pad is not None and k >= 6:
            pad = pad & 0xff
        if pad == -1:
            L.comma()
            L.add("-1", "255")
            L.tag("align:pad-negative")
        elif pad is not None:
            L.comma()
            L.num(pad, "pad", styles=g.wpick([(70, "dec"), (20, "hex"), (10, "oct")]))
            L.tag("align:pad")

    def f_data(self, L, n, stem, sfx):
        g = self.r
        kw = g.wpick([(20, (".short", ".short", 2)), (20, (".long", ".long", 4)),
                      (20, (".quad", ".quad", 8)), (4, (".int", ".long", 4)), (4, (".word", ".short", 2)),
                      (3, (".2byte", ".short", 2)), (3, (".4byte", ".long", 4)), (3, (".8byte", ".quad", 8)),
                      (4, (".byte", None, 1))])
        t, c, size = kw
        L.add(t, c or t)
        if c is None:
            L.nocanon("byte")
        elif c != t:
            L.tag("alias:" + t)
        L.sp()
        if g.chance(30):
            self.symconst(L, n)
        else:
            bits = 8 * size
            v = g.wpick([(70, None), (10, 2 ** bits), (10, -(2 ** (bits - 1))), (10, 2 ** bits - 1)])
            if v is None:
                v = g.rand(2 ** bits) - (2 ** (bits - 1) if g.chance(50) else 0)
            if v >= 2 ** 64:
                v = 2 ** 64 - 1
            L.num(v, "data")

    def f_label(self, L, n, stem, sfx):
        g = self.r
        L.add(f"c{n}_l:")
        if g.chance(60):
            L.add(g.pick([" ", "\t", "  "]), " ")
            L.tag("form:label-instr")
            self.f_unary(L, n, g.pick(["inc", "neg", "not"]), g.pick(["q", "l", ""]))

    def f_alias(self, L, n, stem, sfx):
        """Assembler spellings with a Kraken equivalent that is spelled differently."""
        g = self.r
        k = g.rand(8)
        r1, r2 = g.pick(R64), g.pick(R64)
        if k == 0:
            L.add("movsxd", "movslq")
            L.sp()
            L.reg(g.pick(R32))
            L.comma()
            L.reg(r2)
            L.tag("alias:movsxd")
        elif k == 1:
            L.add(g.pick(["nopw", "nopl (%rax)", "nopw 0(%rax,%rax,1)"]), "")
            L.nocanon("nop-form")
        elif k == 2:
            L.add("notrack jmp", "jmp")
            L.sp()
            L.add("*")
            L.reg(r1)
            L.nocanon("notrack")
        elif k == 3:
            L.add("rex64 ", "")
            L.nocanon("rex64")
            L.add("movq %rax, %rbx", "")
        elif k == 4:
            L.add("lock ", "")
            L.nocanon("lock")
            L.add("addq $1, (%rax)", "")
        elif k == 5:
            L.add("cqto", "")
            L.nocanon("cqto")
        elif k == 6:
            L.add("ret", "ret")
            L.sp()
            L.add("$")
            L.num(g.pick([0, 8, 16]), "imm")
            L.nocanon("ret-imm")
        else:
            L.add("int3", "")
            L.nocanon("int3")

    def f_other(self, L, n, stem, sfx):
        """Kraken spellings that are not assembler syntax, and directives Kraken drops."""
        g = self.r
        k = g.rand(4)
        if k == 0:
            L.add("movq $1, %rax;", "movq $1, %rax;")
            L.tag("form:trailing-semicolon")
        elif k == 1:
            L.add(f"c{n}_l: ;", f"c{n}_l:")
            L.tag("form:label-semicolon")
        elif k == 2:
            L.add(".text", "")
            L.nocanon("section")
        else:
            L.add("movq $1, %rax -- c", "movq $1, %rax")
            L.tag("comment:lean")


def main():
    seed, n, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    os.makedirs(out, exist_ok=True)
    g = Gen(seed)
    with open(os.path.join(out, "cases.jsonl"), "w") as f:
        for i in range(n):
            k = g.r.rand(16)
            (t, c, kc), tags = g.case(i)
            f.write(json.dumps({"id": i, "k": k, "text": t, "canon": c, "kcanon": kc,
                                "tags": tags}, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
