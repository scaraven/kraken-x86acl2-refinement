#!/usr/bin/env python3
"""Writes cases.tsv: the stage S6 hardware sweep (EXTEND-2 "Stage S6 as landed"), the narrow
(8- and 16-bit) register residue of EXTEND-ABC §1.7, for RunCases.lean.

Case names are `<cell>-<detail>`; `<cell>` is the residue cell (one of CELLS below), so run.sh
can count per cell. Every 64-bit register starts with nonzero bits above the operand, so a
write that clobbers them (or fails to merge) shows.

* shifts (`sar` W8/W16 imm and cl; `shl`/`shr` W16 imm; `shl`/`shr` W8/W16 cl): every count
  byte 0..63 (the CPU masks to 5 bits, so 32..63 fold onto 0..31) and 0x80, 0xa1, 0xff; for
  `cl` the count is the low byte of rcx = 0xabcd00 + c, plus rcx = 0x1ff. Six operand values
  (0, 1, max/2, sign bit, max, a mixed pattern); start flags CZSO 0000 or 1111 alternating, so
  a count-0 case that changes a flag shows. Extra registers: `ah`, `sil`, `r9b`/`r9w`, and the
  count register itself as the destination (`sarb %cl, %cl`).
* `adc`/`sbb` W8/W16 r,r and r,imm: carry/borrow edges at CF 0 and 1, `ah`..`bh`, empty REX,
  REX.B/REX.R, source = destination; every immediate encoding (accumulator, `80`, `66 81`,
  `66 83` with a negative byte).
* `mul`/`imul` (one operand) W8/W16: products at the edges (0, 1, max·max, sign·sign,
  overflow by one), sources `ah` (the high half of the implicit operand), `al`/`ax` itself,
  `dx` (also a destination at W16), REX registers.
* `imul` W16 r,r and r,r,imm (`6b` and `69`).
* `shld`/`shrd` W16 by imm and by cl: every count 0..63 (masked 0..31; Kraken leaves the result
  and flags undefined above 16, the model draws them).
* `movsx r16<-r8`, `movzx r16<-r8`, `movzx r64<-r8`, `movzx r64<-r16` (sign-boundary values).
* `mov` W8/W16 r,r and r,imm.
* `cmovcc` W16 r,r: the 16 condition codes under several flag states.
* `bt` W16 with a register offset (including offsets >= 16 and "negative" 0x8000..0xffff) and
  an imm8 offset.
* `lea r16` (address sums that overflow 16 bits).
* `push`/`pop` W16 (recorded only; the encoder emits them, no compiler does).
"""
rows = []
UP = 0xDEADBEEFCAFE0000


def add(name, text, regs, flags="0000"):
    rows.append(f"{name}\t{text}\t{','.join(f'{k}=0x{v:x}' for k, v in regs.items())}\t{flags}")


SUF = {8: "b", 16: "w"}
FULL = {"al": "rax", "ah": "rax", "bl": "rbx", "bh": "rbx", "cl": "rcx", "ch": "rcx",
        "dl": "rdx", "dh": "rdx", "sil": "rsi", "dil": "rdi", "r9b": "r9", "r10b": "r10",
        "ax": "rax", "bx": "rbx", "cx": "rcx", "dx": "rdx", "si": "rsi", "di": "rdi",
        "r9w": "r9", "r10w": "r10", "r12w": "r12", "r12": "r12", "rbx": "rbx", "r9": "r9"}
HIGH = {"ah", "bh", "ch", "dh"}


def put(regs, r, v):
    """Set register r (8/16-bit name) to v inside its 64-bit register, keeping/adding upper bits."""
    f = FULL[r]
    cur = regs.get(f, UP | 0x5a5a)
    if r in HIGH:
        cur = (cur & ~0xff00) | ((v & 0xff) << 8)
    elif r.endswith("l") or r.endswith("b") and r not in ("rbx",):
        cur = (cur & ~0xff) | (v & 0xff)
    else:
        cur = (cur & ~0xffff) | (v & 0xffff)
    regs[f] = cur
    return regs


VALS = {8: [0x00, 0x01, 0x7f, 0x80, 0xff, 0xa5], 16: [0x0000, 0x0001, 0x7fff, 0x8000, 0xffff, 0xa53c]}
CNTS = list(range(64)) + [0x80, 0xa1, 0xff]

# ---------------------------------------------------------------- shifts
SHIFT_CELLS = [("sar", 8, "i"), ("sar", 8, "cl"), ("sar", 16, "i"), ("sar", 16, "cl"),
               ("shl", 16, "i"), ("shr", 16, "i"), ("shl", 8, "cl"), ("shr", 8, "cl"),
               ("shl", 16, "cl"), ("shr", 16, "cl")]
for op, w, k in SHIFT_CELLS:
    cell = f"{op}{w}{k}"
    dst = "al" if w == 8 else "ax"
    for vi, v in enumerate(VALS[w]):
        for c in CNTS:
            fl = "1111" if (vi + c) % 2 else "0000"
            regs = put({}, dst, v)
            if k == "i":
                add(f"{cell}-v{vi}-c{c}", f"{op}{SUF[w]} ${c}, %{dst}", regs, fl)
            else:
                regs["rcx"] = 0xABCD00 | c
                add(f"{cell}-v{vi}-c{c}", f"{op}{SUF[w]} %cl, %{dst}", regs, fl)
    # other registers at a few counts
    others = ["ah", "sil", "r9b"] if w == 8 else ["si", "r9w"]
    for r in others:
        for c in [1, 3, w - 1, w, w + 1, 31]:
            regs = put({}, r, VALS[w][3] | 1)
            if k == "i":
                add(f"{cell}-{r}-c{c}", f"{op}{SUF[w]} ${c}, %{r}", regs)
            else:
                regs["rcx"] = 0xABCD00 | c
                add(f"{cell}-{r}-c{c}", f"{op}{SUF[w]} %cl, %{r}", regs)
    if k == "cl":
        cr = "cl" if w == 8 else "cx"
        for c in [0, 1, 5, 9, 17, 31, 0x85]:
            regs = {"rcx": UP | 0x4200 | c}
            add(f"{cell}-self-c{c}", f"{op}{SUF[w]} %cl, %{cr}", regs)
        if w == 8:
            for c in [1, 7, 8]:
                regs = {"rcx": UP | 0xC300 | c}
                add(f"{cell}-ch-c{c}", f"{op}b %cl, %ch", regs)
        add(f"{cell}-big", f"{op}{SUF[w]} %cl, %{dst}", put({"rcx": 0x1FF}, dst, VALS[w][5]), "1111")

# ---------------------------------------------------------------- adc / sbb
PAIRS = {8: [(0, 0), (0xff, 0), (0xff, 1), (0x7f, 0), (0x7f, 1), (0x80, 0x80), (0x80, 0x7f),
             (0x0f, 0x01), (0x10, 0x01), (0xff, 0xff), (0x00, 0xff)],
         16: [(0, 0), (0xffff, 0), (0xffff, 1), (0x7fff, 0), (0x7fff, 1), (0x8000, 0x8000),
              (0x8000, 0x7fff), (0x000f, 0x0001), (0x0010, 0x0001), (0xffff, 0xffff), (0, 0xffff)]}
RR = {8: [("al", "bl"), ("ah", "bh"), ("bh", "cl"), ("sil", "dil"), ("r9b", "r10b")],
      16: [("ax", "bx"), ("si", "di"), ("r9w", "r10w"), ("dx", "r9w")]}
for op in ["adc", "sbb"]:
    for w in [8, 16]:
        cell = f"{op}{w}rr"
        for pi, (a, b) in enumerate(PAIRS[w]):
            for cf in [0, 1]:
                for ri, (d, s) in enumerate(RR[w]):
                    if ri and pi % 3:
                        continue
                    regs = put(put({}, d, a), s, b)
                    add(f"{cell}-p{pi}-{d}{s}-{cf}", f"{op}{SUF[w]} %{s}, %{d}", regs, f"{cf}000")
        r0 = "al" if w == 8 else "ax"
        for cf in [0, 1]:
            for a in [0, VALS[w][2], VALS[w][3], VALS[w][4]]:
                add(f"{cell}-same-{a:x}-{cf}", f"{op}{SUF[w]} %{r0}, %{r0}", put({}, r0, a), f"{cf}111")
        cell = f"{op}{w}ri"
        imms = [0, 1, 0x7f, 0x80, 0xff] if w == 8 else [0, 1, 0x7f, 0x80, 0xff, 0xff80, 0xffff, 0x7fff, 0x8000, 0x1234]
        dsts = ["al", "ah", "sil", "r9b", "bl"] if w == 8 else ["ax", "bx", "r9w", "si"]
        for d in dsts:
            for a in [0, VALS[w][2], VALS[w][3], VALS[w][4]]:
                for im in imms:
                    for cf in [0, 1]:
                        if d not in ("al", "ax", "bx") and (cf or a not in (0, VALS[w][4])):
                            continue
                        sim = im - (1 << w) if im >= (1 << (w - 1)) and im >= 0xff80 else im
                        add(f"{cell}-{d}-{a:x}-{im:x}-{cf}", f"{op}{SUF[w]} ${sim}, %{d}", put({}, d, a), f"{cf}000")

# ---------------------------------------------------------------- mul / imul (one operand)
MP = {8: [(0, 0), (1, 0xff), (0xff, 0xff), (0x80, 0x80), (0x7f, 0x7f), (0x80, 0xff), (0x10, 0x10),
          (0x0f, 0x11), (0x40, 2), (0x40, 4), (0xc0, 0x02), (0xff, 0x01)],
      16: [(0, 0), (1, 0xffff), (0xffff, 0xffff), (0x8000, 0x8000), (0x7fff, 0x7fff), (0x8000, 0xffff),
           (0x100, 0x100), (0x00ff, 0x0101), (0x4000, 2), (0x4000, 4), (0xc000, 2), (0xffff, 1)]}
for op in ["mul", "imul"]:
    for w in [8, 16]:
        cell = f"{op}1{w}"
        acc = "al" if w == 8 else "ax"
        srcs = ["bl", "r9b", "sil", "ch"] if w == 8 else ["bx", "r9w", "si", "cx"]
        for pi, (a, b) in enumerate(MP[w]):
            for si, s in enumerate(srcs):
                if si and pi % 2:
                    continue
                regs = put(put({"rdx": UP | 0x7777}, acc, a), s, b)
                add(f"{cell}-p{pi}-{s}", f"{op}{SUF[w]} %{s}", regs, "1111" if pi % 2 else "0000")
            # the implicit operand as source
            add(f"{cell}-p{pi}-self", f"{op}{SUF[w]} %{acc}", put({"rdx": UP}, acc, a))
            if w == 8:
                regs = put(put({}, "al", a), "ah", b)
                add(f"{cell}-p{pi}-ah", f"{op}b %ah", regs)
            else:
                regs = put(put({}, "ax", a), "dx", b)
                add(f"{cell}-p{pi}-dx", f"{op}w %dx", regs)

# ---------------------------------------------------------------- imul W16 two and three operands
for pi, (a, b) in enumerate(MP[16]):
    for d, s in [("ax", "bx"), ("r9w", "r10w"), ("si", "si")]:
        regs = put(put({}, d, a), s, b)
        add(f"imul16rr-p{pi}-{d}{s}", f"imulw %{s}, %{d}", regs, "1111" if pi % 2 else "0000")
for v in [0, 1, 0x7fff, 0x8000, 0xffff, 0x0100, 0x00ff]:
    for im in [3, -1, 127, -128, 300, -300, 32767, -32768, 0]:
        for d, s in [("ax", "bx"), ("r9w", "r10w"), ("bx", "bx")]:
            if d == "r9w" and im not in (3, -300):
                continue
            regs = put(put({}, d, 0x1111), s, v)
            add(f"imul16rri-{v:x}-{im}-{d}{s}", f"imulw ${im}, %{s}, %{d}", regs)

# ---------------------------------------------------------------- shld / shrd W16
SX = [(0x8001, 0xfedc), (0x1234, 0x0000), (0xffff, 0x5a5a)]
for op in ["shld", "shrd"]:
    for k in ["i", "cl"]:
        cell = f"{op}16{k}"
        for vi, (a, b) in enumerate(SX):
            for c in CNTS:
                regs = put(put({}, "ax", a), "bx", b)
                fl = "1111" if (vi + c) % 2 else "0000"
                if k == "i":
                    add(f"{cell}-v{vi}-c{c}", f"{op}w ${c}, %bx, %ax", regs, fl)
                else:
                    regs["rcx"] = 0xABCD00 | c
                    add(f"{cell}-v{vi}-c{c}", f"{op}w %cl, %bx, %ax", regs, fl)
        for c in [1, 4, 15, 16, 17, 31]:
            regs = put(put({}, "r9w", 0x8421), "r10w", 0x1248)
            if k == "i":
                add(f"{cell}-rex-c{c}", f"{op}w ${c}, %r10w, %r9w", regs)
                add(f"{cell}-same-c{c}", f"{op}w ${c}, %ax, %ax", put({}, "ax", 0x8421))
            else:
                regs["rcx"] = c
                add(f"{cell}-rex-c{c}", f"{op}w %cl, %r10w, %r9w", regs)
                add(f"{cell}-same-c{c}", f"{op}w %cl, %ax, %ax", put({"rcx": c}, "ax", 0x8421))
                add(f"{cell}-cnt-c{c}", f"{op}w %cl, %cx, %ax", put({"rcx": 0x8400 | c}, "ax", 0x8421))

# ---------------------------------------------------------------- movsx / movzx
for v in [0, 1, 0x7f, 0x80, 0xff]:
    for d, s in [("bx", "al"), ("bx", "ah"), ("r9w", "sil"), ("ax", "al"), ("si", "r10b")]:
        add(f"movsx16_8-{v:x}-{d}{s}", f"movsb{'w'} %{s}, %{d}", put({"rbx": UP}, s, v))
        add(f"movzx16_8-{v:x}-{d}{s}", f"movzb{'w'} %{s}, %{d}", put({"rbx": UP}, s, v))
    for d, s in [("rbx", "al"), ("r9", "sil"), ("rax", "al"), ("r12", "r10b"), ("rbx", "bl")]:
        add(f"movzx64_8-{v:x}-{d}{s}", f"movzbq %{s}, %{d}", put({"rbx": UP, "r9": UP, "r12": UP}, s, v))
for v in [0, 1, 0x7fff, 0x8000, 0xffff, 0xa53c]:
    for d, s in [("rbx", "ax"), ("r9", "si"), ("rax", "ax"), ("r12", "r10w")]:
        add(f"movzx64_16-{v:x}-{d}{s}", f"movzwq %{s}, %{d}", put({"rbx": UP, "r9": UP, "r12": UP}, s, v))

# ---------------------------------------------------------------- mov W8/W16
for w in [8, 16]:
    prs = [("bl", "ah"), ("ah", "bl"), ("bh", "ch"), ("sil", "dil"), ("r9b", "al"), ("al", "r10b"), ("al", "al")] \
        if w == 8 else [("bx", "ax"), ("r9w", "si"), ("ax", "r10w"), ("ax", "ax")]
    for v in [0, 0x80, VALS[w][4], VALS[w][5]]:
        for d, s in prs:
            add(f"mov{w}rr-{v:x}-{d}{s}", f"mov{SUF[w]} %{s}, %{d}", put({"rbx": UP}, s, v))
    dsts = ["al", "ah", "bh", "sil", "r9b"] if w == 8 else ["ax", "bx", "si", "r9w"]
    imms = [0, 0x7f, 0x80, 0xff] if w == 8 else [0, 0x7f, 0x80, 0xff, 0x1234, 0xffff, 0x8000]
    for d in dsts:
        for im in imms:
            add(f"mov{w}ri-{d}-{im:x}", f"mov{SUF[w]} ${im}, %{d}", put({}, d, 0x5a))

# ---------------------------------------------------------------- cmovcc W16
CCS = ["o", "no", "b", "ae", "e", "ne", "be", "a", "s", "ns", "p", "np", "l", "ge", "le", "g"]
for cc in CCS:
    for fl in ["0000", "1000", "0100", "0010", "0001", "0011", "1111"]:
        for d, s in [("ax", "bx"), ("r9w", "r10w")]:
            if d == "r9w" and fl not in ("0000", "1111"):
                continue
            add(f"cmov16-{cc}-{fl}-{d}", f"cmov{cc}w %{s}, %{d}", put(put({}, d, 0x1111), s, 0xbeef), fl)

# ---------------------------------------------------------------- bt W16
for base in [0x0001, 0x8000, 0xaaaa, 0x5555]:
    for off in [0, 1, 15, 16, 17, 31, 32, 0x7fff, 0x8000, 0xffff, 0x10f]:
        add(f"bt16r-{base:x}-{off:x}", "btw %bx, %ax", put(put({}, "ax", base), "bx", off), "0110")
        add(f"bt16r-{base:x}-{off:x}-rex", "btw %r10w, %r9w", put(put({}, "r9w", base), "r10w", off))
    for off in [0, 1, 15, 16, 17, 31, 128, 255]:
        add(f"bt16i-{base:x}-{off}", f"btw ${off}, %ax", put({}, "ax", base), "0110")
        add(f"bt16i-{base:x}-{off}-rex", f"btw ${off}, %r9w", put({}, "r9w", base))
add("bt16r-self", "btw %ax, %ax", {"rax": UP | 0x0013})

# ---------------------------------------------------------------- lea r16
LEA = [("8(%rax)", {"rax": 0x1234}), ("-8(%rax)", {"rax": 0x10004}), ("0x7fff(%rax)", {"rax": 0xffff}),
       ("(%rax,%rbx,4)", {"rax": 0xfff0, "rbx": 0x4005}), ("16(%rax,%rbx,8)", {"rax": UP, "rbx": 3}),
       ("(%r9,%r10,2)", {"r9": 0xabcdef, "r10": 0x123})]
for li, (m, regs) in enumerate(LEA):
    for d in ["cx", "r11w", "ax"]:
        add(f"lea16-{li}-{d}", f"leaw {m}, %{d}", dict(regs, **({"rcx": UP} if d == "cx" else {})))

# ---------------------------------------------------------------- push / pop W16 (record only)
for r in ["ax", "r9w"]:
    add(f"push16-{r}", f"pushw %{r}", put({}, r, 0xbeef))
    add(f"pop16-{r}", f"popw %{r}", put({}, r, 0xbeef))

print("# S6 hardware sweep (generated by gen.py; EXTEND-2 'Stage S6 as landed')")
print("\n".join(rows))
