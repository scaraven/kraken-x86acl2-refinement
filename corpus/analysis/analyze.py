#!/usr/bin/env python3
"""Static scope analysis of x86-64 AT&T assembly against the Kraken <-> x86isa refinement theorem's hypotheses.

Usage:
  analyze.py lines OUT FILE...            write the unique instruction lines (as RustcIngest feeds them to Kraken)
  analyze.py report PARSE_UP PARSE_FORK OUTDIR FILE...
      PARSE_* are the outputs of Kraken's parser (ParseLines.lean, one line each: OK|ERR, Instr term, line) for
      upstream 566929d1 and the kevaundray fork 6930e39.

Per file it splits rustc's functions (`name:` + `.Lfunc_begin<n>:` .. `.Lfunc_end<n>:`; a Kraken example is one
function), computes reachability from the entries, and classifies every instruction:
  K  Kraken parses it (upstream / fork) and its semantics has no `unimplemented` branch for that form;
  X  it is in the regenerated x86isa slice (hand table below, cross-checked against the generated Sail:
     the named semantic function is defined and called from a dispatcher; three-byte 0F38/0F3A legacy maps and
     EVEX are out);
  S  Supported = K and X.
and lists the blockers to the relation R (segment overrides, syscalls, RIP-relative data reads by section,
GOT, absolute addresses, indirect branches and jump tables, external calls, traps, alignment-checked SSE
moves, red-zone and stack use, Kraken `.align` pseudo-instructions).
"""
import collections, json, os, re, sys

SAIL = "/home/devops/riscv-fuzz/sail-x86-from-acl2/output"

# ---------------------------------------------------------------------------------------------------------------
# Lines

def strip_comment(l):
    out, q = [], False
    for c in l:
        if c == '"':
            q = not q
        if c == "#" and not q:
            break
        out.append(c)
    return "".join(out)

LABEL = re.compile(r"^\s*([A-Za-z_.$][A-Za-z0-9_.$]*):+\s*(.*)$")


def norm(l):
    return " ".join(strip_comment(l).replace("\t", " ").split())


def split_addend(l):
    """RustcIngest.splitAddend: a line ending in `<label>+<digits>` is parsed without the addend."""
    parts = l.split("+")
    if len(parts) == 2 and parts[1].isdigit() and (parts[0][-1:].isalnum() or parts[0][-1:] == "_"):
        return parts[0]
    return l


class Fn:
    def __init__(self, name):
        self.name, self.instrs, self.labels = name, [], set()


def parse_file(path):
    """Functions (rustc's, or the whole file), data items (label -> section) and section of each label."""
    lines = open(path, encoding="utf-8", errors="replace").read().split("\n")
    rustc = any(l.strip().startswith(".Lfunc_begin") for l in lines)
    fns, cur, section, end = [], None, ".text", None
    label_section, data_words = {}, collections.defaultdict(list)
    last_data_label = None
    i = 0
    while i < len(lines):
        raw = lines[i]
        l = norm(raw)
        i += 1
        if not l:
            continue
        if l.startswith(".section"):
            section = l.split()[1].rstrip(",")
            continue
        if l in (".text", ".data", ".bss") or l.startswith(".rodata"):
            section = l.split()[0]
            continue
        m = LABEL.match(l)
        if m and not m.group(1).startswith(".") or (m and not rustc):
            pass
        if m:
            lab, rest = m.group(1), m.group(2)
            label_section[lab] = section
            if rustc and i < len(lines) and norm(lines[i]).startswith(".Lfunc_begin"):
                cur = Fn(lab)
                fns.append(cur)
                end = ".Lfunc_end" + norm(lines[i])[len(".Lfunc_begin"):].rstrip(":") + ":"
                i += 1
                continue
            if rustc and cur is not None and l == end:
                cur = None
                continue
            if cur is not None:
                cur.labels.add(lab)
            elif not rustc:
                if not fns:
                    fns.append(Fn(os.path.basename(path)))
                cur = fns[0]
                cur.labels.add(lab)
            if not section.startswith(".text"):
                last_data_label = lab
            m2 = LABEL.match(rest)
            while m2 and cur is not None:
                cur.labels.add(m2.group(1))
                rest = m2.group(2)
                m2 = LABEL.match(rest)
            if not rest:
                continue
            l = rest
        if l.startswith("."):
            if cur is not None and l.split()[0] in (".p2align", ".align", ".balign"):
                cur.instrs.append(("ALIGN", l))
            elif last_data_label and l.split()[0] in (".quad", ".long", ".short", ".byte", ".word", ".value"):
                arg = l.split(None, 1)[1] if len(l.split()) > 1 else ""
                if re.search(r"[A-Za-z_.]", arg):
                    data_words[last_data_label].append(arg)
            continue
        if not rustc and cur is None:
            fns.append(Fn(os.path.basename(path)))
            cur = fns[0]
        if cur is None:
            continue
        cur.instrs.append(("I", l))
    return rustc, fns, label_section, data_words


# ---------------------------------------------------------------------------------------------------------------
# Operands

def split_operands(s):
    ops, depth, cur = [], 0, ""
    for c in s:
        if c == "(":
            depth += 1
        elif c == ")":
            depth -= 1
        if c == "," and depth == 0:
            ops.append(cur.strip())
            cur = ""
        else:
            cur += c
    if cur.strip():
        ops.append(cur.strip())
    return ops


def mnemonic_and_ops(l):
    l = l.replace("rep;", "rep ")
    toks = l.split(None, 1)
    mn = toks[0]
    rest = toks[1] if len(toks) > 1 else ""
    prefix = None
    if mn in ("rep", "repe", "repz", "repne", "repnz", "lock"):
        prefix = mn
        toks = rest.split(None, 1)
        mn = toks[0] if toks else ""
        rest = toks[1] if len(toks) > 1 else ""
    return prefix, mn, split_operands(rest)


NUM = re.compile(r"0[xX][0-9a-fA-F]+|0[bB][01]+|\d+")


def has_symbol(expr):
    """Whether an operand expression names a symbol (not only numbers and operators)."""
    return bool(re.search(r"[A-Za-z_.$]", NUM.sub("", expr)))


def op_kind(o, branch):
    if o.startswith("$"):
        return "imm-sym" if has_symbol(o[1:]) else "imm"
    if o.startswith("*"):
        return "ind-" + op_kind(o[1:], False)
    if o.startswith(("%fs:", "%gs:")):
        return "seg-mem"
    if o.startswith(("%es:", "%ds:", "%ss:", "%cs:")):
        return "esds-mem"
    if o.startswith("%"):
        r = o[1:]
        if r.startswith(("xmm", "ymm", "zmm")):
            return r[:3]
        if r.startswith("k") and r[1:].isdigit():
            return "kreg"
        return "reg"
    if "@GOTPCREL" in o:
        return "mem-got"
    if "(%rip)" in o:
        return "mem-rip"
    if "(" in o:
        disp = o.split("(")[0]
        base = o.split("(")[1]
        if has_symbol(disp):
            return "mem-abs-sym" if base.startswith(",") or base.strip(")") == "" else "mem-sym+reg"
        if base.startswith(","):
            return "mem-nobase"
        return "mem"
    if branch:
        return "label"
    return "mem-abs-sym" if has_symbol(o) else "mem-abs"


BRANCH = re.compile(r"^(j[a-z]+|call[q]?|jmp[q]?|loop)$")


def form(mn, ops):
    br = bool(BRANCH.match(mn))
    return ",".join(op_kind(o, br) for o in ops)


# ---------------------------------------------------------------------------------------------------------------
# x86isa slice: AT&T mnemonic -> (semantic function, in slice, note)

CC = r"(o|no|b|c|nae|ae|nb|nc|e|z|ne|nz|be|na|a|nbe|s|ns|p|pe|np|po|l|nge|ge|nl|le|ng|g|nle)"
SFX = r"[bwlq]?"
GPR_TABLE = [
    (rf"^mov{SFX}$|^movabs[q]?$", "x86_mov_op_en_mr|x86_mov_op_en_rm|x86_mov_op_en_mi|x86_mov_op_en_oi"),
    (r"^movz(bw|bl|bq|wl|wq)$", "x86_movzx"),
    (r"^movs(bw|bl|bq|wl|wq)$", "x86_movsx"),
    (r"^movslq$", "x86_movsxd"),
    (rf"^lea{SFX}$", "x86_lea"),
    (rf"^(add|adc|sub|sbb|or|and|xor|cmp){SFX}$",
     "x86_add_adc_sub_sbb_or_and_xor_cmp_g_e|x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g|"
     "x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i|x86_add_adc_sub_sbb_or_and_xor_cmp_test_rax_i"),
    (rf"^test{SFX}$", "x86_add_xadd_adc_sub_sbb_or_and_xor_cmp_test_e_g|x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_i"),
    (rf"^(inc|dec){SFX}$", "x86_inc_dec_fe_ff"),
    (rf"^(neg|not){SFX}$", "x86_not_neg_f6_f7"),
    (rf"^mul{SFX}$", "x86_mul"),
    (rf"^imul{SFX}$", "x86_imul_op_en_m|x86_imul_op_en_rm|x86_imul_op_en_rmi"),
    (rf"^div{SFX}$", "x86_div"),
    (rf"^idiv{SFX}$", "x86_idiv"),
    (rf"^(shl|shr|sar|sal|rol|ror|rcl|rcr){SFX}$", "x86_sal_sar_shl_shr_rcl_rcr_rol_ror"),
    (rf"^(shld|shrd){SFX}$", "x86_shld_shrd"),
    (r"^bswap[lq]?$", "x86_bswap"),
    (rf"^bt{SFX}$", "x86_bt_0f_a3|x86_bt_bts_btr_btc_0f_ba"),
    (rf"^bts{SFX}$", "x86_bts_0f_ab|x86_bt_bts_btr_btc_0f_ba"),
    (rf"^bsr{SFX}$", "x86_bsr"), (rf"^bsf{SFX}$", "x86_bsf"),
    (rf"^popcnt{SFX}$", "x86_popcnt"), (rf"^lzcnt{SFX}$", "x86_lzcnt"), (rf"^tzcnt{SFX}$", "x86_tzcnt"),
    (rf"^set{CC}b?$", "x86_setcc"),
    (rf"^cmov{CC}{SFX}$", "x86_cmovcc"),
    (rf"^j{CC}$", "x86_one_byte_jcc|x86_two_byte_jcc"),
    (r"^jmp[q]?$", "x86_near_jmp_op_en_d|x86_near_jmp_op_en_m"),
    (r"^call[q]?$", "x86_call_e8_op_en_m|x86_call_ff_2_op_en_m"),
    (r"^ret[q]?$", "x86_ret"),
    (r"^push[wq]?$", "x86_push_general_register|x86_push_ev|x86_push_i"),
    (r"^pop[wq]?$", "x86_pop_general_register|x86_pop_ev"),
    (r"^nop[wlq]?$", "x86_one_byte_nop|x86_two_byte_nop"),
    (r"^(cld|std|clc|stc|cmc)$", "x86_cmc_clc_stc_cld_std"),
    (r"^movs[bwlq]$", "x86_movs"), (r"^stos[bwlq]$", "x86_stos"),
    (r"^(cqto|cltd|cwtd|cqo|cdq|cwd)$", "x86_cwd_cdq_cqo"), (r"^(cltq|cwtl|cbtw|cdqe|cwde|cbw)$", "x86_cbw_cwd_cdqe"),
    (rf"^xchg{SFX}$", "x86_xchg"), (rf"^cmpxchg{SFX}$", "x86_cmpxchg"),
    (r"^(lahf|sahf)$", "x86_lahf|x86_sahf"),
    # VEX BMI1/BMI2 (dispatched from vex_opcodes_dispatch)
    (r"^andn[lq]?$", "x86_andn"), (r"^mulx[lq]?$", "x86_mulx"), (r"^rorx[lq]?$", "x86_rorx"),
    (r"^(sarx|shlx|shrx)[lq]?$", "x86_sarx_shlx_shrx"), (r"^blsi[lq]?$", "x86_blsi"),
    # SSE moves and integer (books move-sse, logical, padd, psub, pshuf)
    (r"^movaps$|^movapd$", "x86_movaps_movapd_op_en_rm|x86_movaps_movapd_op_en_mr"),
    (r"^movups$|^movupd$|^movdqu$", "x86_movups_movupd_movdqu_op_en_rm|x86_movups_movupd_movdqu_op_en_mr"),
    (r"^movdqa$", "x86_movdqa_to_xmm|x86_movdqa_from_xmm"),
    (r"^movd$", "x86_movd_movq_to_xmm|x86_movd_movq_from_xmm"),
    (r"^movss$", "x86_movss_movsd_op_en_rm|x86_movss_movsd_op_en_mr"),
    (r"^(pxor|pand|pandn|por|xorps|xorpd|andps|andpd|andnps|andnpd|orps|orpd)$", "x86_andp?_andnp?_orp?_xorp?_pand_pandn_por_pxor_op_en_rm"),
    (r"^(vpxor|vpand|vpandn|vpor|vxorps|vxorpd|vandps|vandpd|vandnps|vandnpd|vorps|vorpd)$",
     "x86_vandp?_vandnp?_vorp?_vxorp?_vpand_vpandn_vpor_vpxor_vex"),
    (r"^padd[bwdq]$", "x86_paddb_paddw_paddd_paddq_sse"),
    (r"^psub[bwdq]$", "x86_psubb_psubw_psubd_psubq_sse"),
    (r"^pshufd$", "x86_pshufd"), (r"^pshuflw$", "x86_pshuflw"), (r"^pshufhw$", "x86_pshufhw"),
    (r"^pcmpeq[bwd]$", "x86_pcmpeqb_pcmpeqw_pcmpeqd_sse"),
    # VEX moves and integer
    (r"^vmov(ups|upd|dqu)$", "x86_vmovups_vmovupd_vmovdqu_vex_a|x86_vmovups_vmovupd_vmovdqu_vex_b"),
    (r"^vmov(aps|apd|dqa)$", "x86_vmovaps_vmovapd_vmovdqa_vex_a|x86_vmovaps_vmovapd_vmovdqa_vex_b"),
    (r"^vzeroupper$", "x86_vzeroupper"),
    (r"^vpadd[bwdq]$", "x86_vpaddb_vpaddw_vpaddd_vpaddq_vex"),
    (r"^vpsub[bwdq]$", "x86_vpsubb_vpsubw_vpsubd_vpsubq_vex"),
]
# Named out of slice (x86isa has them but the slice stubs them, or x86isa lacks them).
OUT_TABLE = [
    (r"^(movbe[wlq]?|adcx[lq]?|adox[lq]?)$", "legacy three-byte map 0F 38: three_byte_opcode_decode_and_execute is a model-error stub"),
    (r"^(pshufb|palignr|pblendw|pblendvb|pmovzx..|pmaddubsw|ptest)$", "three-byte 0F 38/0F 3A (absent from x86isa / stubbed)"),
    (r"^sha256", "SHA extensions: absent from x86isa"),
    (r"^(addps|subps|mulps|divps|addpd|subpd|adds[sd]|subs[sd]|muls[sd]|divs[sd]|sqrt..|cvt.*|ucomis.|comis.)$", "SSE FP arithmetic: needs ACL2 RTL, stubbed"),
    (r"^(punpck.*|psll.*|psrl.*|psra.*|pmovmskb|packuswb|psadbw|pcmpgt.)$", "SSE integer op stubbed in the slice (auxiliary.sail)"),
    (r"^movq$", "MOVQ to/from XMM is in slice; GPR movq handled by mov table"),
    (r"^bzhi[lq]?$", "BMI2 BZHI: no x86isa semantic function"),
    (r"^ud2$", "UD2: #UD in x86isa (a fault: no successful step); in the ingested programs a trap byteArray"),
    (r"^(syscall|int|int3|hlt|cpuid|rdtsc|rdrand)$", "system / environment"),
    (r"^k[a-z]+$", "AVX-512 mask register op: no EVEX semantics in the slice"),
    (r"^v", "AVX/AVX2/AVX-512 op outside the VEX subset the slice translates"),
    (r"^(fld|fst|fadd|fmul|emms)", "x87/MMX: out of slice"),
]

_defined = None
_called = None


def sail_facts():
    global _defined, _called
    if _defined is None:
        _defined, _called = set(), collections.Counter()
        for f in os.listdir(SAIL):
            if not f.endswith(".sail"):
                continue
            t = open(os.path.join(SAIL, f)).read()
            _defined |= set(re.findall(r"^function (?:clause )?(x86_[a-z0-9_?]+)", t, re.M))
            if "dispatch" in f or f in ("x86.sail", "opcode_ext.sail", "step.sail"):
                for m in re.finditer(r"(?<![a-z_])(x86_[a-z0-9_?]+)\(", t):
                    _called[m.group(1)] += 1
    return _defined, _called


def x86isa_class(mn, ops):
    d, c = sail_facts()
    if mn == "movq" and any(o.startswith("%xmm") for o in ops):
        fns = "x86_movd_movq_to_xmm|x86_movd_movq_from_xmm|x86_movq_to_xmm_mem|x86_movq_from_xmm_mem"
        ok = all(f in d for f in fns.split("|")[:2])
        return ok, fns, "SSE MOVQ"
    if mn == "movsd" and any(o.startswith("%xmm") for o in ops):
        return True, "x86_movss_movsd_op_en_rm|x86_movss_movsd_op_en_mr", "SSE MOVSD"
    if any(o.startswith(("%ymm", "%zmm")) for o in ops) and not mn.startswith("v"):
        return False, "", "ymm/zmm operand"
    for pat, fns in GPR_TABLE:
        if re.match(pat, mn):
            names = fns.split("|")
            missing = [f for f in names if f not in d]
            uncalled = [f for f in names if c[f] == 0]
            if any(o.startswith(("%ymm", "%zmm")) for o in ops) and mn.startswith("v") and "%zmm" in " ".join(ops):
                return False, fns, "EVEX/zmm form"
            if missing or len(uncalled) == len(names):
                return False, fns, f"not defined/dispatched: {missing or uncalled}"
            return True, fns, ""
    for pat, note in OUT_TABLE:
        if re.match(pat, mn):
            return False, "", note
    return False, "", "unclassified (assumed out)"


# ---------------------------------------------------------------------------------------------------------------
# Kraken

def load_parse(path):
    res = {}
    for l in open(path, encoding="utf-8"):
        l = l.rstrip("\n")
        st, term, src = l.split("\t", 2)
        res[src] = (st, term)
    return res


def kraken_class(entry):
    """(parses, semantics-total for this form, note)."""
    if entry is None:
        return False, False, "not parsed (missing)"
    st, term = entry
    if st != "OK":
        return False, False, "parse error: " + term[:60]
    if "Operation.bt " in term or "Operation.bts " in term:
        if "(Width.W8)" in term.split("(Operation")[0]:
            return True, False, "8-bit bt: unimplemented"
    if term.startswith("Instr.avx") and "RegOrMem.mem" not in term and "AvxRegOrMem.mem" not in term:
        pass
    if "nopalign" in term:
        return True, True, "Kraken .align pseudo-instruction (layout-dependent size)"
    return True, True, ""


# ---------------------------------------------------------------------------------------------------------------

def unique_lines(files):
    seen = []
    s = set()
    for f in files:
        _, fns, _, _ = parse_file(f)
        for fn in fns:
            for kind, l in fn.instrs:
                if kind == "ALIGN":
                    k = l.split()
                    n = int(k[1].rstrip(","))
                    l = f".align {2 ** n}" if k[0] == ".p2align" else l
                p = split_addend(l)
                if p not in s:
                    s.add(p)
                    seen.append(p)
    return seen


def align_line(l):
    k = l.split()
    return f".align {2 ** int(k[1].rstrip(','))}" if k[0] == ".p2align" else l


def call_targets(fn, fnames):
    out = set()
    for kind, l in fn.instrs:
        if kind != "I":
            continue
        _, mn, ops = mnemonic_and_ops(l)
        for o in ops:
            for t in re.findall(r"[A-Za-z_$][A-Za-z0-9_$.]*", o.replace("%", " %")):
                if t in fnames and t != fn.name:
                    out.add(t)
    return out


PANIC = ("panicking", "panic_fmt", "slice_index_fail", "unwrap_failed", "rust_begin_unwind", "expect_failed",
         "panic_bounds_check", "index_len_fail", "order_fail", "handle_alloc_error", "capacity_overflow",
         "alloc_error", "rust_oom", "slice_error_fail", "begin_panic", "assert_failed", "panic_const", "panic_nounwind",
         "raw_vec12handle_error", "unwrap_failed", "result13unwrap")


def is_panic(sym):
    """A panic or abort entry: RustcIngest replaces `core`'s with a trap and does not enter it."""
    return any(p in sym for p in PANIC)


def analyse(path, up, fork, entries_override=None):
    rustc, fns, label_section, data_words = parse_file(path)
    fnames = {f.name for f in fns}
    graph = {f.name: call_targets(f, fnames) for f in fns}
    # data words naming functions (vtables, jump tables of function pointers)
    for lab, words in data_words.items():
        for w in words:
            for t in re.findall(r"[A-Za-z_$][A-Za-z0-9_$.]*", w):
                if t in fnames:
                    graph.setdefault("<data>", set()).add(t)
    entries = entries_override or [f for f in ("xmss_verify", "sphincs_verify", "leanvm_verify", "da_verify_cell")
                                   if f in fnames] or [f.name for f in fns]
    reach = {}
    for e in entries:
        # Functions named in data words (vtables, function-pointer tables) are indirect-call targets: taken as
        # roots too (an over-approximation of indirect reachability).
        seen, todo = set(), [e] + sorted(graph.get("<data>", ()))
        while todo:
            x = todo.pop()
            if x in seen or (rustc and is_panic(x)):
                continue
            seen.add(x)
            todo.extend(graph.get(x, ()))
        reach[e] = seen
    vtable_fns = graph.get("<data>", set())

    hist = collections.Counter()
    forms = collections.Counter()
    per_fn = {}
    for f in fns:
        info = dict(n=0, K_up=0, K_fork=0, X=0, S_up=0, S_fork=0, blockers=collections.Counter(),
                    unsupported=collections.Counter(), stack=0, rip_sections=collections.Counter(),
                    externals=set())
        for kind, l in f.instrs:
            if kind == "ALIGN":
                info["blockers"]["kraken .align pseudo-instruction (nopalign)"] += 1
                continue
            prefix, mn, ops = mnemonic_and_ops(l)
            fm = form(mn, ops)
            key = (prefix + " " if prefix else "") + mn
            hist[key] += 1
            forms[(key, fm)] += 1
            info["n"] += 1
            p = split_addend(l)
            kup = kraken_class(up.get(p))
            kfk = kraken_class(fork.get(p))
            x, xfn, xnote = x86isa_class(mn, ops)
            ku, kf = kup[0] and kup[1], kfk[0] and kfk[1]
            info["K_up"] += ku
            info["K_fork"] += kf
            info["X"] += x
            info["S_up"] += ku and x
            info["S_fork"] += kf and x
            if not (kf and x):
                why = []
                if not kf:
                    why.append("K-fork:" + (kfk[2] or "sem"))
                if not ku:
                    why.append("K-up")
                if not x:
                    why.append("X:" + xnote)
                info["unsupported"][f"{key} [{fm}] " + "; ".join(why)] += 1
            # blockers
            kinds = fm.split(",") if fm else []
            if any(k == "seg-mem" for k in kinds) or re.search(r"%[fg]s:", l):
                info["blockers"]["segment override (fs/gs)"] += 1
            if mn in ("syscall", "int", "sysenter"):
                info["blockers"]["syscall"] += 1
            if "mem-got" in kinds:
                info["blockers"]["GOT slot load (sym@GOTPCREL)"] += 1
            if "ind-mem-got" in kinds:
                info["blockers"]["indirect call/jmp through GOT"] += 1
            if any(k in ("ind-reg", "ind-mem", "ind-mem-rip", "ind-mem-sym+reg", "ind-mem-abs-sym") for k in kinds):
                info["blockers"]["indirect call/jmp (register/memory)"] += 1
            if any(k in ("mem-abs-sym", "mem-sym+reg", "imm-sym", "mem-abs") for k in kinds) \
                    and not BRANCH.match(mn) and not mn.startswith("nop"):
                info["blockers"]["absolute address (sym as disp/imm)"] += 1
            if "mem-rip" in kinds:
                for o in ops:
                    if "(%rip)" in o:
                        sym = o.split("(")[0].split("+")[0].split("-")[0]
                        sec = label_section.get(sym, "undefined" if sym else "pc")
                        if sym in fnames:
                            sec = ".text(function address)"
                        info["rip_sections"][sec] += 1
                        if mn.startswith("lea") and sec.startswith(".text"):
                            info["blockers"]["function address taken (lea fn(%rip))"] += 1
                        elif sec.startswith(".text") and not mn.startswith("lea"):
                            info["blockers"]["RIP-relative read of a label in .text (data directive in code)"] += 1
                        elif sec.startswith(".text") or sec == "pc":
                            pass
                        else:
                            info["blockers"][f"RIP-relative data reference into {sec.split('.')[1] if '.' in sec else sec}"] += 1
            if BRANCH.match(mn) and mn.startswith("call") and ops and op_kind(ops[0], True) == "label":
                t = ops[0]
                if t not in fnames and t not in f.labels:
                    info["externals"].add(t)
                    info["blockers"]["external call"] += 1
            if mn == "ud2":
                info["blockers"]["ud2 trap (panic/abort path)"] += 1
            if mn in ("movaps", "movapd", "movdqa", "vmovaps", "vmovdqa", "vmovdqa64", "vmovdqa32") and \
                    any(k.startswith("mem") for k in kinds):
                info["blockers"]["alignment-checked SSE/AVX memory access"] += 1
            if mn.startswith("sub") and len(ops) == 2 and ops[1] == "%rsp" and ops[0].startswith("$"):
                try:
                    info["stack"] = max(info["stack"], int(ops[0][1:], 0))
                except ValueError:
                    pass
            if any(re.match(r"^-\d+\(%rsp\)", o) for o in ops):
                info["blockers"]["red zone (negative offset from %rsp)"] += 1
            if mn in ("rep",) or prefix in ("rep", "repe", "repne"):
                info["blockers"]["rep string instruction (x86isa: one iteration per step)"] += 1
        info["externals"] = sorted(info["externals"])
        per_fn[f.name] = info
    jt = [lab for lab, ws in data_words.items() if any(".LBB" in w for w in ws)]
    return dict(path=path, rustc=rustc, fns=per_fn, entries=entries, reach={k: sorted(v) for k, v in reach.items()},
                vtable_fns=sorted(vtable_fns), hist=hist, forms=forms, jump_tables=jt,
                data_sections=collections.Counter(label_section[l].split(",")[0].split("..")[0] for l in label_section
                                                  if not label_section[l].startswith((".text", ".debug", ".note"))))


def short(name):
    m = re.findall(r"\d+([A-Za-z_][A-Za-z0-9_]*)", name)
    if name.startswith("_R") and m:
        return "::".join(m[-3:])
    return name


def report(up, fork, outdir, files):
    os.makedirs(outdir, exist_ok=True)
    summary = []
    for path in files:
        r = analyse(path, up, fork)
        base = os.path.basename(path).rsplit(".", 1)[0]
        fns = r["fns"]
        reach_all = set().union(*r["reach"].values()) if r["reach"] else set()
        lines = [f"# {base}", "", f"source: `{path}`", ""]
        tot = collections.Counter()
        core0 = reach_all if r["rustc"] else set(fns)
        for n, i in fns.items():
            if n not in core0:
                continue
            for k in ("n", "K_up", "K_fork", "X", "S_up", "S_fork"):
                tot[k] += i[k]
        def pct(a, b):
            return f"{a}/{b} ({100*a/b:.1f}%)" if b else "0/0"
        core = sorted(reach_all) if r["rustc"] else list(fns)
        full_up = [n for n in core if fns[n]["n"] and fns[n]["S_up"] == fns[n]["n"]]
        full_fk = [n for n in core if fns[n]["n"] and fns[n]["S_fork"] == fns[n]["n"]]
        # Hard: no initial state satisfies R and reaches them in Kraken with a successful matching x86isa step.
        hard = ("segment override (fs/gs)", "syscall", "external call")
        clean_fk = [n for n in full_fk if not any(fns[n]["blockers"][h] for h in hard)]
        lines += ["| metric | value |", "|---|---|",
                  f"| functions in file | {len(fns)} |",
                  f"| core functions (reachable from {', '.join(r['entries'])}, panic entries not entered) | {len(core)} |",
                  f"| instructions in core functions (all rows below count core functions only) | {tot['n']} |",
                  f"| Kraken parses+semantics, upstream 566929d1 | {pct(tot['K_up'], tot['n'])} |",
                  f"| Kraken parses+semantics, fork 6930e39 | {pct(tot['K_fork'], tot['n'])} |",
                  f"| x86isa slice | {pct(tot['X'], tot['n'])} |",
                  f"| Supported (upstream ∧ slice) | {pct(tot['S_up'], tot['n'])} |",
                  f"| Supported (fork ∧ slice) | {pct(tot['S_fork'], tot['n'])} |",
                  f"| core functions fully Supported (upstream) | {pct(len(full_up), len(core))} |",
                  f"| core functions fully Supported (fork) | {pct(len(full_fk), len(core))} |",
                  f"| ... and free of hard R blockers (fork) | {pct(len(clean_fk), len(core))} |",
                  f"| jump tables (data words naming .LBB) | {len(r['jump_tables'])} |",
                  f"| functions referenced from data (vtables/fn pointers) | {len(r['vtable_fns'])} |",
                  f"| data labels by section | {dict(r['data_sections'])} |", ""]
        # per entry
        lines += ["## Per entry (functions reachable by direct reference)", "",
                  "| entry | fns | instrs | Supported fork | Supported upstream | fully-Supported fns (fork) | blockers |",
                  "|---|---|---|---|---|---|---|"]
        entry_rows = {}
        for e, rs in r["reach"].items():
            n = sum(fns[x]["n"] for x in rs)
            sf = sum(fns[x]["S_fork"] for x in rs)
            su = sum(fns[x]["S_up"] for x in rs)
            ff = sum(1 for x in rs if fns[x]["n"] and fns[x]["S_fork"] == fns[x]["n"])
            bl = collections.Counter()
            for x in rs:
                bl.update(fns[x]["blockers"])
            lines.append(f"| {e} | {len(rs)} | {n} | {pct(sf, n)} | {pct(su, n)} | {ff}/{len(rs)} | "
                         + "; ".join(f"{k}: {v}" for k, v in sorted(bl.items())) + " |")
            entry_rows[e] = dict(fns=len(rs), n=n, S_fork=sf, S_up=su, full_fork=ff, blockers=dict(bl))
        lines.append("")
        # unsupported instruction forms
        uns = collections.Counter()
        for n, i in fns.items():
            if n in core0:
                uns.update(i["unsupported"])
        lines += ["## Instructions outside Supported in core functions (count, form, reason)", ""]
        for k, v in uns.most_common(60):
            lines.append(f"- {v} × `{k}`")
        if len(uns) > 60:
            lines.append(f"- ... {len(uns) - 60} more forms")
        lines.append("")
        lines += ["## Per function", "",
                  "| function | reach | instrs | S fork | S up | stack sub | RIP-rel targets | blockers |",
                  "|---|---|---|---|---|---|---|---|"]
        for n, i in sorted(fns.items(), key=lambda kv: -kv[1]["n"]):
            lines.append(f"| `{short(n)}` | {'core' if n in core0 else ('panic' if is_panic(n) else 'n')} | {i['n']} | {i['S_fork']} | {i['S_up']} | "
                         f"{i['stack']} | {dict(i['rip_sections'])} | "
                         + "; ".join(f"{k}: {v}" for k, v in sorted(i["blockers"].items())) + " |")
        lines.append("")
        lines += ["## Mnemonic histogram", "", " ".join(f"{k}:{v}" for k, v in r["hist"].most_common()), ""]
        lines += ["## Operand-form histogram (top 80)", ""]
        for (k, fm), v in r["forms"].most_common(80):
            lines.append(f"- {v} × {k} {fm}")
        open(os.path.join(outdir, base + ".md"), "w").write("\n".join(lines) + "\n")
        bl_core = collections.Counter()
        stack = 0
        for n in core:
            bl_core.update(fns[n]["blockers"])
            stack = max(stack, fns[n]["stack"])
        summary.append(dict(file=base, functions=len(fns), reachable=len(core), **tot, blockers=dict(bl_core),
                            max_stack_sub=stack,
                            full_fork=len(full_fk), full_up=len(full_up), clean_fork=len(clean_fk),
                            entries=entry_rows, jump_tables=len(r["jump_tables"]),
                            vtable_fns=len(r["vtable_fns"])))
    json.dump(summary, open(os.path.join(outdir, "summary.json"), "w"), indent=1)
    # summary table
    rows = ["| program | fns: file (core) | core instrs | K up | K fork | X slice | S up | S fork | fully-S core fns, fork | + no hard R blocker |",
            "|---|---|---|---|---|---|---|---|---|---|"]
    for s in summary:
        n = s["n"] or 1
        rows.append(f"| {s['file']} | {s['functions']} ({s['reachable']}) | {s['n']} | {100*s['K_up']/n:.1f}% | "
                    f"{100*s['K_fork']/n:.1f}% | {100*s['X']/n:.1f}% | {100*s['S_up']/n:.1f}% | {100*s['S_fork']/n:.1f}% | "
                    f"{s['full_fork']}/{s['reachable']} | {s['clean_fork']}/{s['reachable']} |")
    cols = [("GOT", "GOT slot load (sym@GOTPCREL)", "indirect call/jmp through GOT"),
            ("ind.call/jmp reg", "indirect call/jmp (register/memory)"),
            ("fn addr taken", "function address taken (lea fn(%rip))"),
            ("rodata refs", "RIP-relative data reference into rodata"),
            ("bss/data refs", "RIP-relative data reference into bss", "RIP-relative data reference into data"),
            ("abs addr", "absolute address (sym as disp/imm)"),
            ("read of .text label", "RIP-relative read of a label in .text (data directive in code)"),
            ("ext call", "external call"), ("fs/gs", "segment override (fs/gs)"),
            (".align", "kraken .align pseudo-instruction (nopalign)"),
            ("red zone", "red zone (negative offset from %rsp)"),
            ("rep", "rep string instruction (x86isa: one iteration per step)"),
            ("aligned SSE mem", "alignment-checked SSE/AVX memory access")]
    rows += ["", "Blocker / condition counts in core functions (instruction occurrences):", "",
             "| program | " + " | ".join(c[0] for c in cols) + " | jump tables | fns in data | max `sub $N,%rsp` |",
             "|---|" + "---|" * (len(cols) + 3)]
    for s_ in summary:
        b = s_["blockers"]
        rows.append(f"| {s_['file']} | " + " | ".join(str(sum(b.get(k, 0) for k in c[1:])) for c in cols)
                    + f" | {s_['jump_tables']} | {s_['vtable_fns']} | {s_['max_stack_sub']} |")
    open(os.path.join(outdir, "SUMMARY.md"), "w").write("\n".join(rows) + "\n")
    print("\n".join(rows))


if __name__ == "__main__":
    if sys.argv[1] == "lines":
        files = sys.argv[3:]
        ls = []
        seen = set()
        for f in files:
            _, fns, _, _ = parse_file(f)
            for fn in fns:
                for kind, l in fn.instrs:
                    p = align_line(l) if kind == "ALIGN" else split_addend(l)
                    if p not in seen:
                        seen.add(p)
                        ls.append(p)
        open(sys.argv[2], "w").write("\n".join(ls) + "\n")
        print(len(ls), "unique lines")
    elif sys.argv[1] == "report":
        report(load_parse(sys.argv[2]), load_parse(sys.argv[3]), sys.argv[4], sys.argv[5:])
