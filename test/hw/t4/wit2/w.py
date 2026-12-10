# Independent computation of the T4 shld/shrd W16 witness run from the x86 definitions
# (SDM: SHLD dest = high bits of (dest:src) << n; SHRD dest = low bits of (src:dest) >> n;
# count masked to 5 bits; result undefined if count > 16 for 16-bit operands).
M64 = (1 << 64) - 1
def lo16(x): return x & 0xFFFF
def setlo16(x, v): return (x & ~0xFFFF & M64) | v
def shld16(d, s, n):
    n &= 31
    assert n <= 16
    return ((d << 16 | s) << n >> 16) & 0xFFFF
def shrd16(d, s, n):
    n &= 31
    assert n <= 16
    return ((s << 16 | d) >> n) & 0xFFFF
r = dict(rax=0x11111111111181F3, rcx=0xCCCCCCCCCCCC0021, rdx=0xDDDDDDDDDDDDA5C3,
         rbx=0xBBBBBBBBBBBB7001, rsi=0x123456789ABC4DE7, r9=0x9999999999993C5A,
         r10=0xAAAAAAAAAAAA0F0F)
def show(k):
    print(k, {a: hex(b) for a, b in r.items()})
show(0)
r['rax'] = setlo16(r['rax'], shld16(lo16(r['rax']), lo16(r['rcx']), 4)); show(1)
r['rdx'] = setlo16(r['rdx'], shld16(lo16(r['rdx']), lo16(r['rsi']), r['rcx'] & 0xFF)); show(2)
r['rbx'] = setlo16(r['rbx'], shrd16(lo16(r['rbx']), lo16(r['rdx']), r['rcx'] & 0xFF)); show(3)
print("directive 3: shrd r9w, r10w, 20: masked count", 20 & 31, "> 16: r9's low word undefined")
