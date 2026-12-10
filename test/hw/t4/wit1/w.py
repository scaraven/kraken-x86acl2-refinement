M=[0x81,0x02,0x03,0xF4,0x85,0x86,0x07,0x88,0x09,0x8A,0x0B,0x0C,0x0D,0x0E,0x0F,0x10]
def ld(a,n): return int.from_bytes(bytes(M[a-0x600000:a-0x600000+n]),'little')
def sx(v,b): return v-(1<<b) if v>>(b-1)&1 else v
R=dict(rax=0x11111111111111F3,rcx=0xCCCCCCCCCCCC0007,rdx=0xDDDDDDDDDDDDDDDD,rsi=0x600000,r8=1,r9=0x9999999999999999)
def set16(r,v): R[r]=(R[r]&~0xFFFF)|(v&0xFFFF)
def pr(k): print(k,{x:hex(y) for x,y in R.items()})
pr(0)
v=ld(0x600000,1); p=(R['rax']&0xFF)*v; set16('rax',p); pr(1)
v=ld(0x600003,1); p=sx(R['rax']&0xFF,8)*sx(v,8); set16('rax',p); pr(2)
v=ld(0x600004,2); p=(R['rax']&0xFFFF)*v; set16('rax',p); set16('rdx',p>>16); pr(3)
v=ld(0x600006,2); p=sx(R['rax']&0xFFFF,16)*sx(v,16); set16('rax',p); set16('rdx',p>>16); pr(4)
v=ld(0x600008,2); p=sx(R['rcx']&0xFFFF,16)*sx(v,16); set16('rcx',p); pr(5)
v=ld(0x60000A,2); p=sx(v,16)*0x1234; set16('r9',p); pr(6)
v=ld(0x600000,2); p=sx(v,16)*-3; set16('rdx',p); pr(7)
