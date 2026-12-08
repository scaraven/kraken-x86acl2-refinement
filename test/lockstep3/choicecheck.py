#!/usr/bin/env python3
"""Cells meeting >= 100 steps and >= 10 start states but seen under fewer than 3 choice sources:
check that the missing source is the one that cannot produce the cell's value of a flag x86isa
leaves undefined (trivial gives 0, all-ones gives 1): OF of shifts/rotates, SF and ZF of imul.
Usage: choicecheck.py DIR (forms.*.jsonl rows). Prints counts per mnemonic and verdict.
"""
import json,sys,glob
from collections import defaultdict
cells=defaultdict(lambda:[0,set(),set()])
for f in glob.glob(sys.argv[1]+'/forms.*.jsonl'):
    for l in open(f):
        r=json.loads(l)
        st=r.get('result',{}).get('stats')
        if not st: continue
        fs=st['forms'].get(r['form'])
        if not fs: continue
        for c,n in fs['classes'].items():
            x=cells[(r['form'],c)]; x[0]+=n; x[1].add(r['seed']); x[2].add(r['choice'])
from collections import Counter
pat=Counter()
for (f,c),(n,s,ch) in sorted(cells.items()):
    if n>=100 and len(s)>=10 and len(ch)<3:
        mn=f.split()[0]; O=c[7]; S=c[5]; Z=c[3]
        if mn=='imul':
            exp=set()
            if (S,Z)!=('0','0'): exp.add('trivial')
            if (S,Z)!=('1','1'): exp.add('ones')
        else:
            exp={'trivial'} if O=='1' else {'ones'}
        missing={'trivial','ones','random'}-ch
        pat[(mn, 'consistent' if missing==exp else f'missing {missing} expected {exp}')]+=1
for k,v in sorted(pat.items()): print(v,k)
