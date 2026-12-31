import sys,os
i=int(sys.argv[1]);os.environ['U']='512' if i==4 else '256'
from gen2 import *
L=lambda z:'['+','.join('(%d,%d)'%x for x in z)+']'
def cell(c): return '⟨%d,%d,%d,%d,%d,%d,%d,%d,%s,%s⟩'%(c['k'],c['cl'],c['x0'],c['x1'],*c['ka'],*c['la'],','.join('(%d,%d)'%x for x in (c['r'] or [(0,0)]*4)),L(c['w']))
C,cs=cells(i);S=[(j,x) for j,c in enumerate(cs) for x in ((3,) if c['cl']==0 else (2,0))]
nz=[g for g in range(C['R']) if any(c['w'][g]!=(0,0) for c in cs)]
for c in cs: c['w']=[c['w'][g] for g in nz]
def tr(s):
    r=next(s)
    if r=='L': return '.L '+' '.join(next(s) for _ in range(4))
    k=next(s);return f'.S {k} ({tr(s)}) ({tr(s)})'
def rows(): 
    for l in open(f'/home/claude/leanwork/cert2/s{i}.txt'):
        p=l.split();yield int(p[0]),int(p[1]),tr(iter(p[3:]))
f1,f2=STR[i];phi=f'⟨{int(f1*32)},{int(f2*32)},32⟩';B=C['b']*1000;assert B.denominator==1
W=int(sys.argv[2])
