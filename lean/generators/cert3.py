"""Reads the certificate of all-graphs/ (multipliers.txt, boxes.tree) for the generator make_roots.py."""
from fractions import Fraction as Q
from math import lcm
class Cell: pass
def load(mf):
    """the 36 cells; B = b0 + b1 p on each cell with p >= 0"""
    L=[l.split() for l in open(mf) if l.strip()];v=list(map(Q,L[1][1:]));kn=v[0::2];kb=v[1::2];Cs=[]
    for l in L[4:]:
        C=Cell();C.cl=int(l[0]);C.hand=l[1]=='1';C.pl,C.ph,_,C.mh,C.k,C.z0,C.z1,C.z2,C.w=map(Q,l[2:]);C.pos=C.pl>=0;C.b0=C.b1=Q(0)
        if C.pos:
            for a,b,c,d in zip(kn,kn[1:],kb,kb[1:]):
                if a<=C.pl and C.ph<=b: C.b1=(d-c)/(b-a);C.b0=c-C.b1*a
        Cs.append(C)
    return Cs
# variable numbers of the tree file (p_u m_u p_v m_v t y) -> those of Lean (y t m_u p_u m_v p_v)
VAR=[3,2,5,4,1,0]
def trees(tf):
    """list of (i, j, tree); tree = ('S', k, lower, upper) or ('L', zu, zv, Y)"""
    it=(l.split() for l in open(tf))
    def rd():
        r=next(it)
        if r[0]=='S': k=VAR[int(r[1])];a=rd();return ('S',k,a,rd())
        return ('L',int(r[1]),int(r[2]),list(map(int,r[3:])))
    return [(int(r[1]),int(r[2]),rd()) for r in it]
def iv(l,h):
    d=lcm(l.denominator,h.denominator);return (int(l*d),int(h*d),d)
def split(v):
    l,u,d=v;return (2*l,l+u,2*d),(l+u,2*u,2*d)
def rootbox(Cu,Cv):
    """order y t m_u p_u m_v p_v, entries (l, u, d) for [l/d, u/d]"""
    m=lambda C:(0,C.mh.numerator,C.mh.denominator)
    return [(0,1,7),(-1,4,2),m(Cu),iv(Cu.pl,Cu.ph),m(Cv),iv(Cv.pl,Cv.ph)]
def leaves(t,b):
    if t[0]=='L': yield t,b;return
    k=t[1];x,y=split(b[k]);yield from leaves(t[2],b[:k]+[x]+b[k+1:]);yield from leaves(t[3],b[:k]+[y]+b[k+1:])
def opts(C): return [(0,1)] if C.cl==0 else [(0,2),(0,6)] if C.cl==1 else [(0,7),(1,1)]
def nleaf(t): return 1 if t[0]=='L' else nleaf(t[2])+nleaf(t[3])
