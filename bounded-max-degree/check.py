#!/usr/bin/env python3
"""Exact checker for the certificates of PROOF_S1.md, part B. Rational arithmetic only; written from the text of section B5, shares no code with gens1.cpp.
usage: chk_s1.py cert.txt cert.tree c_low c_high"""
import sys
if not __debug__: sys.exit('Do not run with python -O: the checks are assert statements.')
from fractions import Fraction as Q
from itertools import product
from math import comb
DEG=(5,3,3,3)                                   # Bernstein degrees in c, m_u, m_v, t
TLO,THI=Q(-1,2),Q(2)
def bern(D):
    """matrix taking values at D+1 equidistant nodes of [0,1] to Bernstein coefficients"""
    A=[[Q(comb(D,k))*Q(i,D)**k*(1-Q(i,D))**(D-k) for k in range(D+1)]+[Q(int(i==k)) for k in range(D+1)] for i in range(D+1)]
    for c in range(D+1):
        p=next(r for r in range(c,D+1) if A[r][c]);A[c],A[p]=A[p],A[c];A[c]=[x/A[c][c] for x in A[c]]
        for r in range(D+1):
            if r!=c and A[r][c]:A[r]=[x-A[r][c]*y for x,y in zip(A[r],A[c])]
    return [r[D+1:] for r in A]
def bern1(f,D,l,h):
    """Bernstein coefficients on [l,h] of a one-variable polynomial f of degree <= D"""
    v=[f(l+(h-l)*Q(k,D)) for k in range(D+1)];return [sum(a*b for a,b in zip(r,v)) for r in BM[D]]
BM={D:bern(D) for D in (2,3,5)}
def nonneg(fs,l,h,dep=0):
    """prove max(fs)>=0 on [l,h], fs polynomials of degree <=2: subdivide until one of them has nonnegative Bernstein coefficients"""
    if any(min(bern1(f,2,l,h))>=0 for f in fs):return True
    if dep>25:return False
    m=(l+h)/2;return nonneg(fs,l,m,dep+1) and nonneg(fs,m,h,dep+1)
ROOTLOW={0:Q(1),1:Q(1118033,10**6),2:Q(1414213,10**6),3:Q(1802775,10**6)}    # lower bounds of sqrt(1+(j/2)^2)
for j,r in ROOTLOW.items():assert r*r<=1+Q(j*j,4)
def F(a,cell,i,j,c,m,s,ts,y):
    """the polynomial F of B6 at (c,m_u,m_v,t), t in ts, for the types i,j of a cell"""
    c0,c1,b0,b1,S=cell;U,V=S[i],S[j];b=b0+(b1-b0)*(c-c0)/(c1-c0)
    p=U['k']-c;r=V['k']-c;mu,nu=(m+p,m) if U['pos'] else (m,m-p);mv,nv=(s+r,s) if V['pos'] else (s,s-r)
    M=mu if U['pos'] else nu;N=mv if V['pos'] else nv;G=mu-b*p;H=mv-b*r;d,e=U['d'],V['d'];lu=U['l0']+U['l1']*m;lv=V['l0']+V['l1']*s
    kuu=sum(x*x for x in U['g']);kvv=sum(x*x for x in V['g']);kuv=sum((x*z for x,z in zip(U['g'],V['g'])),Q(0))
    MN=M*N
    const=MN*(G*(1+Q(1,d))+H*(1+Q(1,e))-2*a-U['kap']*m/d-V['kap']*s/e-lu*(nv+r/d)-lv*(nu+p/e)-kuu*mu*p*(mu+nu)/d-kvv*mv*r*(mv+nv)/e)-y[2]*(a-G)-y[3]*(a-H)
    q1=U['kap']*N+V['kap']*M-(kuu*nu+kvv*nv)*MN;q2=lu*N+lv*M;q3=2*kuv*MN;Y1=y[0]+y[4]*MN;Y2=y[1]+y[5]*MN
    const-=Y1*mu*mv+Y2*nu*nv
    return [const+q1*t*(1-t)+(q2+Y1)*t*t+q3*t*t*t+Y2*(1-t)**2 for t in ts]
def load(cf):
    L=[l.split() for l in open(cf) if l.strip()];a=Q(L[0][0]);Dm=int(L[0][1]);NC=int(L[0][2]);pos=1;cells=[]
    names=[(k,d) for d in range(2,Dm+1) for k in range(d,Dm+1)]
    for _ in range(NC):
        c0,c1,b0,b1=map(Q,L[pos][:4]);nf=int(L[pos][4]);pos+=1;S=[]
        for nm in names:
            r=L[pos];pos+=1;assert (int(r[0]),int(r[1]))==nm and len(r)==6+nf
            S.append(dict(k=nm[0],d=nm[1],cap=Q(r[2]),kap=Q(r[3]),l0=Q(r[4]),l1=Q(r[5]),g=[Q(z) for z in r[6:]],pos=nm[0]>=c1))
        cells.append((c0,c1,b0,b1,S))
    assert pos==len(L)
    return a,Dm,NC,cells
def main(cf,tf,clow,chigh):
    a,Dm,NC,cells=load(cf);assert 0<a<1
    # cells cover [clow,chigh]
    assert cells[0][0]<=clow and cells[-1][1]>=chigh and all(x[1]==y[0] for x,y in zip(cells,cells[1:]))
    need=set()
    for q,(c0,c1,b0,b1,S) in enumerate(cells):
        assert 0<=c0<c1<=Dm and 0<=b0<=1 and 0<=b1<=1
        b=lambda c:b0+(b1-b0)*(c-c0)/(c1-c0)
        # (K2): Phi(K2;k1,k2) >= a + b(k1+k2-2c)
        for k1 in range(1,Dm+1):
            for k2 in range(k1,Dm+1):
                rhs=lambda c:a+b(c)*(k1+k2-2*c);r=ROOTLOW[k2-k1]
                assert nonneg([lambda c:-rhs(c),lambda c:k1+k2-2*c-rhs(c),lambda c:Q(k1+k2,2)-c+r-rhs(c)],c0,c1),('K2',k1,k2,q)
        for i,s in enumerate(S):
            assert s['pos'] or s['k']<=c0            # sign of p constant on the cell
            p=lambda c:s['k']-c
            G=lambda c,m:(m+(1-b(c))*p(c)) if s['pos'] else (m-b(c)*p(c))
            assert min(bern1(lambda c:G(c,s['cap'])-a,2,c0,c1))>=0         # G<a implies m<cap
            assert s['cap']>=0 and s['kap']<=1 and s['l0']>=0 and s['l0']+s['l1']*s['cap']>=0
            # range of t: t^2<=mu mu', (1-t)^2<=nu nu'
            mumax=lambda c:a+b(c)*p(c) ;numax=lambda c:a-(1-b(c))*p(c)    # mu=G+bp, nu=G-(1-b)p
            if s['cap']>0:                                                 # or, if p>=0, mu<=G/(1-b)<a/(1-b)
                assert min(bern1(lambda c:THI-mumax(c),2,c0,c1))>=0 or (s['pos'] and all(a<=THI*(1-z) for z in (b0,b1)))
                assert min(bern1(lambda c:1-TLO-numax(c),2,c0,c1))>=0
        act=[i for i,s in enumerate(S) if s['cap']>0]
        need|={(q,i,j) for i in act for j in act if i<=j}
    seen=set();it=(l.split() for l in open(tf));nl=0;mn=None;dep=0
    for r in it:
        assert r[0]=='R';key=tuple(map(int,r[1:]));assert key not in seen and len(key)==3;seen.add(key);q,i,j=key;S=cells[q][4]
        st=[(((cells[q][0],cells[q][1]),(Q(0),S[i]['cap']),(Q(0),S[j]['cap']),(TLO,THI)),0)]
        while st:
            B,dd=st.pop();r=next(it)
            if r[0]=='S':
                k=int(r[1]);l,h=B[k];mid=(l+h)/2;st.append((B[:k]+((mid,h),)+B[k+1:],dd+1));st.append((B[:k]+((l,mid),)+B[k+1:],dd+1));continue
            assert r[0]=='L';y=[Q(int(z),4096) for z in r[1:]];assert len(y)==6 and min(y)>=0;dep=max(dep,dd)
            g=[[l+(h-l)*Q(k,D) for k in range(D+1)] for (l,h),D in zip(B,DEG)];v=[]
            for c,m,s in product(*g[:3]):v+=F(a,cells[q],i,j,c,m,s,g[3],y)
            Sz=len(v)
            for D in DEG:
                n=len(v);Sz//=D+1;M=BM[D];u=[None]*n
                for w in range(n):
                    k=(w//Sz)%(D+1);o=w-k*Sz;u[w]=sum((M[k][z]*v[o+z*Sz] for z in range(D+1) if M[k][z]),Q(0))
                v=u
            z=min(v);assert z>=0,(key,B,float(z));nl+=1;mn=z if mn is None else min(mn,z)
    assert need<=seen,need-seen
    print('EXACT OK  max degree',Dm,' c in [%s,%s]'%(cells[0][0],cells[-1][1]),' 2a =',2*a,' cells',NC,' roots',len(seen),' leaves',nl,' depth',dep,' smallest coefficient %.2g'%float(mn))
if __name__=='__main__':main(sys.argv[1],sys.argv[2],Q(sys.argv[3]),Q(sys.argv[4]))
