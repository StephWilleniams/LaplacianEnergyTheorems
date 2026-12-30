import os
# Referee's exact checker, from the text of PROOF_P2.md only (chk.py not opened).
# Method differs from 7.5: symbolic power-basis polynomials -> Bernstein tensor on the ROOT box -> exact de Casteljau
# midpoint subdivision of 7 tensors (D_uD_vE' and the 6 multiplier polynomials) down the tree.
import sys, itertools, time
from fractions import Fraction as Fr
from math import comb, lcm
import numpy as np
F0,F1=Fr(0),Fr(1)
class P:
    __slots__=('c',)
    def __init__(s,c): s.c={k:v for k,v in c.items() if v!=0}
    def __add__(s,o):
        o=P.of(o); r=dict(s.c)
        for k,v in o.c.items(): r[k]=r.get(k,0)+v
        return P(r)
    __radd__=__add__
    def __neg__(s): return P({k:-v for k,v in s.c.items()})
    def __sub__(s,o): return s+(-P.of(o))
    def __rsub__(s,o): return P.of(o)-s
    def __mul__(s,o):
        o=P.of(o); r={}
        for k,v in s.c.items():
            for l,w in o.c.items():
                e=tuple(x+y for x,y in zip(k,l)); r[e]=r.get(e,0)+v*w
        return P(r)
    __rmul__=__mul__
    @staticmethod
    def of(x): return x if isinstance(x,P) else P({(0,)*5:Fr(x)})
    def ev(s,x):
        r=F0
        for k,v in s.c.items():
            for a,b in zip(k,x): v=v*b**a
            r+=v
        return r
def var(i): return P({tuple(int(j==i) for j in range(5)):F1})
pu,mu_,pv,mv,T=[var(i) for i in range(5)]
class Cell: pass
def readcert(fn):
    L=[l.split() for l in open(fn) if l.strip()]
    n=int(L[0][0]); c=Fr(L[0][1]); assert len(L[0])==2
    NC=int(L[1][0]); th=[]
    if len(L[1])>1:
        W=int(L[1][1]); th=[Fr(x) for x in L[1][2:]]; assert len(th)==W
    assert len(L)==2+NC, (len(L),NC)
    cs=[]
    for l in L[2:]:
        assert len(l)==18+len(th),len(l)
        v=[Fr(x) for x in l]; C=Cell()
        C.h=int(v[0]); C.dlo,C.dhi=int(v[1]),int(v[2]); assert v[1]==C.dlo and v[2]==C.dhi and C.h in(0,1)
        C.plo,C.phi,C.mlo,C.mhi=v[3:7]; C.k=v[7:9]; C.l=v[9:12]; C.q=v[12:15]; C.r=v[15:17]; C.s=v[17]; C.w=v[18:]
        cs.append(C)
    return n,c,th,cs
def static(n,c,th,cs):
    a=Fr(2*n,3*n-2); b=Fr(2*(n-1),3*n-2)
    assert n>=3 and all(x>=0 for x in th)
    for C in cs:
        assert 2<=C.dlo<=C.dhi and C.plo<C.phi and 0<=C.mlo<C.mhi
        assert C.phi<=0 or C.plo>=0
        for p in (C.plo,C.phi):
            assert 0<=C.k[0]+C.k[1]*p<=1; assert C.r[0]+C.r[1]*p>=0
            for m in(C.mlo,C.mhi):
                for z in(C.l,C.q): assert z[0]+z[1]*p+z[2]*m>=0
        if C.plo>=0: assert C.r==[0,0]
        if C.h: assert C.phi<=0 and C.dhi<=n-1 and C.k==[1,0] and not any(C.l+C.q+C.r) and sum(t*w*w for t,w in zip(th,C.w))==0
    # coverage by own method: exact arrangement of breakpoints; every open sub-rectangle and all boundaries (cells closed)
    d=2
    while d-c<2:
        A=[C for C in cs if C.dlo<=d<=C.dhi]
        lo=max(d-c,-a/b); hi=Fr(2)
        ps=sorted({lo,hi}|{x for C in A for x in(C.plo,C.phi) if lo<x<hi})
        for x,y in zip(ps,ps[1:]):
            top= a-(1-b)*x if x>=0 else a+b*y   # sup of m over the slab (slabs never straddle 0: checked)
            assert x>=0 or y<=0
            B=sorted((C.mlo,C.mhi) for C in A if C.plo<=x and y<=C.phi)
            z=F0
            for u,v in B:
                assert u<=z,('gap',d,x,y); z=max(z,v)
            assert z>=top,('m-gap',d,x,y,z,top)
        d+=1
    return a,b
def side(C,p,m):
    if C.plo>=0: mu=m+p; nu=m; D=mu; ab=p
    else: mu=m; nu=m-p; D=nu; ab=-p
    return mu,nu,D,ab
def build(n,a,b,th,Cu,Cv,du,dv):
    """polynomials: D_uD_vE', C1, C2, a-Gu, a-Gv, DDC1, DDC2"""
    S=[]
    for C,p,m,d in((Cu,pu,mu_,du),(Cv,pv,mv,dv)):
        mu,nu,D,ab=side(C,p,m)
        S.append(dict(p=p,m=m,mu=mu,nu=nu,D=D,ab=ab,G=(1-b)*mu+b*nu,d=d,kap=C.k[0]+C.k[1]*p,
           lam=C.l[0]+C.l[1]*p+C.l[2]*m,q=C.q[0]+C.q[1]*p+C.q[2]*m,r=C.r[0]+C.r[1]*p,s=C.s,w=C.w))
    def eD(u,v): # D_u*e(u;v)
        i=Fr(1,u['d']); D=u['D']; om=1-T
        r=(u['G']*(1+i)-a)*D + u['kap']*(T*om - i*u['m']*D)
        r=r-u['lam']*(D*(v['nu']+i*v['p'])-T*T)
        r=r-u['q']*(D*(v['mu']+i*(v['d']-1-v['p']))-om*om)
        r=r-u['r']*(u['m']*D*(v['nu']+i*v['p'])-u['m']*T*T-u['ab']*(2*u['s']*T-u['s']**2))
        return r
    u,v=S; DD=u['D']*v['D']
    E=eD(u,v)*v['D']+eD(v,u)*u['D']
    if th:
        ku,kv=[sum(t*w*w for t,w in zip(th,x['w'])) for x in S]; Kuv=sum(t*x*y for t,x,y in zip(th,u['w'],v['w']))
        V=lambda x,k: Fr(k)/x['d']*x['mu']*x['p']*(x['mu']+x['nu'])
        E=E-DD*(V(u,ku)+V(v,kv)+(ku*u['nu']+kv*v['nu'])*T*(1-T)-2*Kuv*T*T*T)
    C1=u['mu']*v['mu']-T*T; C2=u['nu']*v['nu']-(1-T)*(1-T)
    return [E,C1,C2,a-u['G'],a-v['G'],DD*C1,DD*C2]
def tensor(f,box,deg):
    A=np.full([d+1 for d in deg],F0,dtype=object)
    for k,v in f.c.items():
        assert all(x<=d for x,d in zip(k,deg)),('degree',k,deg); A[k]=v
    for ax,(d,(l,h)) in enumerate(zip(deg,box)):
        w=h-l
        # x^i=(l+wz)^i ; z^j=sum_{k>=j} C(k,j)/C(d,j) B_k
        S=[[comb(i,j)*l**(i-j)*w**j if j<=i else F0 for i in range(d+1)] for j in range(d+1)]
        M=[[sum(Fr(comb(k,j),comb(d,j))*S[j][i] for j in range(k+1)) for i in range(d+1)] for k in range(d+1)]
        A=np.moveaxis(np.tensordot(np.array(M,dtype=object),np.moveaxis(A,ax,0),axes=(1,0)),0,ax)
    return A
def halve(d):
    return (np.array([[comb(k,i)*2**(d-k) if i<=k else 0 for i in range(d+1)] for k in range(d+1)],dtype=object),
            np.array([[comb(d-k,i-k)*2**k if i>=k else 0 for i in range(d+1)] for k in range(d+1)],dtype=object))
def verify(base,verbose=True,shift=F0,tree=None):
    t0=time.time()
    n,c,th,cs=readcert(base+'.txt'); a,b=static(n,c,th,cs)
    need=set()
    for i in range(len(cs)):
        for j in range(i,len(cs)):
            if cs[i].h and cs[j].h: continue
            for d in {cs[i].dlo,cs[i].dhi}:
                for e in {cs[j].dlo,cs[j].dhi}:
                    if i==j and d<e: continue
                    need.add((i,d,j,e))
    tok=[l.split() for l in (tree or open(base+'.tree').read().split('\n')) if (l if isinstance(l,str) else True)]
    pos=0; seen=set(); nl=0; mind=None; maxdep=0
    deg=(4,3,4,3,3) if th else (2,)*5
    HV=[halve(d) for d in deg]
    while pos<len(tok):
        h=tok[pos]; pos+=1; assert h[0]=='R' and len(h)==5
        i,d,j,e=map(int,h[1:]); key=(i,d,j,e)
        assert key in need and key not in seen,key; seen.add(key)
        Cu,Cv=cs[i],cs[j]
        box=[(Cu.plo,Cu.phi),(Cu.mlo,Cu.mhi),(Cv.plo,Cv.phi),(Cv.mlo,Cv.mhi),(Fr(-1,n-1),Fr(2))]
        ps=build(n,a,b,th,Cu,Cv,d,e)
        if shift: ps[0]=ps[0]-shift*(side(Cu,pu,mu_)[2]*side(Cv,pv,mv)[2])
        X=np.stack([tensor(f,box,deg) for f in ps])
        den=1
        for x in X.flat: den=lcm(den,x.denominator)
        X=np.vectorize(lambda x:int(x*den),otypes=[object])(X)
        st=[(X,0)]
        while st:
            X,dep=st.pop(); l=tok[pos]; pos+=1
            if l[0]=='S':
                assert len(l)==2; k=int(l[1]); assert 0<=k<5
                Y=np.moveaxis(X,k+1,0)
                lo,hi=[np.moveaxis(np.tensordot(H,Y,axes=(1,0)),0,k+1) for H in HV[k]]
                st.append((hi,dep+1)); st.append((lo,dep+1))
            else:
                assert l[0]=='L' and len(l)==7; y=[int(x) for x in l[1:]]; assert min(y)>=0
                R=4096*X[0]
                for g,yy in zip((1,2,3,4,5,6),y):   # y1 C1,y2 C2,y3 a-Gu,y4 a-Gv,y5 DDC1,y6 DDC2
                    if yy: R=R-yy*X[g]
                assert min(R.flat)>=0,('leaf',key,l,float(min(R.flat)))
                nl+=1; maxdep=max(maxdep,dep)
    assert seen==need,('missing',need-seen)
    if verbose: print(base.split('/')[-1],'ACCEPT n',n,'c',c,'cells',len(cs),'roots',len(seen),'leaves',nl,'coef/leaf',int(np.prod([d+1 for d in deg])),'depth',maxdep,'%.0fs'%(time.time()-t0),flush=True)
    return nl
if __name__=='__main__':
    for x in sys.argv[1:]:
        try: verify(os.path.join(os.path.dirname(os.path.abspath(__file__)),'certificates',x))
        except AssertionError as e:
            import traceback; print(x,'REJECT',e); traceback.print_exc()
