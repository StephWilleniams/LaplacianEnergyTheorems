#!/usr/bin/env python3
# Independent exact checker of (EI), written from PROOF.md 4.1-4.4 only.  Integers/Fractions decide; floats only suggest.
# usage: ex16.py cert.txt outfile seconds [quick-reject]
import sys,time,os
from fractions import Fraction as Q
from math import comb,gcd
import numpy as np
from scipy.optimize import linprog
os.environ['OMP_NUM_THREADS']='1'
S=[Q(0),Q(3,20),Q(3,10),Q(1,2)]
def load(fn):
    L=[l.split() for l in open(fn) if l.strip()]
    f1,f2,a,b=[Q(x) for x in L[0]]           # exact decimals
    NK,NW,R=map(int,L[1])
    fl=lambda x:Q(float(x))                  # printed as shortest double
    M=[fl(x) for x in L[2]]
    v=[fl(x) for x in L[3]]; W=[[fl(x) for x in r] for r in L[4:]]
    assert len(L)==4+R and len(v)==2*10*NK and all(len(r)==6*NW for r in W) and len(M)==3
    for x in v+sum(W,[]): assert (x*2**20).denominator==1
    mult={};p=0
    for k in range(3):
        for c in range(2):
            fs=[]
            for q in range(6 if k==0 else 2):
                fs.append(v[p:p+NK]);p+=NK
            mult[k,c]=fs
    w={}
    for k in range(3):
        for c in range(2): w[k,c]=[r[(2*k+c)*NW:(2*k+c+1)*NW] for r in W]
    return dict(f1=f1,f2=f2,a=a,b=b,NK=NK,NW=NW,R=R,M=M,mult=mult,w=w)
def side(C):
    f1,f2,a,b=C['f1'],C['f2'],C['a'],C['b']; bad=[]
    if not(0<b<1 and 0<f1<=f2<1): bad.append('range')
    if not(b*(1+f1)>=a and (1-b)*(3-f2)>=a): bad.append('C1')
    rt={Q(0):Q(1),Q(1,2):Q(1118033,10**6),Q(1):Q(1414213,10**6)}
    assert all(r*r<=1+d*d for d,r in rt.items())
    for i in range(3):
        for j in range(i,3):
            d=Q(j-i,2)
            ok=[all(B(i+j-2*f)>=a+b*(i+j-2*f) for f in(f1,f2)) for B in(lambda s:s,lambda s:s/2+rt[d])]
            if not any(ok): bad.append('C2 %d%d'%(i,j))
    g=lambda p:(1-b)*p if p>=0 else -b*p
    for k in range(3):
        if any(C['M'][k]<a-g(k-f) for f in(f1,f2)): bad.append('C3 %d'%k)
    if a+b*(2-f1)>2: bad.append('C4')
    for kc,fs in C['mult'].items():
        if not all(0<=x<=1 for x in fs[0]): bad.append('kappa')
        if any(x<0 for f in fs[1:] for x in f): bad.append('sign')
    return bad
# ---- polynomials as dicts exponent-tuple -> Fraction, variables (phi, m_u, m_v, t)
def add(*ps):
    r={}
    for p in ps:
        for e,c in p.items(): r[e]=r.get(e,0)+c
    return {e:c for e,c in r.items() if c}
def mul(p,q):
    r={}
    for e,c in p.items():
        for f,d in q.items():
            g=(e[0]+f[0],e[1]+f[1],e[2]+f[2],e[3]+f[3]); r[g]=r.get(g,0)+c*d
    return r
def sc(c,p): return {e:c*x for e,x in p.items()} if c else {}
def con(c): return {(0,0,0,0):Q(c)} if c else {}
PHI={(1,0,0,0):Q(1)};T={(0,0,0,1):Q(1)};T2={(0,0,0,2):Q(1)};T3={(0,0,0,3):Q(1)};TT=add(T,sc(-1,T2))
def var(i): return {(0,1,0,0):Q(1)} if i==0 else {(0,0,1,0):Q(1)}
def swap(p): return {(e[0],e[2],e[1],e[3]):c for e,c in p.items()}
def cells(C,k):
    M=C['M'][k]; s=sorted({Q(j,C['NK']-1) for j in range(C['NK'])}|{Q(j,C['NW']-1) for j in range(C['NW'])})
    return [(x*M,y*M) for x,y in zip(s,s[1:])]
def aff(vals,M,lo,hi):   # affine piece valid on [lo,hi], as (c0,c1)
    n=len(vals)-1; h=M/n; j=min(int(lo/h),n-1); assert j*h<=lo and hi<=(j+1)*h
    s=(vals[j+1]-vals[j])/h; return vals[j]-s*j*h,s
def state(C,k,cell,inv):
    a,b=C['a'],C['b'];M=C['M'][k];lo,hi=cell;c=0 if inv==Q(1,2) else 1
    m=var(0); L=lambda vals:(lambda z:add(con(z[0]),sc(z[1],m)))(aff(vals,M,lo,hi))
    p=add(con(k),sc(-1,PHI)); ap=p if k else sc(-1,p)
    mu=add(m,p) if k else m; nu=m if k else add(m,ap); D=add(m,ap)
    G=add(m,sc(1-b if k else b,ap))
    fs=[L(x) for x in C['mult'][k,c]]
    wa=[aff(r,M,lo,hi) for r in C['w'][k,c]]
    Kuu=con(sum(x*x for x,y in wa)); Kuu=add(Kuu,sc(2*sum(x*y for x,y in wa),m),sc(sum(y*y for x,y in wa),mul(m,m)))
    al=mul(add(sc(1+inv,G),con(-a)),D)
    al=add(al,mul(fs[0],add(TT,sc(-inv,mul(m,D)))), mul(fs[1],T2))
    rs=add(*fs[2:]) if k==0 else {}
    be=sc(-1,mul(add(fs[1],mul(rs,m)),D))
    if k==0:
        al=add(al,mul(mul(rs,m),T2))
        for s,r in zip(S,fs[2:]): al=add(al,mul(mul(r,ap),add(sc(2*s,T),con(-s*s))))
    al=add(al,sc(-1,mul(mul(Kuu,D),add(sc(inv,mul(mul(mu,p),add(mu,nu))),mul(nu,TT)))))
    return dict(al=al,be=be,D=D,nu=nu,mu=mu,oth=add(nu,{}),p=p,G=G,wa=wa,cell=cell,inv=inv,k=k)
DEG=(5,5,5,3)
def pair(C,u,v):
    # F = D_u D_v E ;  constraint polys >=0 on the admissible set
    vs={x:swap(v[x]) for x in('al','be','D','nu','mu','p','G')}
    eu=add(u['al'],mul(u['be'],add(vs['nu'],sc(u['inv'],vs['p']))))
    ev=add(vs['al'],mul(vs['be'],add(u['nu'],sc(v['inv'],u['p']))))
    A=B=X=Y=Q(0)
    for (x0,x1),(y0,y1) in zip(u['wa'],v['wa']): A+=x0*y0;B+=x1*y0;X+=x0*y1;Y+=x1*y1
    Kuv=add({(0,0,0,0):A},{(0,1,0,0):B},{(0,0,1,0):X},{(0,1,1,0):Y})
    F=add(mul(eu,vs['D']),mul(ev,u['D']),sc(2,mul(mul(Kuv,T3),mul(u['D'],vs['D']))))
    g1=add(mul(u['mu'],vs['mu']),sc(-1,T2))
    g2=add(mul(u['nu'],vs['nu']),con(-1),sc(2,T),sc(-1,T2))
    return [F,g1,g2,add(con(C['a']),sc(-1,u['G'])),add(con(C['a']),sc(-1,vs['G']))]
def tmat(n,lo,hi):
    h=hi-lo;R=[[Q(0)]*(n+1) for _ in range(n+1)]
    for j in range(n+1):
        for r in range(j+1):
            c=comb(j,r)*lo**(j-r)*h**r
            for i in range(r,n+1): R[i][j]+=c*Q(comb(i,r),comb(n,r))
    d=1
    for x in sum(R,[]): d=d*x.denominator//gcd(d,x.denominator)
    return np.array([[int(x*d) for x in r] for r in R],dtype=object)
def tensor(ps,box):
    d=1
    for p in ps:
        for c in p.values(): d=d*c.denominator//gcd(d,c.denominator)
    A=np.zeros((5,)+tuple(x+1 for x in DEG),dtype=object)
    for i,p in enumerate(ps):
        for e,c in p.items(): A[(i,)+e]=int(c*d)
    for ax in range(4):
        Tm=tmat(DEG[ax],*box[ax]); A=np.moveaxis(np.tensordot(Tm,A,axes=(1,ax+1)),0,ax+1)
    g=0
    for x in A.flat: g=gcd(g,x)
    return A//g
def split(A,ax):
    n=DEG[ax]; b=[np.take(A,i,axis=ax+1) for i in range(n+1)]; left=[b[0]*2**n]; right=[b[n]*2**n]
    for j in range(1,n+1):
        b=[b[i]+b[i+1] for i in range(n+1-j)]
        left.append(b[0]*2**(n-j)); right.append(b[-1]*2**(n-j))
    return np.stack(left,axis=ax+1),np.stack(right[::-1],axis=ax+1)
SH=24
def test(A):
    """returns (ok, reason, combined float tensor)"""
    for j in(1,2,3,4):
        if all(x<0 for x in A[j].flat): return True,'c%d'%j,None
    if all(x>0 for x in A[0].flat): return True,'F',None
    m=max(abs(x) for x in A.flat); s=max(m.bit_length()-60,0)
    f=(A>>s).astype(float); nr=np.abs(f).reshape(5,-1).max(1); nr[nr==0]=1
    f=f/nr[:,None,None,None,None]
    f0=f[0].ravel(); G=f[1:].reshape(4,-1).T
    # max z: f0 - G y >= z, y in [0,50], active-set generation
    idx=set(np.argsort(f0)[:30])
    for it in range(12):
        I=sorted(idx)
        r=linprog([0,0,0,0,-1],A_ub=np.hstack([G[I],np.ones((len(I),1))]),b_ub=f0[I],bounds=[(0,50)]*4+[(None,1)],method='highs')
        y=r.x[:4]; val=f0-G@y; j=val.argmin()
        if val[j]>=r.x[4]-1e-9 or r.x[4]<=0: break
        idx|=set(np.argsort(val)[:20])
    comb_=(f0-G@y).reshape(f[0].shape)
    if comb_.min()>1e-9:
        Y=[]
        for j in range(4):
            q=y[j]*nr[0]/nr[j+1]; Y.append(int(round(max(q,0)*2**SH)))
        H=A[0]*2**SH
        for j in range(4):
            if Y[j]: H=H-A[j+1]*Y[j]
        if all(x>0 for x in H.flat): return True,'y',None
    return False,'',comb_
def solve(C,u,v,limit=20000):
    box=[(C['f1'],C['f2']),u['cell'],v['cell'],(Q(-2),Q(2))]
    st=[(tensor(pair(C,u,v),box),0)];n=0;md=0
    while st:
        A,d=st.pop();n+=1;md=max(md,d)
        ok,why,cb=test(A)
        if ok: continue
        if n>limit or d>60: return False,n,md
        sco=[np.abs(np.diff(cb,axis=ax)).max(axis=ax).sum()/cb.size*(cb.shape[ax])*cb.shape[ax] for ax in range(4)]
        l,r=split(A,int(np.argmax(sco))); st+=[(l,d+1),(r,d+1)]
    return True,n,md
def states(C):
    return [state(C,k,c,i) for k in range(3) for c in cells(C,k) for i in(Q(1,2),Q(1,3),Q(0))]
if __name__=='__main__':
    C=load(sys.argv[1]);out=sys.argv[2];T0=time.time();bud=float(sys.argv[3])
    lim=int(sys.argv[4]) if len(sys.argv)>4 else 20000
    print(sys.argv[1],'side conditions:',side(C) or 'all hold')
    ss=states(C); P=[(i,j) for i in range(len(ss)) for j in range(i,len(ss))]
    done={}
    if os.path.exists(out):
        for l in open(out):
            q=l.split()
            if len(q)==5: done[int(q[0]),int(q[1])]=q
    fo=open(out,'a')
    for i,j in P:
        if (i,j) in done: continue
        if time.time()-T0>bud: break
        ok,n,d=solve(C,ss[i],ss[j],lim); q=[str(i),str(j),str(int(ok)),str(n),str(d)]
        fo.write(' '.join(q)+'\n');fo.flush();done[i,j]=q
    r=list(done.values())
    print('states',len(ss),'pairs',len(P),'done',len(r),'proved',sum(q[2]=='1' for q in r),'nodes',sum(int(q[3]) for q in r),'maxdepth',max(int(q[4]) for q in r),'time %.0f'%(time.time()-T0))
    if len(r)==len(P) and all(q[2]=='1' for q in r) and not side(C): print('PROVED')
