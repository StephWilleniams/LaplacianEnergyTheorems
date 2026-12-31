# Referee's exact checker for cert/a72, from PROOF_P1.md sec 7 only. Sparse exact polynomials -> power tensor -> box -> Bernstein.
import sys,time
from fractions import Fraction as Q
from math import comb,lcm
import numpy as np
from functools import lru_cache
# polynomials: dict exponent tuple(6)->Q ; vars p,m,p',m',t,y
class P:
    __slots__=('d',)
    def __init__(s,d): s.d={k:v for k,v in d.items() if v!=0}
    def __add__(s,o):
        o=pol(o); d=dict(s.d)
        for k,v in o.d.items(): d[k]=d.get(k,0)+v
        return P(d)
    __radd__=__add__
    def __neg__(s): return P({k:-v for k,v in s.d.items()})
    def __sub__(s,o): return s+(-pol(o))
    def __rsub__(s,o): return pol(o)-s
    def __mul__(s,o):
        o=pol(o); d={}
        for k,v in s.d.items():
            for l,w in o.d.items():
                e=tuple(a+b for a,b in zip(k,l)); d[e]=d.get(e,0)+v*w
        return P(d)
    __rmul__=__mul__
def pol(x): return x if isinstance(x,P) else P({(0,)*6:Q(x)})
def var(i): return P({tuple(int(j==i) for j in range(6)):Q(1)})
V=[var(i) for i in range(6)]; t,y=V[4],V[5]; ONE=pol(1)
a=Q(18,25); B0=Q(3,25); PM=Q(3)
b=a*(1-y); s=1-9*y
def load(fn):
    L=[l.split() for l in open(fn).read().strip().split('\n')]
    assert [Q(x) for x in L[0]]==[a,9,B0,8]
    n=int(L[1][0]); assert len(L)==n+2
    C=[]
    for r in L[2:]:
        assert len(r)==14
        k,h=int(r[0]),int(r[1]); q=[Q(x) for x in r[2:]]
        C.append(dict(cl=k,hand=h,plo=q[0],phi=q[1],mlo=q[2],mhi=q[3],kap=q[4],l=q[5:8],Lam=q[8],b=q[9:11],w=q[11]))
    return C
def Bf(p): return B0*min(Q(1),2*p) if p>0 else Q(0)
def mreq(p): return Q(21,25)-Q(7,25)*p if p>=0 else Q(21,25)-Q(18,25)*(-p)
def check_cells(C):
    for c in C:
        assert c['cl'] in(0,1,2) and c['plo']<c['phi'] and c['mlo']==0
        assert c['phi']<=0 or c['plo']>=0
        assert c['mhi']>=max(mreq(c['plo']),mreq(c['phi']))  # affine on each side of 0
        assert 0<=c['kap']<=1 and c['Lam']>=0 and c['w']>=0
        for p in(c['plo'],c['phi']):
            for m in(c['mlo'],c['mhi']): assert c['l'][0]+c['l'][1]*p+c['l'][2]*m>=0
        # B affine on cell: no breakpoint 0,1/2 inside, equality at both ends
        for z in(Q(0),Q(1,2)): assert not(c['plo']<z<c['phi'])
        for p in(c['plo'],c['phi']): assert c['b'][0]+c['b'][1]*p==Bf(p)
        if c['hand']: assert c['phi']<=0 and c['kap']==1 and c['l']==[0,0,0] and c['Lam']==0 and c['w']==0 and c['cl']!=0
    for k in(0,1,2):
        S=sorted((c['plo'],c['phi']) for c in C if c['cl']==k)
        assert S[0][0]<=Q(-6,5) and S[-1][1]>=3
        assert all(S[i][1]==S[i+1][0] for i in range(len(S)-1))
def side(c,o,p,m):
    """all data of one end"""
    pos=c['plo']>=0
    mu,nu=(m+p,m) if pos else (m,m-p)
    D=mu if pos else nu
    G=mu-b*p; Bp=c['b'][0]+c['b'][1]*p
    full=(c['cl']==2 and o==1)
    if full: E=1+p*y; invE=y; dyE=None; eps=pol(0); dy=1+p*y          # invE = E/d
    else:
        d={(0,0):1,(1,0):2,(1,1):8,(2,0):9}[(c['cl'],o)]
        E=ONE; invE=pol(Q(1,d)); dy=d*y; eps=1+p*y-dy
    dU={0:y,1:8*y,2:1+p*y}[c['cl']]
    gU=G+s*(1+p*y-dU)*Bp
    return dict(p=p,m=m,mu=mu,nu=nu,D=D,G=G,B=Bp,E=E,invE=invE,dy=dy,g=G+s*eps*Bp,dU=dU,gU=gU,
       Peel=a+s*dU*B0-gU,lam=c['l'][0]+c['l'][1]*p+c['l'][2]*m,full=full)
def polys(C,i,o,j,o2):
    cu,cv=C[i],C[j]; u=side(cu,o,V[0],V[1]); v=side(cv,o2,V[2],V[3])
    tt=t*(1-t)
    def e(u,v,cu):   # D_u D_v E_u E_v e(u;v)
        ev=v['D']*v['E']
        r=(u['E']+u['invE'])*u['g']*u['D']-a*u['D']*u['E']-s*(u['dy']-y)*v['B']*u['D']*u['E']
        r=r+cu['kap']*(tt*u['E']-u['m']*u['invE']*u['D'])
        r=r+u['lam']*(t*t*u['E']-v['nu']*u['D']*u['E']-v['p']*u['invE']*u['D'])
        r=r-cu['Lam']*PM*u['invE']*u['D']
        r=r-cu['w']*cu['w']*(u['mu']*u['p']*(u['mu']+u['nu'])*u['invE']+u['nu']*tt*u['E'])*u['D']
        return r*ev
    DD=u['D']*v['D']; EE=u['E']*v['E']
    F0=e(u,v,cu)+e(v,u,cv)+2*cu['w']*cv['w']*t*t*t*DD*EE
    C1=u['mu']*v['mu']-t*t; C2=u['nu']*v['nu']-(1-t)*(1-t)
    con=[C1,C2,DD*C1,DD*C2,u['Peel'],v['Peel']]
    th=[]
    if cu['Lam']>0: th.append((cu['Lam'],(t*t-v['nu']*u['D'])*v['D']*EE))
    if cv['Lam']>0: th.append((cv['Lam'],(t*t-u['nu']*v['D'])*u['D']*EE))
    z=[]
    if cu['cl']==0:
        z=[tt-u['mu']*u['nu'],
           u['D']*(a+s*(v['dU']-y)*B0+u['m']-v['gU']-u['gU'])-tt]
    deg=[4 if cu['w']>0 else 3,3 if cu['w']>0 else 2,4 if cv['w']>0 else 3,3 if cv['w']>0 else 2,
         3 if cu['w']*cv['w']>0 else 2,2+u['full']+v['full']]
    return F0,con,th,z,deg
def tens(f,deg):
    A=np.zeros([d+1 for d in deg],dtype=object); den=1
    for v in f.d.values(): den=lcm(den,v.denominator)
    for k,v in f.d.items():
        assert all(a<=b for a,b in zip(k,deg)),('DEGREE',k,deg)
        A[k]=int(v*den)
    return A,den
@lru_cache(None)
def mat(n,lo,hi):
    """power coeffs on [lo,hi] -> Bernstein coeffs (deg n), integer matrix + denominator"""
    h=hi-lo
    S=[[(comb(k,i)*lo**(k-i)*h**i if k>=i else Q(0)) for k in range(n+1)] for i in range(n+1)]   # x^k = sum_i S[i][k] z^i
    Bm=[[Q(comb(r,i),comb(n,i)) if i<=r else Q(0) for i in range(n+1)] for r in range(n+1)]
    M=[[sum(Bm[r][i]*S[i][k] for i in range(n+1)) for k in range(n+1)] for r in range(n+1)]
    den=1
    for r in M:
        for x in r: den=lcm(den,x.denominator)
    return np.array([[int(x*den) for x in r] for r in M],dtype=object),den
def bern(A,box):
    den=1
    for ax in range(6):
        M,dn=mat(A.shape[0]-1,*box[ax]); den*=dn
        A=np.tensordot(A,M,axes=([0],[1]))   # cycles axes; after 6 back in order
    return A,den
def rootbox(C,i,j):
    c,d=C[i],C[j]
    return ((c['plo'],c['phi']),(c['mlo'],c['mhi']),(d['plo'],d['phi']),(d['mlo'],d['mhi']),(Q(-1,2),Q(2)),(Q(0),Q(1,9)))
def main(fc,ft):
    C=load(fc); check_cells(C)
    nopt={0:1,1:2,2:2}
    req=[(i,o,j,o2) for i in range(len(C)) for o in range(nopt[C[i]['cl']]) for j in range(i,len(C)) for o2 in range(nopt[C[j]['cl']])
      if not(i==j and o>o2) and not(C[i]['hand'] and C[j]['hand']) and not(C[i]['cl']==0 and C[j]['cl']==0)]
    assert all(C[i]['cl']<=C[i+1]['cl'] for i in range(len(C)-1))
    toks=[l.split() for l in open(ft).read().strip().split('\n')]; pos=0
    nl=0;md=0;mn=None;mxY=0;fails=[];T0=time.time();hist={}
    for ro in req:
        assert toks[pos][0]=='R' and tuple(map(int,toks[pos][1:]))==ro,(toks[pos],ro); pos+=1
        F0,con,th,z,deg=polys(C,*ro)
        allp=[F0]+con+[x[1] for x in th]+z
        T=[tens(f,deg) for f in allp]; den=1
        for _,d in T: den=lcm(den,d)
        T=[A*(den//d) for A,d in T]
        stack=[(rootbox(C,ro[0],ro[2]),0)]
        while stack:
            box,dep=stack.pop(); l=toks[pos]; pos+=1
            if l[0]=='S':
                assert len(l)==2; k=int(l[1]); assert 0<=k<=5; lo,hi=box[k]; mid=(lo+hi)/2
                stack.append((box[:k]+((mid,hi),)+box[k+1:],dep+1)); stack.append((box[:k]+((lo,mid),)+box[k+1:],dep+1))
            else:
                assert l[0]=='L'; Y=[int(x) for x in l[1:]]
                assert len(Y)==6+len(th)+len(z) and min(Y)>=0,(ro,l)
                for q,(La,_) in zip(Y[6:6+len(th)],th): assert Q(q,4096)<=La
                sg=[-1]*6+[1]*len(th)+[-1]*len(z)
                A=T[0]*4096
                for q,g,X in zip(Y,sg,T[1:]):
                    if q: A=A+(g*q)*X
                R,d2=bern(A,box); lo=Q(int(R.min()),den*4096*d2)
                nl+=1; md=max(md,dep); mxY=max(mxY,max(Y)/4096)
                if lo<0: fails.append((ro,box,float(lo)))
                mn=lo if mn is None else min(mn,lo)
    assert pos==len(toks),'trailing data'
    print('ALL OK' if not fails else 'FAILS %d'%len(fails),'roots',len(req),'leaves',nl,'depth',md,'min coef',float(mn),'max mult',mxY,'time %.0f'%(time.time()-T0))
    for f in fails[:10]: print(f)
    return not fails
if __name__=='__main__': sys.exit(0 if main(sys.argv[1],sys.argv[2]) else 1)
