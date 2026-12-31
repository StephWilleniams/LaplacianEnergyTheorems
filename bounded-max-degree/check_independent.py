"""Independent exact checker written from the text of PROOF_S1.md only. usage mychk.py txt tree lo hi [mut]
Polys: dict {(ic,iu,iv,it):Fraction}. Root box -> Bernstein tensor (integers, common denom) -> exact midpoint subdivision."""
import sys
from fractions import Fraction as Q
from math import comb,isqrt,lcm
import numpy as np
def die(m): print("FAIL",m); sys.exit(1)
def need(b,m):
    if not b: die(m)
class P:
    def __init__(s,d): s.d={k:v for k,v in d.items() if v!=0}
    def __add__(s,o):
        o=o if isinstance(o,P) else con(o); r=dict(s.d)
        for k,v in o.d.items(): r[k]=r.get(k,0)+v
        return P(r)
    __radd__=__add__
    def __neg__(s): return P({k:-v for k,v in s.d.items()})
    def __sub__(s,o): return s+(-(o if isinstance(o,P) else con(o)))
    def __rsub__(s,o): return con(o)-s
    def __mul__(s,o):
        o=o if isinstance(o,P) else con(o); r={}
        for k,v in s.d.items():
            for l,w in o.d.items():
                q=tuple(a+b for a,b in zip(k,l)); r[q]=r.get(q,0)+v*w
        return P(r)
    __rmul__=__mul__
def con(x): return P({(0,0,0,0):Q(x)})
c,mu_,mv_,t=[P({tuple(int(i==j) for j in range(4)):Q(1)}) for i in range(4)]
DEG=(5,3,3,3)
def basis(n,lo,hi):
    # matrix B[j][i]: j-th Bernstein coeff (deg n) of x^i on [lo,hi]
    w=hi-lo; M=[[Q(0)]*(n+1) for _ in range(n+1)]
    for i in range(n+1):
        for l in range(i+1):
            cf=comb(i,l)*w**l*lo**(i-l)   # coefficient of s^l
            for j in range(l,n+1): M[j][i]+=cf*Q(comb(j,l),comb(n,l))
    return np.array(M,dtype=object)
def bern(p,box):
    T=np.full([d+1 for d in DEG],Q(0),dtype=object)
    for k,v in p.d.items():
        need(all(a<=b for a,b in zip(k,DEG)),"degree %s"%(k,)); T[k]=v
    for ax in range(4):
        T=np.moveaxis(np.tensordot(basis(DEG[ax],*box[ax]),T,axes=(1,ax)),0,ax)
    return T
def split(T,ax):
    T=np.moveaxis(T,ax,0); n=len(T)-1; L=[];R=[]; cur=[x for x in T]
    for r in range(n+1):
        L.append(cur[0]*2**(n-r)); R.append(cur[-1]*2**(n-r))
        cur=[cur[i]+cur[i+1] for i in range(len(cur)-1)]
    return np.moveaxis(np.array(L),0,ax),np.moveaxis(np.array(R[::-1]),0,ax)
def typedata(ty,b,m,pos):
    k,d,cap,kap,l0,l1,om=ty; p=k-c
    if pos: mu,nu,Th=m+p,m,m+p
    else: mu,nu,Th=m,m-p,m-p
    return dict(k=k,d=d,kap=kap,lam=l0+l1*m,om=om,p=p,mu=mu,nu=nu,Th=Th,G=mu-b*p,m=m)
def polys(u,v,a):
    K=lambda x,y:sum((i*j for i,j in zip(x['om'],y['om'])),Q(0))
    TT=u['Th']*v['Th']
    def e(u,v):  # times TT
        return TT*(u['G']*Q(u['d']+1,u['d'])-a-u['kap']*Q(1,u['d'])*u['m']-u['lam']*(v['nu']+v['p']*Q(1,u['d'])))\
              +v['Th']*(u['kap']*t*(1-t)+u['lam']*t*t)
    V=lambda x:K(x,x)*x['mu']*x['p']*(x['mu']+x['nu'])
    CK=V(u)*Q(1,u['d'])+V(v)*Q(1,v['d'])+(K(u,u)*u['nu']+K(v,v)*v['nu'])*t*(1-t)-2*K(u,v)*t*t*t
    C1=u['mu']*v['mu']-t*t; C2=u['nu']*v['nu']-(1-t)*(1-t)
    return [e(u,v)+e(v,u)-TT*CK,C1,C2,a-u['G'],a-v['G'],TT*C1,TT*C2]
def qmin(f,lo,hi):
    # exact min on [lo,hi] of quadratic f=(A,B,C)
    A,B,C=f; g=lambda x:A*x*x+B*x+C; r=min(g(lo),g(hi))
    if A>0 and lo<-B/(2*A)<hi: r=min(r,g(-B/(2*A)))
    return r
def parse(f):
    L=[l.split() for l in open(f) if l.strip()]; a,D,nc=Q(L[0][0]),int(L[0][1]),int(L[0][2]); i=1; cells=[]
    for _ in range(nc):
        h=L[i]; i+=1; c0,c1,b0,b1=map(Q,h[:4]); g=int(h[4]); ty=[]
        for d in range(2,D+1):
            for k in range(d,D+1):
                r=L[i]; i+=1; need((int(r[0]),int(r[1]))==(k,d),"type order"); need(len(r)==6+g,"g")
                x=list(map(Q,r[2:])); ty.append((k,d,x[0],x[1],x[2],x[3],x[4:]))
        cells.append((c0,c1,b0,b1,ty))
    need(i==len(L),"trailing"); return a,D,cells
def side(a,D,cells,lo,hi):
    need(cells[0][0]<=lo and cells[-1][1]>=hi,"cover")
    for x,y in zip(cells,cells[1:]): need(x[1]==y[0],"adjacent")
    need(0<a<1,"a")
    for c0,c1,b0,b1,ty in cells:
        need(c0<c1 and 0<=b0<=1 and 0<=b1<=1,"b")
        for k in range(0,D+1):
            if k>=2: need(not(c0<k<c1),"sign")
        sl=(b1-b0)/(c1-c0); bf=lambda x:b0+sl*(x-c0)
        # K2
        for k in range(1,D+1):
            for kk in range(k,D+1):
                N=10**9; r2=1+Q(kk-k,2)**2; r=Q(isqrt(r2.numerator*N*N//r2.denominator),N); need(r*r<=r2,"sqrt")
                s=Q(k+kk); B0=b0-sl*c0
                rhs=(-2*sl, s*sl-2*B0, a+B0*s)
                fs=[(Q(0),Q(0),Q(0)),(Q(0),Q(-2),s),(Q(0),Q(-1),s/2+r)]
                st=[(c0,c1,0)]
                while st:
                    x,y,dp=st.pop(); need(dp<40,"K2 %d %d near %s"%(k,kk,float(x)))
                    if any(qmin([p-q for p,q in zip(f,rhs)],x,y)>=0 for f in fs): continue
                    z=(x+y)/2; st+=[(x,z,dp+1),(z,y,dp+1)]
        for k,d,cap,kap,l0,l1,om in ty:
            need(cap>=0 and kap<=1 and l0>=0 and l0+l1*cap>=0,"kap lam")
            pos=k>=c1
            # G(cap)-a: cap + (1-b)p or cap - b p : quadratic in c ; -b p = -(B0+sl c)(k-c)
            q=[sl, B0-sl*k, -B0*k+cap-a]
            if pos: q[1]-=1; q[2]+=k
            need(qmin(q,c0,c1)>=0,"cap %d %d cell %s"%(k,d,float(c0)))
            if cap>0:
                M=64
                for j in range(M):
                    x=c0+(c1-c0)*j/M; y=c0+(c1-c0)*(j+1)/M
                    bl,bh=min(bf(x),bf(y)),max(bf(x),bf(y)); pm=max(abs(k-x),abs(k-y))
                    if pos: need((a+bh*pm<=2 or bh<1 and a/(1-bh)<=2) and a<=Q(3,2),"mu range")
                    else: need(a<=2 and (a+(1-bl)*pm<=Q(3,2) or bl>0 and a/bl<=Q(3,2)),"nu range")
def main(txt,tree,lo,hi):
    a,D,cells=parse(txt); side(a,D,cells,Q(lo),Q(hi))
    T=[l.split() for l in open(tree) if l.strip()]; pos=0; nl=0; roots=0; mn=None; md=0
    for ci,(c0,c1,b0,b1,ty) in enumerate(cells):
        b=b0+(b1-b0)/(c1-c0)*(c-c0)
        for i in range(len(ty)):
            for j in range(i,len(ty)):
                if ty[i][2]==0 or ty[j][2]==0: continue
                need(pos<len(T) and T[pos]==['R',str(ci),str(i),str(j)],"root %d %d %d"%(ci,i,j)); pos+=1; roots+=1
                u=typedata(ty[i],b,mu_,ty[i][0]>=c1); v=typedata(ty[j],b,mv_,ty[j][0]>=c1)
                box=[(c0,c1),(Q(0),ty[i][2]),(Q(0),ty[j][2]),(Q(-1,2),Q(2))]
                B=[bern(p,box) for p in polys(u,v,a)]
                l=1
                for X in B:
                    for x in X.flat: l=lcm(l,x.denominator)
                S=np.array([[int(x*l) for x in X.flat] for X in B],dtype=object).reshape([7]+[d+1 for d in DEG])
                st=[(S,0,l)]
                while st:
                    S,dp,l=st.pop(); r=T[pos]; pos+=1; md=max(md,dp)
                    if r[0]=='S':
                        ax=int(r[1]); L,R=split(S,ax+1); l=l*2**DEG[ax]; st+=[(R,dp+1,l),(L,dp+1,l)]
                    else:
                        need(r[0]=='L' and len(r)==7,"leaf"); y=list(map(int,r[1:])); need(min(y)>=0,"y"); nl+=1
                        F=4096*S[0]-y[0]*S[1]-y[1]*S[2]-y[2]*S[3]-y[3]*S[4]-y[4]*S[5]-y[5]*S[6]
                        m=min(F.flat); need(m>=0,"leaf %d %d %d line %d"%(ci,i,j,pos)); f=Q(m,4096*l); mn=f if mn is None else min(mn,f)
    need(pos==len(T),"trailing tree")
    print("OK",txt.split('/')[-1],"2a",2*a,"cells",len(cells),"roots",roots,"leaves",nl,"depth",md,"min %.2g"%float(mn),flush=True)
if __name__=="__main__": main(*sys.argv[1:5])
