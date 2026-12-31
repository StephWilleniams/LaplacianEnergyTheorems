"""Exact checker for certificates NAME.txt / NAME.tree of the edge inequality (EI) of PROOF.md. Integer/rational arithmetic only.
Written from the definitions; shares no code with the generator geny.cpp.  usage: chky.py NAME [NAME...]; exit code 0 iff all are accepted.

 E'(u,v) = e(u;v)+e(v;u)+2K_uv t^3
 e(u;v) = (1+1/d)g_u - a - (d-1)Del_v + kap[t(1-t)/D - m/d] - lam[nu_v+p_v/d - t^2/D] - r[m(nu_v+p_v/d) - m t^2/D - (|p|/D)(2st-s^2)]
          - ze[mu - 2 z t + z^2(nu_v+p_v/d)] - K_uu[mu p(mu+nu)/d + nu t(1-t)],     g_u = mu - b p + (j-d)Del_u
 F = D_uD_v E' - (y1+y5 D_uD_v)C1 - (y2+y6 D_uD_v)C2 - y3(B_u-G_u) - y4(B_v-G_v),  B = a + d2 Dm - (j-d2)Del_j.
Leaf: with one pair (z_u,z_v), F has nonnegative Bernstein coefficients (declared degree 5,3,3,3 in c,m_u,m_v,t) for each choice of the ends of the two degree classes."""
import sys, numpy as np
from fractions import Fraction as Q
from math import lcm, gcd, comb, floor
sys.setrecursionlimit(10000)
A=Q(4,5); DEG=(5,3,3,3)
class Bad(Exception): pass
def need(x,msg):
    if not x: raise Bad(msg)
def add(*ps):
    r={}
    for p in ps:
        for k,v in p.items(): r[k]=r.get(k,0)+v
    return {k:v for k,v in r.items() if v}
def sc(x,p): return {k:v*x for k,v in p.items()} if x else {}
def mul(p,q,*rest):
    r={}
    for k,v in p.items():
        for l,w in q.items():
            z=(k[0]+l[0],k[1]+l[1],k[2]+l[2],k[3]+l[3]);r[z]=r.get(z,0)+v*w
    r={k:v for k,v in r.items() if v}
    return mul(r,*rest) if rest else r
one={(0,0,0,0):Q(1)}
def con(x): return {(0,0,0,0):Q(x)} if x else {}
c_={(1,0,0,0):Q(1)};t_={(0,0,0,1):Q(1)};M_=({(0,1,0,0):Q(1)},{(0,0,1,0):Q(1)})
class Cert:
    def __init__(s,name):
        it=iter(open(name+'.txt').read().split());q=lambda:Q(next(it));n=lambda:int(next(it))
        s.cl,s.ch,s.b,s.Dm,s.s=q(),q(),q(),q(),q(); s.Del={}
        for _ in range(n()):
            j=n();s.Del[j]=q()
        s.J=list(s.Del);s.ker=[]
        for _ in range(n()): s.ker.append((q(),{j:q() for j in s.J}))
        s.cells=[(n(),n(),n(),n(),*[q() for _ in range(10)]) for _ in range(n())]   # hand j d1 d2 m0 m1 k0 k1 l0 l1 r0 r1 z0 z1
        need(next(it,None) is None,'trailing data')
        s.K=lambda i,j:sum((th*w[i]*w[j] for th,w in s.ker),Q(0))
    def h0(s,j,c): return (1-s.b)*(j-c) if j>=c else s.b*(c-j)
    def side(s):
        a,b=A,s.b; need(0<b<1,'b');need(s.cl<s.ch,'slice');n=s.n=floor(s.cl);need(s.ch<=n+1,'slice contains an integer inside')
        need(all(0<=d<=s.Dm for d in s.Del.values()),'Del');need(all(th>=0 for th,_ in s.ker),'theta')
        need(s.J==list(range(s.J[0],s.J[-1]+1)) and s.J[0]>=1,'J list')
        lo,hi=s.J[0]-1,s.J[-1]+1
        need(lo<n and all(s.h0(lo,c)>=A+lo*s.Dm for c in (s.cl,s.ch)),'j below list') if lo>=1 else None
        need(hi>n+1 and all(s.h0(hi,c)>=A+hi*s.Dm for c in (s.cl,s.ch)) and 1-b>=s.Dm,'j above list')
        need((A+hi*s.Dm-s.Dm)**2<=8*b*(1-b),'range of t')   # PROOF.md sec 8: t in [-1,2]
        s.B=[]
        for i,(h,j,d1,d2,m0,m1,k0,k1,l0,l1,r0,r1,z0,z1) in enumerate(s.cells):
            need(j in s.Del and 1<=d1<=d2<=j and 0<=m0<m1 and h in (0,1),'cell shape')
            need(all(0<=k0+k1*m<=1 and l0+l1*m>=0 and r0+r1*m>=0 and z0+z1*m>=0 for m in (m0,m1)),f'signs cell {i}')
            if j>n: need(r0==0==r1,'r for p>=0')
            if h: need(j<=n and (1+Q(1,d2))*b>=a and s.Del[j]==0 and k0==1 and k1==0 and not any((l0,l1,r0,r1,z0,z1)) and s.K(j,j)==0 and m1<=1,'hand cell')
            s.B.append(A+d2*s.Dm-(j-d2)*s.Del[j])
        for j in s.J:
            for d in range(1,j+1):
                iv=sorted((x[4],x[5]) for x in s.cells if x[1]==j and x[2]<=d<=x[3])
                M=max(A+d*s.Dm-(j-d)*s.Del[j]-s.h0(j,c) for c in (s.cl,s.ch))
                if M<0: continue
                need(iv and iv[0][0]==0,f'cover start j{j} d{d}');e=Q(0)
                for x,y in iv: need(x<=e,'cover gap');e=max(e,y)
                need(e>=M,f'cover end j{j} d{d}')
    def polys(s,i,di,j,dj):
        V=[]
        for q,(k,d) in enumerate(((i,di),(j,dj))):
            _,J,_,_,_,_,k0,k1,l0,l1,r0,r1,z0,z1=s.cells[k];p=add(con(J),sc(-1,c_));m=M_[q];pos=J>s.n
            mu=add(m,p) if pos else m; nu=m if pos else add(m,sc(-1,p)); L=lambda x,y:add(con(x),sc(y,m))
            V.append(dict(J=J,d=Q(d),p=p,m=m,mu=mu,nu=nu,D=mu if pos else nu,ap=p if pos else sc(-1,p),G=add(mu,sc(-s.b,p)),kap=L(k0,k1),lam=L(l0,l1),r=L(r0,r1),ze=L(z0,z1)))
        F={};u1=add(one,sc(-1,t_));tt=mul(t_,u1);t2=mul(t_,t_);DD=mul(V[0]['D'],V[1]['D']);Z=[]
        for u,v in ((V[0],V[1]),(V[1],V[0])):
            d=u['d'];Dv=v['D'];Ku=s.K(u['J'],u['J']);nv=add(v['nu'],sc(1/d,v['p']));g=add(u['G'],con((u['J']-d)*s.Del[u['J']]))
            F=add(F,mul(DD,add(sc(1+1/d,g),con(-A-(d-1)*s.Del[v['J']]))),
                mul(u['kap'],tt,Dv),sc(-1/d,mul(u['kap'],u['m'],DD)), sc(-1,mul(u['lam'],nv,DD)),mul(u['lam'],t2,Dv),
                sc(-1,mul(u['r'],u['m'],nv,DD)),mul(u['r'],u['m'],t2,Dv),mul(u['r'],u['ap'],Dv,add(sc(2*s.s,t_),con(-s.s**2))),
                sc(-1,mul(u['ze'],u['mu'],DD)), sc(-Ku/d,mul(u['mu'],u['p'],add(u['mu'],u['nu']),DD)),sc(-Ku,mul(u['nu'],tt,DD)))
            Z+=[sc(2,mul(u['ze'],t_,DD)),sc(-1,mul(u['ze'],nv,DD))]
        F=add(F,sc(2*s.K(V[0]['J'],V[1]['J']),mul(t_,t2,DD)))
        C1=add(mul(V[0]['mu'],V[1]['mu']),sc(-1,t2));C2=add(mul(V[0]['nu'],V[1]['nu']),sc(-1,mul(u1,u1)))
        return [F,*Z,C1,C2,add(con(s.B[i]),sc(-1,V[0]['G'])),add(con(s.B[j]),sc(-1,V[1]['G'])),mul(DD,C1),mul(DD,C2)]   # 11 polynomials
SH=tuple(d+1 for d in DEG)
def dense(p,box):
    a=np.zeros(SH,dtype=object)+Q(0)
    for k,v in p.items():
        need(all(x<=y for x,y in zip(k,DEG)),'degree bound'); a[k]=v
    for ax,(lo,wd) in enumerate(box):   # x = lo + wd z, z in [0,1]
        n=DEG[ax]; T=np.array([[comb(i,k)*lo**(i-k)*wd**k if i>=k else Q(0) for i in range(n+1)] for k in range(n+1)],dtype=object)
        a=np.moveaxis(np.tensordot(T,a,axes=(1,ax)),0,ax)
    return a
HALF={}
for n in set(DEG):
    HALF[n]=[np.array([[2**(n-k) if i==k else 0 for i in range(n+1)] for k in range(n+1)],dtype=object),   # p(z/2) 2^n
             np.array([[comb(i,k)*2**(n-i) if i>=k else 0 for i in range(n+1)] for k in range(n+1)],dtype=object)]  # p((1+z)/2) 2^n
BE=[]
for n in DEG:   # power basis -> Bernstein coefficients, times lcm
    L=lcm(*[comb(n,i) for i in range(n+1)]); BE.append(np.array([[comb(k,i)*(L//comb(n,i)) if i<=k else 0 for i in range(n+1)] for k in range(n+1)],dtype=object))
def app(T,P,ax): return np.moveaxis(np.tensordot(T,P,axes=(1,ax)),0,ax)
def check(name,verbose=True):
    s=Cert(name);s.side();N=len(s.cells);L=(l.split() for l in open(name+'.tree'));stat=dict(leaves=0,tests=0,depth=0,roots=0)
    for i in range(N):
        for j in range(i,N):
            ci,cj=s.cells[i],s.cells[j]
            if ci[0] and cj[0]: continue
            r=next(L,None);need(r is not None and r==['R',str(i),str(j)],f'root {i} {j} missing');stat['roots']+=1
            ends=lambda x:[x[3]] if x[2]==x[3] else [x[3],x[2]]
            combos=[(d,e) for d in ends(ci) for e in ends(cj)]
            box=[(s.cl,s.ch-s.cl),(ci[4],ci[5]-ci[4]),(cj[4],cj[5]-cj[4]),(Q(-1),Q(3))]
            arr=[dense(p,box) for d,e in combos for p in s.polys(i,d,j,e)]
            den=lcm(*[x.denominator for a in arr for x in a.ravel()])
            ST=np.array([[int(x*den) for x in a.ravel()] for a in arr],dtype=object).reshape(len(combos),11,*SH)
            def rec(ST,dep):
                q=next(L,None);need(q is not None,'tree ends')
                if q[0]=='S':
                    need(len(q)==2 and q[1] in '0123','axis');k=int(q[1])
                    for h in (0,1): rec(app(HALF[DEG[k]][h],ST,k+2),dep+1)
                    return
                need(q[0]=='L' and len(q)==3+6*len(combos),'leaf');w=list(map(int,q[1:]));need(min(w)>=0,'negative multiplier')
                zu,zv=w[:2];stat['leaves']+=1;stat['tests']+=len(combos);stat['depth']=max(stat['depth'],dep)
                for e in range(len(combos)):
                    y=w[2+6*e:8+6*e]                       # units 1/4096, z units 1/64 : 4096 = 64^2
                    F=np.tensordot(np.array([4096,64*zu,zu*zu,64*zv,zv*zv]+[-x for x in y],dtype=object),ST[e],axes=(0,0))
                    for ax in range(4): F=app(BE[ax],F,ax)
                    need(min(F.ravel())>=0,f'negative coefficient, root {i} {j} leaf {stat["leaves"]}')
            rec(ST,0)
    need(next(L,None) is None,'extra lines')
    if verbose: print(name,'ACCEPTED c in [%s, %s] b %s cells %d'%(s.cl,s.ch,s.b,N),*['%s %d'%x for x in stat.items()],flush=True)
    return s,stat
if __name__=='__main__':
    ok=True
    for f in sys.argv[1:]:
        f=f[:-4] if f.endswith('.txt') else f
        try: check(f)
        except Bad as e: print(f,'REJECTED:',e,flush=True);ok=False
    sys.exit(0 if ok else 1)
