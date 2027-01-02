# B: rebuild 1064-vertex graph. GQ(3,9) from scratch: Q^-(5,3) points (112), collinearity graph; full integer Laplacian; exact checks.
import numpy as np,itertools,sympy as sp
from fractions import Fraction as Fr
F=3
# elliptic form on F3^6: x1x2+x3x4+(x5^2+x6^2)  (x^2+y^2 anisotropic over F3)
pts=[p for p in itertools.product(range(3),repeat=6) if any(p) and p[next(i for i in range(6) if p[i])]==1 and (p[0]*p[1]+p[2]*p[3]+p[4]**2+p[5]**2)%3==0]
P=np.array(pts);N=len(P);G=np.zeros((6,6),int);G[0,1]=G[1,0]=G[2,3]=G[3,2]=1;G[4,4]=G[5,5]=2
A=((P@G@P.T)%3==0).astype(int);np.fill_diagonal(A,0)
k=set(A.sum(1));A2=A@A;print('N',N,'k',k,'lam',set(A2[A==1]),'mu',set(A2[(A==0)&(np.eye(N)==0)]))
# assemble
n=28+3*112+25*28;L=np.zeros((n,n),int)
K=np.ones((28,28),int)-np.eye(28,dtype=int);Adj=np.zeros((n,n),int);Adj[:28,:28]=K;o=28
for i in range(3):Adj[o:o+112,o:o+112]=A;Adj[i,o]=Adj[o,i]=1;o+=112
for i in range(3,28):Adj[o:o+28,o:o+28]=K;Adj[i,o]=Adj[o,i]=1;o+=28
assert o==n and (Adj==Adj.T).all();m=Adj.sum()//2;print('n',n,'m',m,'2m/n',Fr(int(2*m),n))
L=np.diag(Adj.sum(1))-Adj;w=np.linalg.eigvalsh(L.astype(float));print('LE full matrix',repr(abs(w-28).sum()),'ratio/990',abs(w-28).sum()/990,'n<28:',(w<28-1e-6).sum())
print(w[:30])
# connected?
s=np.zeros(n,bool);s[0]=1
while True:
    t=s|(Adj[s].any(0))
    if (t==s).all():break
    s=t
print('connected',s.all())
# my own equitable partition found by colour refinement, quotient charpoly exact
col=np.zeros(n,int)
while True:
    sig=[(col[v],)+tuple(np.bincount(col[Adj[v]==1],minlength=col.max()+1)) for v in range(n)];u={s:i for i,s in enumerate(sorted(set(sig)))};c=np.array([u[s] for s in sig])
    if c.max()==col.max():break
    col=c
q=col.max()+1;print('coarsest equitable partition cells',np.bincount(col));x=sp.symbols('x')
B=sp.Matrix(q,q,lambda i,j:int(L[np.where(col==i)[0][0]][col==j].sum()));p=sp.factor(B.charpoly(x).as_expr());print('trivial sector',p)
# exact full char poly verification: claimed multiset vs exact power sums mod large primes / integer traces
x5=sp.Poly(x**5-100*x**4+3327*x**3-37980*x**2+35051*x-380,x);x3=sp.Poly(x**3-70*x**2+1198*x-10,x);x2=sp.Poly(x**2-30*x+1,x)
def mults():
    return [(sp.Poly(x,x),1),(x5,1),(x3,2),(x2,24)]
deg=1+5+6+48;rem=n-deg
# remaining eigenvalues 28 (a times) and 40 (b times), solve from trace; then verify rank exactly mod p
tr=int(np.trace(L));known=100+140+720;a=sp.Rational(40*rem-(tr-known),12);b=rem-a;print('mult of 28',a,'of 40',b)
def detmod(M,p):
    M=M.copy()%p;d=1;n=len(M)
    for c in range(n):
        r=np.nonzero(M[c:,c])[0]
        if len(r)==0:return 0
        r=r[0]+c
        if r!=c:M[[c,r]]=M[[r,c]];d=-d
        d=d*int(M[c,c])%p;inv=pow(int(M[c,c]),-1,p);f=M[c+1:,c]*inv%p;nz=np.nonzero(f)[0]
        M[c+1+nz,c:]=(M[c+1+nz,c:]-f[nz,None]*M[c,c:])%p
    return d%p
import random;random.seed(5)
for pr in (2147483629,2147483587):
    for _ in range(3):
        z=random.randrange(pr);lhs=detmod(z*np.eye(n,dtype=np.int64)-L.astype(np.int64),pr);rhs=pow((z-28)%pr,int(a),pr)*pow((z-40)%pr,int(b),pr)%pr
        for f,mu in mults():rhs=rhs*pow(int(f.eval(z))%pr,mu,pr)%pr
        print('charpoly identity at random point mod',pr,lhs==rhs)
lo=hi=Fr(28);cnt=1
for f,mu in mults()[1:]:
    for (u,v),k in f.intervals(eps=sp.Rational(1,10**15)):
        if v<28:lo+=mu*(28-Fr(int(v.p),int(v.q)));hi+=mu*(28-Fr(int(u.p),int(u.q)));cnt+=mu;print('root',float(u),'x',mu)
        else:assert u>28
print('count<28',cnt,'LE in',float(2*lo),float(2*hi),'ratio',float(2*lo/990),float(2*hi/990),2*hi/990<Fr(1636716,10**6),2*lo/990>Fr(1636715,10**6))
# alpha(GQ(3,9)) exact, twice: (i) with first point fixed (vertex-transitive by Witt), (ii) 16-coclique explicit
nb=[sum(1<<j for j in range(N) if A[i,j]) for i in range(N)];best=0;bs=None;nodes=0
def cover(c): # greedy partition of c into cliques, returns ordered list and bounds
    order=[];bd=[];k=0
    while c:
        k+=1;q=c
        while q:
            v=(q&-q).bit_length()-1;c&=~(1<<v);q&=nb[v];order.append(v);bd.append(k)
    return order,bd
def rec(c,sz,S):
    global best,bs,nodes
    nodes+=1
    if not c:
        if sz>best:best=sz;bs=S
        return
    od,bd=cover(c)
    for v,b in zip(reversed(od),reversed(bd)):
        if sz+b<=best:return
        rec(c&~nb[v]&~(1<<v),sz+1,S+[v]);c&=~(1<<v)
import sys,time;t=time.time()
nonadj=((1<<N)-1)&~nb[0]&~1
# two-point transitivity on non-collinear pairs (Witt): fix 0 and one more
v=(nonadj&-nonadj).bit_length()-1
rec(nonadj&~nb[v]&~(1<<v),2,[0,v]);print('alpha(GQ(3,9)) =',best,'nodes',nodes,round(time.time()-t),'s; set independent',all(not A[i,j] for i in bs for j in bs),flush=True)
