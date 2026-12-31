# exact verification of the extremal examples (sympy / integers)
import itertools, sympy as sp
x,c=sp.symbols('x c')
def lap(n,E):
    L=sp.zeros(n)
    for u,v in E: L[u,u]+=1;L[v,v]+=1;L[u,v]-=1;L[v,u]-=1
    return L
def alpha(n,E):
    adj=[0]*n
    for u,v in E: adj[u]|=1<<v;adj[v]|=1<<u
    return max(bin(S).count('1') for S in range(1<<n) if all(not(S>>i&1) or not(adj[i]&S) for i in range(n)))
def spec(n,E):
    r=sp.roots(sp.Poly(lap(n,E).charpoly(x).as_expr(),x));assert sum(r.values())==n;return r
cyc=lambda n,S:sorted({tuple(sorted((i,(i+s)%n))) for i in range(n) for s in S})
s5=sp.sqrt(5);s15=sp.sqrt(15)
C5=cyc(5,[1]);C3=cyc(3,[1]);W=cyc(8,[1,4]);H=cyc(12,[2,3])
for nm,n,E in (('C5',5,C5),('K3',3,C3),('M8',8,W),('C12(2,3)',12,H)): print(nm,'m',len(E),'tau',n-alpha(n,E),'spectrum',{sp.nsimplify(k):v for k,v in spec(n,E).items()})
def LE(parts):
    n=sum(k*p[0] for k,p in parts);m=sum(k*len(p[1]) for k,p in parts);d=sp.Rational(2*m,n);t=sum(k*(p[0]-alpha(*p)) for k,p in parts)
    return n,m,d,t,sp.nsimplify(sp.simplify(sum(k*sum(v*sp.Abs(r-d) for r,v in spec(*p).items()) for k,p in parts)))
K2=(2,[(0,1)])
for nm,parts in (('C5+4K2',[(1,(5,C5)),(4,K2)]),('5K3+2M8',[(5,(3,C3)),(2,(8,W))]),('4K3+C12(2,3)',[(4,(3,C3)),(1,(12,H))])):
    n,m,d,t,L=LE(parts);print(nm,'n',n,'m',m,'dbar',d,'tau',t,'LE',L,'ratio',sp.simplify(L/t),float(L/t))
# mixture function for K3 + M8, 2<=c<=4-sqrt2
r=(2*c**2-12*c+48)/(18-c);cs=18-4*s15
print('r at c*',sp.simplify(r.subs(c,cs)-(16*s15-60)),'r\' at c*',sp.simplify(sp.diff(r,c).subs(c,cs)),'c*',float(cs),'2<=c*<=4-sqrt2',bool(2<cs) and bool(cs<4-sp.sqrt(2)),'value',float(16*s15-60))
dl=(97-43*s5)/41;g=(5-s5)/2;k0=6-2*s5
print('Delta<=2: delta identity',sp.simplify(2*(k0-g)*(g-1)/(g+4)-dl),'constant',float(2-dl))
