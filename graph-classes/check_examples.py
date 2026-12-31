from fractions import Fraction as F
import sympy as sp, networkx as nx, itertools, math
x=sp.symbols('x')
s=[900,1140,13,1140,900]; n=sum(s); c=2000
Q=sp.zeros(5,5)
for i in range(5):
    for j in (i-1,i+1):
        if 0<=j<5: Q[i,j]-=s[j]; Q[i,i]+=s[j]
cp=sp.factor(Q.charpoly(x).as_expr()); print(cp)
deg=[s[i]-1+sum(s[j] for j in (i-1,i+1) if 0<=j<5) for i in range(5)]
z=sum(a*b for a,b in zip(s,deg)); g=z-c*n; print('n',n,'deg',deg,'g',g, 'balance',500*g+48139*(2000*1999-c*2000))
# exact N: sum-zero vectors: eigenvalue deg+1, mult s_i-1 (all >c?); quotient roots isolated rationally
assert all(d+1>c for d in deg) and sum(a-1 for a in s)+5==n
P=sp.Poly(Q.charpoly(x).as_expr(),x); lo=hi=F(0); below=0
for (a,b),m in P.intervals(eps=sp.Rational(1,10**12)):
    a,b=F(int(a.p),int(a.q)),F(int(b.p),int(b.q)); print(float(a),float(b),m)
    assert b<c or a>=c
    if b<c: lo+=m*(c-b); hi+=m*(c-a)
print('N in',float(lo),float(hi))
tau=500*(n-3)+48139*1999
print('LE-2tau upper bound', float(2*(500*hi+48139*c)-2*tau), 'lower',float(2*(500*lo+48139*c)-2*tau),'tau',tau)
H=nx.Graph(); lab=[]; 
def G(E): 
    g=nx.Graph(E); return g
K4=list(itertools.combinations(range(1,5),2)); K3=list(itertools.combinations(range(1,4),2))
for nm,E in (('G1',K4+[('i',1),('i',2),('i',3),('j',3),('j',4)]),('G2',K3+[('i',1),('i',2),('j',3)]),('G3',K3+[('i',1),('i',2),('j',2),('j',3)])):
    g=G(E); L=sp.Matrix(nx.laplacian_matrix(g).toarray().astype(int)); al=max(len(q) for q in nx.find_cliques(nx.complement(g)))
    p=L.charpoly(x); print(nm,sp.factor(p.as_expr()),'tau',len(g)-al,'z',2*g.number_of_edges(),[float(r) for r in sp.Poly(p.as_expr(),x).nroots()])
h=nx.from_graph6_bytes(b'HCrb`qi'); L=sp.Matrix(nx.laplacian_matrix(h).toarray().astype(int)); al=max(len(q) for q in nx.find_cliques(nx.complement(h)))
print('H9',sp.factor(L.charpoly(x).as_expr()),'alpha',al,'edges',h.number_of_edges(),'omega',max(map(len,nx.find_cliques(h))))
