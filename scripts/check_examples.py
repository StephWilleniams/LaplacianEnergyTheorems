"""Exact checks of the examples in the paper (integer characteristic polynomials, rational root isolation)."""
import networkx as nx, sympy as sp, itertools, numpy as np
from fractions import Fraction as F
def exact(G,name,sgn=-1):
    G=nx.convert_node_labels_to_integers(G); n=len(G); m=G.number_of_edges()
    al=max(len(c) for c in nx.find_cliques(nx.complement(G))); c=sp.Rational(2*m,n); x=sp.symbols('x')
    A=sp.Matrix(nx.to_numpy_array(G).astype(int).tolist()); D=sp.diag(*[G.degree(i) for i in range(n)])
    lo=hi=sp.Integer(0)
    for (a,b),k in sp.Poly((D+sgn*A).charpoly(x).as_expr(),x).intervals(eps=sp.Rational(1,10**12)):
        u=[abs(a-c),abs(b-c)]; lo+=k*(0 if a<=c<=b else min(u)); hi+=k*max(u)
    print(name,"n",n,"m",m,"dbar",c,"conn",nx.is_connected(G),"alpha",al,"2tau",2*(n-al),"E in [%.6f,%.6f]"%(lo,hi),"FAILS" if hi<2*(n-al) else "ok")
def multi(s,m,a):
    N=s*m; E=[(u,v) for u,v in itertools.combinations(range(N),2) if u//m!=v//m]+[(i*m+m-2,i*m+m-1) for i in range(s)]
    return nx.Graph(E+list(itertools.combinations(range(N,N+a),2))+[(0,N)])
for t in [(2,6,6),(3,4,8),(5,3,12)]: exact(multi(*t),"K_a+K_{s x m} %s"%(t,))
# QE of 13 GQ(2,4)+27 K_13, and the 1064-vertex connected graph, from spectra in exact rationals
def E(sp_,c): return sum(k*abs(F(x)-c) for x,k in sp_)
gq=[(20,1),(11,20),(5,6)]; k13=[(24,1),(11,12)]; c=F(13*270+27*156,702)
print("QE mix: dbar",c,"ratio",(13*E(gq,c)+27*E(k13,c))/(13*21+27*12))
g39=[(0,1),(28,90),(40,21)]; k28=[(0,1),(28,27)]; n=3*112+26*28; m=3*1680+26*378+28; c=F(2*m,n)
print("connected bound: n",n,"dbar",c,"ratio <=",(3*E(g39,c)+26*E(k28,c)+2*28)/F(3*(112-16)+26*27),float((3*E(g39,c)+26*E(k28,c)+56)/F(990)))
exact(nx.disjoint_union_all([nx.cycle_graph(5)]+[nx.complete_graph(2)]*3),"C_5+3K_2")
for parts,name in (((4,2,2),"K_4+2K_2, signless"),((3,2),"K_3+K_2, signless")): exact(nx.disjoint_union_all([nx.complete_graph(i) for i in parts]),name,1)
G=nx.Graph(list(itertools.combinations([3,4,7,8,12],2))+[(2,12),(0,6),(0,9),(0,10),(1,5),(1,6),(2,10),(2,11),(5,9),(5,10),(9,11)])
exact(G,"13 vertices, signless",1)
