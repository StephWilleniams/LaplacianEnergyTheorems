import networkx as nx,sympy as sp,subprocess,numpy as np
from util import *
x=sp.symbols('x')
for f in ('v12.txt','v13.txt','v14.txt'):
    g=[l.split() for l in open(f)];t=[a for a,b,c in g if abs(float(b))<1e-6 and c=='1']
    c=subprocess.run(['nauty-labelg','-q'],input='\n'.join(t)+'\n',text=True,capture_output=True).stdout.split()
    for s in sorted(set(c)):
        G=nx.from_graph6_bytes(s.encode());n=len(G);m=G.number_of_edges();p=sp.Poly(nx.laplacian_matrix(G).toarray().astype(int).tolist() and sp.Matrix(nx.laplacian_matrix(G).toarray().astype(int).tolist()).charpoly(x).as_expr(),x)
        d=sp.Rational(2*m,n);le=sp.nsimplify(sum(k*sp.Abs(r-d) for r,k in sp.roots(p).items()));a=alpha(nx.to_numpy_array(G))
        print(f,s,n,m,'alpha',a,'LE-2tau exact',sp.simplify(le-2*(n-a)),sp.factor(p.as_expr()),[len(q) for q in nx.connected_components(nx.complement(G))])
