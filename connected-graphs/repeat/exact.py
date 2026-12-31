# exact LE-2tau for each graph6 on stdin: integer char poly, factor, exact interval arithmetic of roots; ties settled when every irreducible factor straddling d has degree <=2
import sys,networkx as nx,sympy as sp,itertools
x=sp.symbols('x');cnt={}
for s in sys.stdin.read().split():
    G=nx.from_graph6_bytes(s.encode());n=len(G);m=G.number_of_edges();d=sp.Rational(2*m,n)
    L=sp.Matrix(n,n,lambda i,j:G.degree(i) if i==j else -int(G.has_edge(i,j)))
    nb=[sum(1<<j for j in G[i]) for i in range(n)]
    def al(c):
        if not c:return 0
        v=(c&-c).bit_length()-1;return max(1+al(c&~nb[v]&~(1<<v)),al(c&~(1<<v)) if nb[v]&c else 0)
    a=al((1<<n)-1);tot=sp.Integer(0);num=0;exact=True
    for f,k in sp.factor_list(L.charpoly(x).as_expr())[1]:
        p=sp.Poly(f,x);deg=p.degree()
        if deg<=2:tot+=k*sum(sp.Max(0,r-d) if r.is_Rational else (r-d if (r-d).is_positive else 0) for r in sp.roots(p,multiple=True))
        else:
            for (u,v),mu in p.intervals(eps=sp.Rational(1,10**20)):
                exact=False
                if u>=d:num+=k*mu*(u-d)
    val=sp.nsimplify(sp.simplify(2*tot-2*(n-a))) if exact else None
    fl=float(2*tot+2*num-2*(n-a));con=nx.is_connected(G);reg=len(set(dict(G.degree()).values()))==1
    print(s,'n',n,'alpha',a,'conn',con,'reg',reg,'LE-2tau =',val if exact else '~%.12f'%fl,flush=True)
