# exact: 3 GQ(3,9) + 25 K_28 each joined by one bridge to its own vertex of a hub K_28. LE = 2 sum_{lam<28}(28-lam).
import sympy as sp
x=sp.symbols('x');R=sp.Rational
def quot(cells,E): # cells sizes; E[i][j]= number of neighbours in cell j of a vertex in cell i ; Laplacian quotient
    n=len(cells);return sp.Matrix(n,n,lambda i,j:(sum(E[i])-E[i][i]) if i==j else -E[i][j])
# trivial sector: hub_a(3) hub_b(25) | u N N2 | c rest
T=quot([3,25,1,30,81,1,27],[[2,25,1,0,0,0,0],[3,24,0,0,0,1,0],[1,0,0,30,0,0,0],[0,0,1,2,27,0,0],[0,0,0,10,20,0,0],[0,1,0,0,0,0,27],[0,0,0,0,0,1,26]])
# standard rep of the 3 GQ arms (mult 2): hub vertices with sum 0: L_hub acts as 28, plus bridge
G=sp.Matrix([[29,-1,0,0],[-1,31,-30,0],[0,-1,28,-27],[0,0,-10,10]])
C=sp.Matrix([[29,-1,0],[-1,28,-27],[0,-1,1]])   # clique arms, mult 24
tot=0;hi=0;lo=0;cnt=0
for M,mult,nm in((T,1,'T'),(G,2,'G'),(C,24,'C')):
    p=sp.Poly(M.charpoly(x).as_expr(),x);print(nm,'mult',mult,sp.factor(p.as_expr()))
    for (a,b),k in p.intervals(eps=R(1,10**12)):
        if b<28: print('   root <28 in',float(a),float(b),'x',k*mult);hi+=mult*k*(28-a);lo+=mult*k*(28-b);cnt+=mult*k
        else: assert a>=28
print('eigenvalues below 28:',cnt);print('LE in',float(2*lo),float(2*hi));r=2*hi/990;print('ratio <=',float(r), 'rational bound ratio < 1.636716:',r<R(1636716,10**6),'>1.636715:',2*lo/990>R(1636715,10**6))
print('trace check',2*(3*3360+26*756)//2, 'mean degree',R(3*3360+26*756+56,1064))
