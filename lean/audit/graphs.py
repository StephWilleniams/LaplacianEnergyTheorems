# independent of the repository; own adjacency from the paper's prose, and a second one transcribed from the Lean definition
import itertools, numpy as np
def alpha(adj):
    n=len(adj); N=[sum(1<<j for j in range(n) if adj[i][j]) for i in range(n)]
    def f(S):
        if not S: return 0
        # vertex of min degree
        b=None
        T=S
        while T:
            v=(T&-T).bit_length()-1; T&=T-1
            d=bin(N[v]&S).count('1')
            if b is None or d<b[0]: b=(d,v)
        v=b[1]; best=0; c=[v]+[u for u in range(n) if (N[v]&S)>>u&1]
        for u in c: best=max(best,1+f(S&~N[u]&~(1<<u)))
        return best
    return f((1<<n)-1)
def info(A):
    A=np.array(A,float); n=len(A); assert (A==A.T).all() and not A.diagonal().any()
    d=A.sum(1); m=d.sum()/2; c=2*m/n
    ev=np.linalg.eigvalsh(np.diag(d)-A); q=np.linalg.eigvalsh(np.diag(d)+A)
    R=np.linalg.matrix_power(np.eye(n)+A,n)>0
    a=alpha(A.astype(int).tolist())
    return dict(n=n,m=m,mean=c,LE=abs(ev-c).sum(),QE=abs(q-c).sum(),alpha=a,tau=n-a,connected=bool(R.all()),spec=[(float(x),int(k)) for x,k in zip(*np.unique(ev.round(6),return_counts=True))])
def g(n,E):
    A=np.zeros((n,n),int)
    for a,b in E: assert a!=b and not A[a,b]; A[a,b]=A[b,a]=1
    return A
# paper: K66 parts P={0..5},Q={6..11}; extra 0-1, 6-7; K6 on 12..17; bridge from 12 to a vertex not on an added edge (2)
P=g(18,[(a,b) for a in range(6) for b in range(6,12)]+[(0,1),(6,7)]+list(itertools.combinations(range(12,18),2))+[(12,2)])
r=lambda u,v:(u<6 and v<6) or (6<=u<12 and 12<=v) or (u==6 and v==7) or (u==12 and v==13) or (u==0 and v==8)
Lg=np.array([[int(u!=v and (r(u,v) or r(v,u))) for v in range(18)] for u in range(18)])
import networkx as nx
print('18 paper',info(P)); print('18 lean',info(Lg)); print('iso',nx.is_isomorphic(nx.Graph(P),nx.Graph(Lg)))
# GQ(2,4) built independently: elliptic quadric Q-(5,2): singular points of a quadratic form in PG(5,2), collinear if orthogonal
def Qf(x): return (x[0]*x[1]+x[2]*x[3]+x[4]*x[4]+x[4]*x[5]+x[5]*x[5])%2
pts=[x for x in itertools.product((0,1),repeat=6) if any(x) and Qf(x)==0]
B=lambda x,y:(Qf(tuple((a+b)%2 for a,b in zip(x,y)))+Qf(x)+Qf(y))%2
H=np.array([[int(x!=y and B(x,y)==0) for y in pts] for x in pts])
lines=[('a',i) for i in range(6)]+[('b',i) for i in range(6)]+[('c',i,j) for i in range(6) for j in range(i+1,6)]
def meets(x,y):
    if x[0]=='a' and y[0]=='b': return x[1]!=y[1]
    if x[0] in 'ab' and y[0]=='c': return x[1] in y[1:]
    if x[0]=='c' and y[0]=='c': return not set(x[1:])&set(y[1:])
    return False
HL=np.array([[int(x!=y and (meets(x,y) or meets(y,x))) for y in lines] for x in lines])
print('GQ',info(H)); print('GQ lean',info(HL)); print('iso',nx.is_isomorphic(nx.Graph(H),nx.Graph(HL)))
def union(*Gs):
    n=sum(map(len,Gs)); A=np.zeros((n,n),int); o=0
    for X in Gs: A[o:o+len(X),o:o+len(X)]=X; o+=len(X)
    return A
K=lambda k:np.ones((k,k),int)-np.eye(k,dtype=int)
print('54',info(union(HL,K(9),K(9),K(9))))
# K_{4,4,4}+edges, K8
E=[(a,b) for a in range(12) for b in range(a+1,12) if a//4!=b//4]+[(0,1),(4,5),(8,9)]+[(12+a,12+b) for a,b in itertools.combinations(range(8),2)]
print('20',{k:v for k,v in info(g(20,E+[(12,2)])).items() if k!='spec'})
C5=g(5,[(i,(i+1)%5) for i in range(5)])
for nme,X in [('C5+3K2',union(C5,K(2),K(2),K(2))),('K3+K2',union(K(3),K(2))),('K4+2K2',union(K(4),K(2),K(2))),
  ('13',g(13,list(itertools.combinations((3,4,7,8,12),2))+[(2,12),(0,6),(0,9),(0,10),(1,5),(1,6),(2,10),(2,11),(5,9),(5,10),(9,11)]))]:
    print(nme,{k:v for k,v in info(X).items() if k!='spec'})
# sharpG of LimitSharp.lean vs paper's description, k=2,r=4 and r=8
def sharpG(k,r):
    V=[(0,c,s,j,e) for c in range(r) for s in (0,1) for j in range(k) for e in (0,1)]+[(1,c,i) for c in range(4*k) for i in range(r)]
    def ad(u,v):
        if u[0]!=v[0]: return 0
        if u[0]==0: return int(u[1]==v[1] and (u[2]!=v[2] or (u[3]==v[3] and u[4]!=v[4])))
        return int(u[1]==v[1] and u[2]!=v[2])
    return np.array([[ad(u,v) for v in V] for u in V])
for k,r in ((2,4),(3,6)): 
    X=sharpG(k,r); d=X.sum(1); c=d.mean(); ev=np.linalg.eigvalsh(np.diag(d)-X); print('sharpG LE',k,r,'mean',c,'LE',abs(ev-c).sum(),'6rs',6*r*2*k)
for k,r in ((2,8),(3,10)):
    X=sharpG(k,r); d=X.sum(1); c=d.mean(); ev=np.linalg.eigvalsh(np.diag(d)+X); print('sharpG QE',k,r,'mean',c,'QE',abs(ev-c).sum(),'6rs',6*r*2*k)
