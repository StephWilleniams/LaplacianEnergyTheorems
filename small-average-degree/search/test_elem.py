"""Consistency tests (floating point, true matrices). For certified slices: (1) LE >= 1.6 tau for graphs whose mean degree is in a slice;
(2) statement (S) for random (H,j); (3) after the reductions: T_v <= Phi-RHS, families R,R',Y,S,K at vertices, sum T_v >= sum E', E' >= 0 on every edge with certified multipliers."""
import glob,sys,random,itertools
import numpy as np, networkx as nx
from chky import Cert
a=.8
def tau(G):
    n=G.number_of_nodes(); 
    if n==0: return 0
    return n-sum(max((len(c) for c in nx.find_cliques(nx.complement(G.subgraph(k)))),default=0) for k in nx.connected_components(G))
def spec(X):
    w,U=np.linalg.eigh(X);return (U*np.maximum(w,0))@U.T,(U*np.maximum(-w,0))@U.T
class S:
    def __init__(s,f):
        s.C=Cert(f);s.C.side();C=s.C;s.cl,s.ch,s.b,s.Dm,s.s=map(float,(C.cl,C.ch,C.b,C.Dm,C.s));s.D={j:float(x) for j,x in C.Del.items()};s.n=C.n
        s.cells=[tuple(map(float,x)) for x in C.cells];s.K={(i,j):float(C.K(i,j)) for i in C.J for j in C.J};s.J=C.J
    def cell(s,j,d,m):
        for x in s.cells:
            if x[1]==j and x[2]<=d<=x[3] and x[4]-1e-12<=m<=x[5]+1e-12: return x
def E(s,c,u,v,t):
    ju,du,mu_,xu=u;jv,dv,mv,xv=v;val=0;f=lambda x,i,m:x[i]+x[i+1]*m
    for (j,d,m,x),(J,D_,M,y) in ((u,v),(v,u)):
        p=j-c;P=J-c;mu=m+max(p,0);nu=m+max(-p,0);D=max(mu,nu);nv=M+max(-P,0);g=mu-s.b*p+(j-d)*s.D[j];K=s.K[j,j];z4=f(x,12,m);den=nv+P/d
        z=min(t/den,40) if (t>0 and den>1e-9) else (40. if t>0 else 0.)
        val+=(1+1/d)*g-a-(d-1)*s.D[J]+f(x,6,m)*(t*(1-t)/D-m/d)-f(x,8,m)*(nv+P/d-t*t/D)-f(x,10,m)*(m*(nv+P/d)-m*t*t/D-(abs(p)/D)*(2*s.s*t-s.s**2))-z4*(mu-2*z*t+z*z*den)-K*(mu*p*(mu+nu)/d+nu*t*(1-t))
    return val+2*s.K[ju,jv]*t**3
def test(s,c,G,j,st):
    G=nx.convert_node_labels_to_integers(G);j=list(j);first=True
    def phirhs(G,j):
        A=nx.to_numpy_array(G,nodelist=sorted(G));V=sorted(G);p=np.array([j[v]-c for v in V]);d=A.sum(0);X=np.diag(p)-A;M,N=spec(X);D=np.array([s.D.get(j[v],0.) for v in V])
        return A,V,p,d,M,N,D,np.trace(M)-(a*tau(G)+s.b*p.sum()-(D*(np.array([j[v] for v in V])-d)).sum())
    while G.number_of_nodes():
        A,V,p,d,M,N,D,gap=phirhs(G,j);st['S']=min(st['S'],gap);st['nS']+=1
        mu=np.diag(M);g=mu-s.b*p+D*(np.array([j[v] for v in V])-d)
        rm=[i for i in range(len(V)) if d[i]==0 or g[i]>=a+A[i]@D]
        if rm: G.remove_node(V[rm[0]]);continue
        break
    if not G.number_of_nodes(): return
    nu=np.diag(N);Dg=np.maximum(mu,nu);m=np.minimum(mu,nu);n=len(V);T=-M;st['red']+=1;xi=np.array([sum(M[i,k]**2 for k in range(n) if k!=i and not A[i,k]) for i in range(n)])
    co=A@A;Tv=np.array([g[i]+A[i]@g+xi[i]/Dg[i]-a*d[i]-sum(D[w]*co[i,w] for w in range(n) if w!=i and not A[i,w]) for i in range(n)])
    st['T']=min(st['T'],(gap-Tv).min())
    for u in range(n):
        B=np.flatnonzero(A[u]);t=T[u,B];du=len(B)
        st['K']=max(st['K'],abs((t*(1-t)).sum()-Dg[u]*m[u]-xi[u]));st['R']=min(st['R'],(nu[B]+p[B]/du-t*t/Dg[u]).sum())
        if p[u]<=0:
            for q in (.2,.5,.9): st["R'"]=min(st["R'"],(m[u]*(nu[B]+p[B]/du)-m[u]*t*t/Dg[u]-abs(p[u])/Dg[u]*(2*q*t-q*q)).sum())
        z=np.random.rand(du)*2;st['Y']=min(st['Y'],(mu[u]-2*z*t+z*z*(nu[B]+p[B]/du)).sum())
    w=np.random.randn(n);st['S3']=min(st['S3'],sum(w[u]**2*mu[u]*p[u]*(mu[u]+nu[u])/d[u]+w[v]**2*mu[v]*p[v]*(mu[v]+nu[v])/d[v]+(w[u]**2*nu[u]+w[v]**2*nu[v])*T[u,v]*(1-T[u,v])-2*w[u]*w[v]*T[u,v]**3 for u in range(n) for v in range(u) if A[u,v]))
    x=[s.cell(j[V[i]],d[i],m[i]) for i in range(n)]
    if any(q is None for q in x): st['nocell']+=1;return
    tot=0
    for u in range(n):
        for v in range(u):
            if A[u,v]:
                e=E(s,c,(j[V[u]],d[u],m[u],x[u]),(j[V[v]],d[v],m[v],x[v]),T[u,v]);st['E']=min(st['E'],e);st['nE']+=1;tot+=e
    st['sum']=min(st['sum'],Tv.sum()-tot)
def clebsch(): return nx.Graph([(x,x^y) for x in range(16) for y in (1,2,4,8,15)])
def gq24():
    # collinearity graph (10-regular, 27 vertices) = complement of the Schlaefli graph: lines on a cubic surface, adjacency = meeting
    L=[('a',i) for i in range(6)]+[('b',i) for i in range(6)]+[('c',i,j) for i in range(6) for j in range(i)]
    def meet(x,y):
        if x[0]=='c' and y[0]=='c': return not set(x[1:])&set(y[1:])
        if x[0]!='c' and y[0]!='c': return x[0]!=y[0] and x[1]!=y[1]
        if x[0]=='c': x,y=y,x
        return x[1] in y[1:]
    return nx.Graph([(x,y) for x,y in itertools.combinations(L,2) if meet(x,y)])
if __name__=='__main__':
    random.seed(int(sys.argv[1]));np.random.seed(int(sys.argv[1]));reps=int(sys.argv[2]);SL=[S(f[:-4]) for f in sorted(glob.glob('certY/*.txt'))]
    st=dict(S=9.,nS=0,T=9.,K=0.,R=9.,**{"R'":9.},Y=9.,S3=9.,E=9.,nE=0,sum=9.,red=0,nocell=0)
    base=[nx.complete_graph(n) for n in range(2,13)]+[nx.complete_bipartite_graph(i,k) for i in range(1,8) for k in range(i,12)]+[clebsch(),gq24(),nx.petersen_graph(),nx.cycle_graph(5),nx.icosahedral_graph(),nx.hypercube_graph(3),nx.hypercube_graph(4),nx.octahedral_graph(),nx.complete_multipartite_graph(2,2,2,2),nx.complete_multipartite_graph(3,3,3),nx.circulant_graph(13,[1,5]),nx.circulant_graph(13,[1,3,4]),nx.paley_graph(13).to_undirected(),nx.hoffman_singleton_graph()]
    # (1) unions
    worst=(9,);cnt=0
    for i,G in enumerate(base):
        for H in base[i:]:
            for x in range(0,5):
                for y in range(1 if x else 1,5):
                    n=x*len(G)+y*len(H);m2=2*(x*G.size()+y*H.size());c=m2/n
                    if not any(s.cl<=c<=s.ch for s in SL): continue
                    cnt+=1;l=lambda K,k:k*sum(abs(np.linalg.eigvalsh(nx.laplacian_matrix(K).toarray().astype(float))-c)) if k else 0
                    if not hasattr(G,'ta'): G.ta=tau(G)
                    if not hasattr(H,'ta'): H.ta=tau(H)
                    r=(l(G,x)+l(H,y))/(x*G.ta+y*H.ta)
                    if r<worst[0]: worst=(r,c,i,base.index(H) if False else (len(H),H.size()),x,y,(len(G),G.size()))
    print('unions with mean degree in the certified set:',cnt,'smallest LE/tau',worst,flush=True)
    for s in SL:
        for rep in range(reps):
            c=random.uniform(s.cl,s.ch) if rep%5 else random.choice((s.cl,s.ch))
            k=rep%4
            if k==0: G=random.choice([x for x in base if len(x)<=27 and max(dict(x.degree()).values())<=s.J[-1]]).copy()
            elif k==1:
                n=random.randint(4,13);G=nx.gnp_random_graph(n,random.uniform(.2,.95),seed=random.randrange(10**9))
            elif k==2:
                r=random.randint(3,s.J[-1]);n=random.randint(r+1,16);n+=(n*r)%2;G=nx.random_regular_graph(r,n,seed=random.randrange(10**9))
            else:
                B=random.choice([x for x in base if len(x)<=16]);G=B.copy();G=nx.convert_node_labels_to_integers(G)
                for _ in range(random.randint(1,4)):
                    if G.size(): G.remove_edge(*random.choice(list(G.edges())))
            G=nx.convert_node_labels_to_integers(G);d=dict(G.degree())
            if max(d.values())>s.J[-1]+1: continue
            lowj=max(s.J[0],1);mode=random.random();u=random.randint(s.n-1,s.n+2)
            j=[max(d[v],lowj,(u if mode<.6 else random.randint(s.n-1,s.n+2))) for v in G]
            test(s,c,G,j,st)
    print({k:(v if isinstance(v,int) else float('%.3g'%v)) for k,v in st.items()})
