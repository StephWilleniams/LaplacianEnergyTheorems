# truth test of (S): for one c, interval of b allowed by small vertex-transitive graphs/ all graphs <=6 vertices with uniform/2-valued P
import numpy as np, networkx as nx, sys, itertools
from networkx.generators.atlas import graph_atlas_g
a=.8
Gs=[]
for G in graph_atlas_g():
    n=G.number_of_nodes()
    if n>=2 and n<=6 and nx.is_connected(G):
        A=nx.to_numpy_array(G); 
        # tau
        best=0;nodes=list(range(n))
        for mask in range(1<<n):
            S=[i for i in nodes if mask>>i&1]
            if len(S)>best and A[np.ix_(S,S)].sum()==0: best=len(S)
        Gs.append((A,n-best,A.sum(0)))
for n in range(7,14):
    A=np.ones((n,n))-np.eye(n); Gs.append((A,n-1,A.sum(0)))
def window(c):
    lo,hi,wl,wh=0,1,None,None
    js0=[j for j in range(1,40) if -1.45<j-c<2.6]
    for A,tau,d in Gs:
        n=len(d); js=[ [j for j in js0 if j>=d[i]] for i in range(n)]
        if any(len(x)==0 for x in js): continue
        if n<=4: it=itertools.product(*js)
        else: it=[tuple([j]*n) for j in js0 if j>=max(d)]
        for J in it:
            p=np.array(J)-c; ph=np.linalg.eigvalsh(np.diag(p)-A); ph=ph[ph>0].sum(); T=p.sum()
            # ph>=a tau+bT
            if T>1e-9:
                x=(ph-a*tau)/T
                if x<hi: hi,wh=x,(n,int(d.sum()/2),J)
            elif T<-1e-9:
                x=(a*tau-ph)/(-T)
                if x>lo: lo,wl=x,(n,int(d.sum()/2),J)
            elif ph<a*tau-1e-9: print('viol',c,J)
    return lo,hi,wl,wh
if __name__=='__main__':
    for c in np.arange(4.75,10.3,.05):
        lo,hi,wl,wh=window(c+1e-7); print('%.2f b in [%.4f,%.4f] %s %s %s'%(c,lo,hi,'OK' if lo<=hi else 'FALSE',wl,wh),flush=True)
