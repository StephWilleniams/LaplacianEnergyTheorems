import numpy as np, networkx as nx, sys
from util import *
def g(s):
    G=nx.from_graph6_bytes(s.encode());return nx.to_numpy_array(G)
for s in ["Q~~wO??????G?~?~?^_Fy?~?B{?","QTm|y@??PAGF?QOLgBI@t?\\k@y_","L~?GWWJB_J_^{?","M`K?GGC?_A_T?[o??"]:
    A=g(s);n=len(A);L=np.diag(A.sum(1))-A;X=L-np.eye(n)*A.sum()/n;S=list(range(n));T=abs(np.linalg.eigvalsh(X)).sum();worst=1e9
    print(s,n,'LE-2tau',round(T-2*(n-alpha(A)),6),end=' ')
    while len(S)>5:
        w,Q=np.linalg.eigh(X[np.ix_(S,S)]);d=(Q*Q)@abs(w);S.pop(int(d.argmax()))
        k=len(S);v=abs(np.linalg.eigvalsh(X[np.ix_(S,S)])).sum();worst=min(worst,2*k*(1-alpha(A[np.ix_(S,S)])/n)-v)
    print('min chain slack',round(worst,4))
