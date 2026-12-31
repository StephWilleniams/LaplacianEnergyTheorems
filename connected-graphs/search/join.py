# joined unions reduced by symmetry. Component: ('K',a) with ends at distinct vertices; ('S',N,k,lam,mu,r,s,alpha) SRG with ONE end vertex.
import numpy as np
def srgmult(N,k,r,s):
    f=round((-k-(N-1)*s)/(r-s));return f,N-1-f
def build(comps,edges,one=False):
    """edges: list of (i,j); each bridge uses a fresh vertex in a clique (unless one=True), the unique end vertex in an SRG."""
    ends=[[] for _ in comps];E=[]
    def newend(i):
        if (comps[i][0]=='S' or one) and ends[i]: return (i,0)
        ends[i].append(1);return (i,len(ends[i])-1)
    for i,j in edges:E.append((newend(i),newend(j)))
    rows=[];off={};blocks=[];rest=[];n=0;tot2=0;tau=0
    for i,c in enumerate(comps):
        t=len(ends[i])
        if c[0]=='K':
            a=c[1];assert t<=a;sz=[1]*t+([a-t] if a>t else []);q=len(sz);B=np.zeros((q,q))
            for x in range(q):
                for y in range(q):B[x,y]=(a if x==y else 0)-np.sqrt(sz[x]*sz[y])
            rest.append((a,a-q));n+=a;tot2+=a*(a-1);tau+=a-1
        else:
            _,N,k,l,m,r,s,al=c;C=np.array([[0,k,0],[1,l,k-1-l],[0,m,k-m]],float);sz=np.array([1,k,N-1-k],float)
            S=np.diag(np.sqrt(sz))@C@np.diag(1/np.sqrt(sz));S=(S+S.T)/2;B=k*np.eye(3)-S;f,g=srgmult(N,k,r,s);rest+=[(k-r,f-1),(k-s,g-1)];n+=N;tot2+=N*k;tau+=N-al
        blocks.append(B);off[i]=sum(len(b) for b in blocks[:-1])
    M=np.zeros((sum(map(len,blocks)),)*2)
    for i,b in enumerate(blocks):M[off[i]:off[i]+len(b),off[i]:off[i]+len(b)]=b
    for (i,x),(j,y) in E:
        u,v=off[i]+x,off[j]+y;M[u,u]+=1;M[v,v]+=1;M[u,v]-=1;M[v,u]-=1
    d=(tot2+2*len(edges))/n;w=np.linalg.eigvalsh(M);LE=abs(w-d).sum()+sum(m*abs(e-d) for e,m in rest)
    return LE,tau,n,d,w
GQ24=('S',27,10,1,5,1,-5,6);GQ39=('S',112,30,2,10,2,-10,16);HS=('S',100,22,0,6,2,-8,22);G162=('S',162,56,10,24,2,-16,21);MCL=('S',275,112,30,56,2,-28,22)
def star(H,p,a,q): # hub clique 0
    return [('K',a)]*q+[H]*p,[(0,i) for i in range(1,p+q)]
def cat(H,p,a,q): # balanced: path of cliques, H's hung evenly
    return [('K',a)]*q+[H]*p,[(i,i+1) for i in range(q-1)]+[((i*q)//p,q+i) for i in range(p)]
if __name__=='__main__':
    LE,tau,n,d,w=build(*star(GQ39,3,28,26));print('check 1.63672:',LE/tau,n,d)
    for nm,H,a0,amax in (('GQ(2,4)',GQ24,9,12),('GQ(3,9)',GQ39,28,6),('HS',HS,20,5),('162',G162,54,8),('McL',MCL,110,8)):
        res=[]
        for p in range(1,amax+1):
            for a in (a0-1,a0,a0+1):
                q0=p*H[1]*(H[2]-a0)/a0
                for q in range(max(1,int(q0*.7)),int(q0*1.6)+3):
                    for tn,T in (('star',star),('cat',cat)):
                        if tn=='star' and p+q-1>a:continue
                        LE,tau,n,d,w=build(*T(H,p,a,q));res.append((LE/tau,tn,p,a,q,n,round(d,4),round(LE,4),tau))
        res.sort();print(nm);[print('  ',r) for r in res[:4]]
