"""LP with penalty table as variables. RHS = a tau + sum_v phi(j,d), phi(j,j)=b p_j, phi(j,d)-phi(j,d-1)=Del_j(d)>=0, nondecreasing in d.
g_u = mu_u - phi. omega=1. d>=1 inside (no K2 condition). loss at u for neighbour v: (d_u-1-s) Del_v(d_v).
b variable in [b0-db,b0+db]; domain computed for the worst b. Domain m <= a + d*Dm - (h0 lower bound), Dm = cap of Del."""
import numpy as np, highspy, time, sys
from scipy.sparse import csr_matrix
from lpx import LP
class LPP(LP):
    def __init__(s,c,b0,db=.01,Dm=.02,NM=4,a=.8,sub=3,nt=41,d0=1,fam=('K','R','Q','RP','S3'),sig=(.5,),cap=20.,verbose=0,Dfix=None,klo=None,tri=True):
        s.c,s.b0,s.db,s.a,s.NM=c,b0,db,a,NM; s.fam=fam; s.sig=sig; s.verbose=verbose; s.cap=cap; s.Dm=Dm; s.klo=-cap if klo is None else klo
        s.pen=False; s.wlo=1; s.tri=tri
        jl=[j for j in range(1,60) if -4<j-c<4]
        st=[]
        for j in jl:
            p=j-c
            h=min((1-(b0+db))*p if p>=0 else -(b0-db)*p, (1-(b0-db))*p if p>=0 else -(b0+db)*p)
            for d in range(d0,j+1):
                M=a+d*Dm-h
                if M>1e-9: st.append((j,d,p,M,max(p,0.)))
        s.st=st; n=len(st); s.nst=n
        K=sub*(NM-1)+1; x=np.linspace(0,1,K); s.I=np.repeat(np.arange(n),K); s.x=np.tile(x,n); ar=np.array(st)
        s.J=ar[s.I,0]; s.d=ar[s.I,1]; s.p=ar[s.I,2]; s.M=ar[s.I,3]
        s.m=s.x*s.M; s.mu=s.m+np.maximum(s.p,0); s.nu=s.m+np.maximum(-s.p,0); s.D=np.maximum(s.mu,s.nu)
        y=s.x*(NM-1); s.k=np.minimum(y.astype(int),NM-2); s.f=y-s.k
        s.blocks=[]
        def blk(name,lo,hi): s.blocks.append((name,lo,hi))
        if 'K' in fam: blk('K',s.klo,1.)
        if 'R' in fam: blk('R',0,cap)
        if 'Q' in fam: blk('Q',0,cap)
        for z in sig:
            if 'RP' in fam: blk(('RP',z),0,cap)
            if 'QP' in fam: blk(('QP',z),0,cap)
        if 'Y' in fam: blk('Y',0,cap)
        if 'YS' in fam: blk('YS',0,cap)
        s.nb=len(s.blocks); s.nn=n*NM*s.nb
        s.U=sorted({int(q[0]) for q in st}); s.ker=[]
        if 'S3' in fam: s.ker+=[('S3',x,y) for i,x in enumerate(s.U) for y in s.U[i:]]
        if 'C' in fam: s.ker+=[('C',x,None) for x in s.U]+[('C',x,y) for i,x in enumerate(s.U) for y in s.U[i+1:] if not(x==s.U[0] and y==s.U[-1])]
        if 'S3n' in fam: s.ker+=[('S3n',x,y) for i,x in enumerate(s.U) for y in s.U[i:]]
        s.iD=s.nn+len(s.ker); s.Dix={}
        for j in s.U:
            for d in range(1,j+1): s.Dix[(j,d)]=s.iD+len(s.Dix)
        s.ib=s.iD+len(s.Dix); s.nv=s.ib+2
        s.sD=np.array([s.Dix[(int(q[0]),int(q[1]))] for q in st]); s.jcol={j:s.Dix[(j,1)] for j in s.U}
        P=len(s.m); Au,Bu=np.triu_indices(P)
        s1=np.sqrt(s.mu[Au]*s.mu[Bu]); s2=np.sqrt(s.nu[Au]*s.nu[Bu]); lo=np.maximum(-s1,1-s2); hi=np.minimum(s1,1+s2)
        ok=lo<=hi+1e-12; Au,Bu,lo,hi=Au[ok],Bu[ok],lo[ok],hi[ok]; g=np.linspace(-1.5,2.5,int(nt*2)+1)
        kl=np.searchsorted(g,lo,side='right'); kh=np.searchsorted(g,hi,side='left'); cnt=np.maximum(kh-kl,0)
        idx=np.repeat(np.arange(len(Au)),cnt); off=np.arange(cnt.sum())-np.repeat(np.cumsum(cnt)-cnt,cnt)
        T=np.concatenate([lo,hi,g[np.repeat(kl,cnt)+off]]); ix=np.concatenate([np.arange(len(Au)),np.arange(len(Au)),idx])
        s.A=Au[ix].astype(np.int32); s.B=Bu[ix].astype(np.int32); s.T=T; s.N=len(T); s.g=0*s.m; s.h=0*s.m
    def feats(s,X,Y,t,sv): return [q for q in LP.feats(s,X,Y,t,sv) if q[0]!='W']
    def base(s,X,Y,t,sv,x=None):
        # constant part and D,b columns
        d=s.d[X]; con=(1+1/d)*s.mu[X]-s.a
        return con
    def tail(s,x):  # g - mu at sample points
        z=np.array([sum(x[s.Dix[(int(j),i)]] for i in range(int(d)+1,int(j)+1)) for (j,d,p,M,h) in s.st])
        return z[s.I]-x[s.ib]*s.p
    def value(s,x,A,B,t,sv):
        z=x[:s.nn].reshape(s.nst*s.NM,s.nb); base=s.I*s.NM+s.k; val=z[base]*(1-s.f)[:,None]+z[base+1]*s.f[:,None]
        ix={b[0]:i for i,b in enumerate(s.blocks)}; E=np.zeros(len(t)); tl=s.tail(x); dl=x[s.sD][s.I]
        for X,Y in ((A,B),(B,A)):
            E+=s.base(X,Y,t,sv)+(1+1/s.d[X])*tl[X]-(s.d[X]-1-(sv if s.tri else 0))*dl[Y]
            for nm,e,co in s.feats(X,Y,t,sv): E+=co*val[X if e=='X' else Y,ix[nm]]
        for i,k in enumerate(s.ker):
            if x[s.nn+i]!=0: E+=x[s.nn+i]*s.kfeat(k,A,B,t)
        return E
    def rows(s,A,B,t,sv):
        n=len(t); ar=np.arange(n); R=[];C=[];V=[]; ix={b[0]:i for i,b in enumerate(s.blocks)}; con=np.zeros(n)
        for X,Y in ((A,B),(B,A)):
            con+=s.base(X,Y,t,sv); f=1+1/s.d[X]
            R.append(ar);C.append(np.full(n,s.ib));V.append(-f*s.p[X])
            R.append(ar);C.append(s.sD[s.I[Y]]);V.append(-(s.d[X]-1-(sv if s.tri else 0)))
            j=s.J[X].astype(int);d=s.d[X].astype(int);c0=np.array([s.jcol[q] for q in range(min(s.U),max(s.U)+1)])[j-min(s.U)]
            for i in range(1,max(s.U)):   # Del_j(d+i)
                q=d+i<=j
                if not q.any(): break
                R.append(ar[q]);C.append(c0[q]+d[q]+i-1);V.append(f[q])
            for nm,e,co in s.feats(X,Y,t,sv):
                Z=X; bs=(s.I[Z]*s.NM+s.k[Z])*s.nb+ix[nm]; R+=[ar,ar];C+=[bs,bs+s.nb];V+=[co*(1-s.f[Z]),co*s.f[Z]]
        for i,k in enumerate(s.ker): R.append(ar);C.append(np.full(n,s.nn+i));V.append(s.kfeat(k,A,B,t))
        R.append(ar);C.append(np.full(n,s.nv-1));V.append(-np.ones(n))
        M=csr_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C))),shape=(n,s.nv)); M.sum_duplicates(); M.data[abs(M.data)<1e-11]=0; M.eliminate_zeros(); return M,-con
    def solve(s,maxit=80,add=1500,tol=1e-5,early=None,tl=600,Dconst=False,Dpos=None):
        h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('threads',1); inf=highspy.kHighsInf
        lo=np.zeros(s.nv);up=np.full(s.nv,s.cap);cost=np.zeros(s.nv);cost[-1]=-1;lo[-1]=-50;up[-1]=1
        for q,(nm,l,u) in enumerate(s.blocks): lo[q:s.nn:s.nb]=l;up[q:s.nn:s.nb]=u
        for (j,d),i in s.Dix.items(): up[i]=s.Dm if (Dpos is None or j in Dpos) else 0.
        lo[s.ib]=s.b0-s.db;up[s.ib]=s.b0+s.db
        h.addVars(s.nv,lo,up); h.changeColsCost(s.nv,np.arange(s.nv),cost)
        r=[];cc=[];vv=[];n=0
        for (j,d),i in s.Dix.items():
            if d>1: r+=[n,n];cc+=[i,i-1];vv+=[1.,-1.];n+=1
        X=csr_matrix((vv,(r,cc)),shape=(n,s.nv)); h.addRows(n,np.zeros(n),np.full(n,0. if Dconst else inf),X.nnz,X.indptr[:-1],X.indices,X.data)
        sm=(np.minimum(s.d[s.A],s.d[s.B])-1); two=(sm>0)&s.tri
        A2=np.concatenate([s.A,s.A[two]]);B2=np.concatenate([s.B,s.B[two]]);T2=np.concatenate([s.T,s.T[two]]);S2=np.concatenate([0*sm,sm[two]])
        s.rl=[(None,n)]; N=len(T2); act=np.zeros(N,bool); rng=np.random.default_rng(1); new=rng.choice(N,min(N,3000),replace=False); t0=time.time()
        for it in range(maxit):
            s.rl.append((new,len(new))); act[new]=True; X,l=s.rows(A2[new],B2[new],T2[new],S2[new])
            h.addRows(X.shape[0],l,np.full(X.shape[0],inf),X.nnz,X.indptr[:-1],X.indices,X.data); h.run()
            if h.getModelStatus()!=highspy.HighsModelStatus.kOptimal: return None
            x=np.array(h.getSolution().col_value); s.x_=x; v=s.value(x,A2,B2,T2,S2)-x[-1]; bad=np.where((v<-tol)&~act)[0]
            if s.verbose: print(it,round(x[-1],5),len(bad),v.min(),round(time.time()-t0,1),flush=True)
            if len(bad)==0 or (early is not None and x[-1]<early) or time.time()-t0>tl: break
            o=bad[np.argsort(v[bad])]; key=s.I[A2[o]].astype(np.int64)*10000+s.I[B2[o]]; q=np.argsort(key,kind='stable'); ks=key[q]
            stt=np.r_[0,np.flatnonzero(np.diff(ks))+1]; rank=np.arange(len(q))-np.repeat(stt,np.diff(np.r_[stt,len(q)])); keep=np.zeros(len(o),bool); keep[q]=rank<max(4,add//max(1,len(stt))); new=o[keep]
        s.hist=it; s.final=len(bad)==0; s.sets=(A2,B2,T2,S2); s.b=x[s.ib]
        s.duals=np.array(h.getSolution().row_dual)
        return x[-1]
    def rowinfo(s,k):
        for new,n in s.rl:
            if k<n: return None if new is None else (s.sets[0][new[k]],s.sets[1][new[k]],s.sets[2][new[k]],s.sets[3][new[k]])
            k-=n
    def table(s):
        return {j:[round(float(s.x_[s.Dix[(j,d)]]),4) for d in range(1,j+1)] for j in s.U}
if __name__=='__main__':
    import itertools
    base=('K','R','Q','RP','S3')
    for c,b0,Dm in ((5.0,.62,.02),(5.0,.64,.02),(5.0,.64,.05),(5.0,.66,.03),(5.0,.68,.03),(5.0,.68,.06)):
        t0=time.time(); L=LPP(c,b0,Dm=Dm,fam=base,NM=4); r=L.solve(tl=120); print(c,b0,Dm,None if r is None else round(r,4),L.hist,L.final,'b',round(L.b,4),len(L.st),L.N,round(time.time()-t0,1),L.table(),flush=True); L.show_tight(5)
