"""General LP for the edge inequality at one c. See NOTES. States (j,d), multipliers piecewise linear in m (NM nodes on [0,M]).
E(u,v)=e(u;v)+e(v;u)-kernels, edge variable s = number of triangles on uv in [0,min(d)-1].
Families (per ordered end u):
 W  omega (weight of T_u), [wlo,1]
 A  loss bound: omega_v Del_w + omega_w Del_v <= A_v + A_w
 PI weight of the deletion of u alone
 K,R,Q,RP(sig),QP(sig),Y,YS
kernels over groups of j: S3 (cube, comp nu), C ((w-w')^2 t(1-t))
"""
import numpy as np, highspy, time, sys
from scipy.sparse import csr_matrix
class LP:
    def __init__(s,c,b,phi=None,NM=5,a=.8,sub=3,nt=41,d0=2,wlo=1.,fam=('K','R','Q','RP','S3'),sig=(.5,),tri=True,cap=20.,verbose=0,kc=0.,Dmax=None,dcls=None):
        s.c,s.b,s.a,s.NM=c,b,a,NM; s.fam=fam; s.sig=sig; s.tri=tri; s.verbose=verbose; s.wlo=wlo;s.cap=cap
        # Del: function (j,d)->Delta_j(d), d=1..j
        Del=phi if phi else (lambda j,d:0.)
        s.pen=phi is not None
        st=[]
        jl=[j for j in range(1,60) if -3<j-c<4]
        s.Dm=max(Del(j,d) for j in jl for d in range(1,j+1)) if Dmax is None else Dmax
        for j in jl:
            p=j-c; ff=0.; F={j:0.}
            for d in range(j-1,-1,-1): F[d]=F[d+1]-Del(j,d+1)
            for d in range(d0,j+1):
                h=((1-b)*p if p>=0 else -b*p)-F[d]   # g = m + h
                M=a+d*s.Dm-h
                if M>1e-9: st.append((j,d,p,M,h,Del(j,d)))
        s.st=st; n=len(st)
        # sample points
        K=sub*(NM-1)+1; x=np.linspace(0,1,K)
        s.I=np.repeat(np.arange(n),K); s.x=np.tile(x,n)
        ar=np.array(st); s.J=ar[s.I,0]; s.d=ar[s.I,1]; s.p=ar[s.I,2]; s.M=ar[s.I,3]; s.h=ar[s.I,4]; s.Del=ar[s.I,5]
        s.m=s.x*s.M; s.mu=s.m+np.maximum(s.p,0); s.nu=s.m+np.maximum(-s.p,0); s.D=np.maximum(s.mu,s.nu); s.g=s.m+s.h
        y=s.x*(NM-1); s.k=np.minimum(y.astype(int),NM-2); s.f=y-s.k
        s.nst=n
        # variable blocks
        s.blocks=[]
        def blk(name,lo,hi): s.blocks.append((name,lo,hi))
        blk('W',wlo,1.)
        if s.pen: blk('A',0,cap); blk('PI',0,cap)
        if 'K' in fam: blk('K',-cap,1.)
        if 'R' in fam: blk('R',0,cap)
        if 'Q' in fam: blk('Q',0,cap)
        for z in sig:
            if 'RP' in fam: blk(('RP',z),0,cap)
            if 'QP' in fam: blk(('QP',z),0,cap)
        if 'Y' in fam: blk('Y',0,cap)
        if 'YS' in fam: blk('YS',0,cap)
        s.nb=len(s.blocks); s.nn=n*NM*s.nb
        s.U=sorted({int(q[0]) for q in st})
        s.ker=[]
        if 'S3' in fam: s.ker+=[('S3',x,y) for i,x in enumerate(s.U) for y in s.U[i:]]
        if 'C' in fam: s.ker+=[('C',x,None) for x in s.U]+[('C',x,y) for i,x in enumerate(s.U) for y in s.U[i+1:] if not(x==s.U[0] and y==s.U[-1])]
        if 'S3n' in fam: s.ker+=[('S3n',x,y) for i,x in enumerate(s.U) for y in s.U[i:]]
        s.nv=s.nn+len(s.ker)+1
        # pairs with t range
        P=len(s.m); Au,Bu=np.triu_indices(P)
        s1=np.sqrt(s.mu[Au]*s.mu[Bu]); s2=np.sqrt(s.nu[Au]*s.nu[Bu]); lo=np.maximum(-s1,1-s2); hi=np.minimum(s1,1+s2)
        ok=lo<=hi+1e-12; Au,Bu,lo,hi=Au[ok],Bu[ok],lo[ok],hi[ok]
        th=np.linspace(0,1,9)
        T=[];AA=[];BB=[]
        g=np.linspace(-1.5,2.5,int(nt*2)+1)
        # grid t inside [lo,hi] + ends
        kl=np.searchsorted(g,lo,side='right'); kh=np.searchsorted(g,hi,side='left'); cnt=np.maximum(kh-kl,0)
        idx=np.repeat(np.arange(len(Au)),cnt); off=np.arange(cnt.sum())-np.repeat(np.cumsum(cnt)-cnt,cnt)
        T=np.concatenate([lo,hi,g[np.repeat(kl,cnt)+off]]); ix=np.concatenate([np.arange(len(Au)),np.arange(len(Au)),idx])
        s.A=Au[ix].astype(np.int32); s.B=Bu[ix].astype(np.int32); s.T=T
        s.N=len(T)
    def feats(s,X,Y,t,sv):
        """coefficients at end X (neighbour Y): list of (block name, which end, coef)"""
        d,p,m,D,mu,nu=s.d[X],s.p[X],s.m[X],s.D[X],s.mu[X],s.nu[X]
        pY,mY,nY=s.p[Y],s.mu[Y],s.nu[Y]
        o=[('W','X',s.g[X]/d-s.a),('W','Y',s.g[X])]
        if s.pen: o+=[('A','Y',-(d-1-sv)),('PI','X',(s.g[X]-s.a)/d-s.Del[Y])]
        D=np.maximum(D,1e-9)
        if not s.tri: sR=0*sv; sQ=s.d[Y]-1
        else: sR=sv; sQ=sv
        for (nm,l,h) in s.blocks:
            if nm=='K': o.append((nm,'X',t*(1-t)/D-m/d))
            elif nm=='R': o.append((nm,'X',-(nY+(pY-sR)/d-t*t/D)))
            elif nm=='Q': o.append((nm,'X',-(mY+(sQ-pY)/d-(1-t)**2/D)))
            elif isinstance(nm,tuple) and nm[0]=='RP': o.append((nm,'X',np.where(p<0,-(m*(nY+(pY-sR)/d)-m*t*t/D+p/D*(2*nm[1]*t-nm[1]**2)),0)))
            elif isinstance(nm,tuple) and nm[0]=='QP': o.append((nm,'X',np.where(p>0,-(m*(mY+(sv-pY)/d)-m*(1-t)**2/D-p/D*(2*nm[1]*(1-t)-nm[1]**2)),0)))
            elif nm=='Y':
                den=nY+pY/d; z=np.where(t>0,np.where(den>t/8,t/np.maximum(den,1e-9),8.),0.); o.append((nm,'X',-(mu-2*z*t+z*z*den)))
            elif nm=='YS':
                sm=np.minimum(d,s.d[Y])-1; den=mY+(sm-pY)/d; z=np.where(t<1,np.where(den>(1-t)/8,(1-t)/np.maximum(den,1e-9),8.),0.); o.append((nm,'X',-(nu-2*z*(1-t)+z*z*(mY+(sv-pY)/d))))
        return o
    def kfeat(s,k,X,Y,t):
        ty,a,b=k
        if b is None: iX=(s.J[X]==a)*1.; iY=(s.J[Y]==a)*1.
        else: iX=((s.J[X]>=a)&(s.J[X]<=b))*1.; iY=((s.J[Y]>=a)&(s.J[Y]<=b))*1.
        if ty=='C': return -(iX-iY)**2*t*(1-t)
        if ty=='S3':
            V=lambda Z:s.mu[Z]*s.p[Z]*(s.mu[Z]+s.nu[Z])/s.d[Z]+s.nu[Z]*t*(1-t)
            return -(iX*V(X)+iY*V(Y)-2*iX*iY*t**3)
        if ty=='S3n': # N^3 with comp mu : nu^3 - nu mu^2 = -nu p (mu+nu); adjacent N=1-t
            V=lambda Z:-s.nu[Z]*s.p[Z]*(s.mu[Z]+s.nu[Z])/s.d[Z]+s.mu[Z]*t*(1-t)
            return -(iX*V(X)+iY*V(Y)+2*iX*iY*(1-t)**3)
    def value(s,x,A,B,t,sv):
        z=x[:s.nn].reshape(s.nst*s.NM,s.nb)
        base=s.I*s.NM+s.k; val=z[base]*(1-s.f)[:,None]+z[base+1]*s.f[:,None]   # at sample points
        ix={b[0]:i for i,b in enumerate(s.blocks)}
        E=np.zeros(len(t))
        for X,Y in ((A,B),(B,A)):
            for nm,e,co in s.feats(X,Y,t,sv): E+=co*val[X if e=='X' else Y,ix[nm]]
        for i,k in enumerate(s.ker):
            if x[s.nn+i]!=0: E+=x[s.nn+i]*s.kfeat(k,A,B,t)
        return E
    def rows(s,A,B,t,sv):
        n=len(t); ar=np.arange(n); R=[];C=[];V=[]; ix={b[0]:i for i,b in enumerate(s.blocks)}
        for X,Y in ((A,B),(B,A)):
            for nm,e,co in s.feats(X,Y,t,sv):
                Z=X if e=='X' else Y; base=(s.I[Z]*s.NM+s.k[Z])*s.nb+ix[nm]
                R+=[ar,ar];C+=[base,base+s.nb];V+=[co*(1-s.f[Z]),co*s.f[Z]]
        for i,k in enumerate(s.ker): R.append(ar);C.append(np.full(n,s.nn+i));V.append(s.kfeat(k,A,B,t))
        R.append(ar);C.append(np.full(n,s.nv-1));V.append(-np.ones(n))
        M=csr_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C))),shape=(n,s.nv)); M.sum_duplicates(); M.data[abs(M.data)<1e-11]=0; M.eliminate_zeros(); return M
    def solve(s,maxit=60,add=1500,tol=1e-5,early=None,tl=600):
        h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('threads',1)
        lo=np.zeros(s.nv);up=np.full(s.nv,s.cap);cost=np.zeros(s.nv);cost[-1]=-1;lo[-1]=-50;up[-1]=1
        for i in range(s.nst*s.NM):
            for q,(nm,l,u) in enumerate(s.blocks):
                lo[i*s.nb+q]=l;up[i*s.nb+q]=u
        inf=highspy.kHighsInf
        h.addVars(s.nv,lo,up); h.changeColsCost(s.nv,np.arange(s.nv),cost)
        ix={b[0]:i for i,b in enumerate(s.blocks)}
        # kappa <= omega
        ext=[]
        if 'K' in s.fam:
            for i in range(s.nst*s.NM): ext.append(((i*s.nb+ix['W'],1.),(i*s.nb+ix['K'],-1.)))
        if s.pen:  # A_v+A_w >= om_v Del_w + om_w Del_v at nodes, by state pair (nodes: all)
            Dl=np.repeat([q[5] for q in s.st],s.NM)
            nn=s.nst*s.NM
            if s.wlo<1:
                for i in range(nn):
                    for j in range(i,nn): ext.append(((i*s.nb+ix['A'],1.),(j*s.nb+ix['A'],1.),(i*s.nb+ix['W'],-Dl[j]),(j*s.nb+ix['W'],-Dl[i])) if i!=j else ((i*s.nb+ix['A'],2.),(i*s.nb+ix['W'],-2*Dl[i])))
            else:
                for i in range(nn): ext.append(((i*s.nb+ix['A'],1.),(i*s.nb+ix['W'],-Dl[i])))
        r=np.repeat(np.arange(len(ext)),[len(e) for e in ext]); cc=[q[0] for e in ext for q in e]; vv=[q[1] for e in ext for q in e]
        X=csr_matrix((vv,(r,cc)),shape=(len(ext),s.nv))
        h.addRows(X.shape[0],np.zeros(X.shape[0]),np.full(X.shape[0],inf),X.nnz,X.indptr[:-1],X.indices,X.data)
        # constraints: two copies s=0,smax if tri or Q/YS present
        sm=(np.minimum(s.d[s.A],s.d[s.B])-1)
        A2=np.concatenate([s.A,s.A]);B2=np.concatenate([s.B,s.B]);T2=np.concatenate([s.T,s.T]);S2=np.concatenate([0*sm,sm])
        N=len(T2); act=np.zeros(N,bool); rng=np.random.default_rng(1); new=rng.choice(N,min(N,3000),replace=False)
        t0=time.time(); hist=None
        for it in range(maxit):
            act[new]=True; X=s.rows(A2[new],B2[new],T2[new],S2[new])
            h.addRows(X.shape[0],np.zeros(X.shape[0]),np.full(X.shape[0],inf),X.nnz,X.indptr[:-1],X.indices,X.data)
            h.run(); ms=h.getModelStatus()
            if ms!=highspy.HighsModelStatus.kOptimal: return None
            x=np.array(h.getSolution().col_value); s.x_=x
            v=s.value(x,A2,B2,T2,S2)-x[-1]; bad=np.where((v<-tol)&~act)[0]
            if s.verbose: print(it,round(x[-1],5),len(bad),v.min(),round(time.time()-t0,1),flush=True)
            if len(bad)==0: break
            if early is not None and x[-1]<early: break
            if time.time()-t0>tl: break
            # choose worst per (A state,B state) to diversify
            o=bad[np.argsort(v[bad])]; key=s.I[A2[o]].astype(np.int64)*10000+s.I[B2[o]]; 
            q=np.argsort(key,kind='stable'); ks=key[q]; st=np.r_[0,np.flatnonzero(np.diff(ks))+1]; rank=np.arange(len(q))-np.repeat(st,np.diff(np.r_[st,len(q)]))
            keep=np.zeros(len(o),bool); keep[q]=rank<max(4,add//max(1,len(st))); new=o[keep]
        s.v=v; s.hist=it
        dual=np.array(h.getSolution().row_dual)
        s.tight=None
        o=np.where(act)[0]; k=o[np.argsort(v[o])[:0]]
        # tight rows by dual
        s.sets=(A2,B2,T2,S2); s.act=act
        s.final=(len(bad)==0)
        return x[-1]
    def show_tight(s,n=12):
        A2,B2,T2,S2=s.sets; v=s.value(s.x_,A2,B2,T2,S2)-s.x_[-1]
        o=np.argsort(v)[:n*20]; seen=set()
        for k in o:
            q=(s.J[A2[k]],s.d[A2[k]],s.J[B2[k]],s.d[B2[k]])
            if q in seen: continue
            seen.add(q); print('  u(j%d d%d m%.3f) v(j%d d%d m%.3f) t%.3f s%d  %.1e'%(*q[:2],s.m[A2[k]],*q[2:],s.m[B2[k]],T2[k],S2[k],v[k]))
            if len(seen)>=n: break
if __name__=='__main__':
    base=('K','R','Q','RP','S3')
    for c,b in ((4.85,.62),(5.15,.60),(4.9,.63),(5.8,.64),(6.65,.62),(9.2,.61)):
        for nm,kw in (('base',dict(fam=base,tri=True)),('+QP,Y,YS,C',dict(fam=base+('QP','Y','YS','C'))),('+om',dict(fam=base+('QP','Y','YS','C'),wlo=.3))):
            t0=time.time(); L=LP(c,b,NM=4,**kw); r=L.solve(tl=200); print(c,b,nm,None if r is None else round(r,4),L.hist,L.final,len(L.st),L.N,round(time.time()-t0,1),flush=True)
