"""LP for certificates on a slice [cl,ch]: cells (j,d1,d2), multipliers affine in m on [m0,m1], corners d1,d2; families K,R,R'(s), kernel K_{jj'} = sum theta_{[x,y]} ; b, Del_j variables.
m-range of cell j: [0, M_j], M_j = max_c a + d2*Dmax - h0(c), Dmax bound DM (LP var constraint Del<=DM)."""
import numpy as np, highspy, time, sys
from numba import njit
from scipy.sparse import csr_matrix
@njit(cache=True)
def evt(c,mu_,mv,Ju,Jv,du,dv,xu,xv,vu,vv,Kuu,Kvv,Kuv,Du,Dv_,b,a,s,nt,xzu,xzv):
    """min over feasible t of E'; returns (value,t); 1e9 if infeasible. xu,xv: relative position in the cell"""
    pu=Ju-c;pv=Jv-c
    Mu=mu_+max(pu,0.);Nu=mu_+max(-pu,0.);DU=max(Mu,Nu);Mv=mv+max(pv,0.);Nv=mv+max(-pv,0.);DV=max(Mv,Nv)
    if DU<1e-9 or DV<1e-9: return 1e9,0.
    s1=np.sqrt(Mu*Mv);s2=np.sqrt(Nu*Nv);lo=max(-s1,1-s2);hi=min(s1,1+s2)
    if lo>hi: return 1e9,0.
    ku=vu[0]+(vu[1]-vu[0])*xu;lu=vu[2]+(vu[3]-vu[2])*xu;ru=vu[4]+(vu[5]-vu[4])*xu;zu=vu[6]+(vu[7]-vu[6])*xu
    kv=vv[0]+(vv[1]-vv[0])*xv;lv=vv[2]+(vv[3]-vv[2])*xv;rv=vv[4]+(vv[5]-vv[4])*xv;zv=vv[6]+(vv[7]-vv[6])*xv
    gu=Mu-b*pu+(Ju-du)*Du;gv=Mv-b*pv+(Jv-dv)*Dv_
    c0=(1+1/du)*gu+(1+1/dv)*gv-2*a-(du-1)*Dv_-(dv-1)*Du-ku*mu_/du-kv*mv/dv-lu*(Nv+pv/du)-lv*(Nu+pu/dv)
    c0-=Kuu*Mu*pu*(Mu+Nu)/du+Kvv*Mv*pv*(Mv+Nv)/dv+zu*Mu+zv*Mv
    c1=ku/DU+kv/DV-Kuu*Nu-Kvv*Nv;c2=lu/DU+lv/DV;c3=2*Kuv;c4=0.
    if pu<0: c0-=ru*(mu_*(Nv+pv/du)-pu/DU*s*s);c2+=ru*mu_/DU;c4+=-2*s*ru*pu/DU
    if pv<0: c0-=rv*(mv*(Nu+pu/dv)-pv/DV*s*s);c2+=rv*mv/DV;c4+=-2*s*rv*pv/DV
    d1=Nv+pv/du;d2=Nu+pu/dv
    best=1e9;bt=0.
    for rnd_ in range(2):
        if rnd_==1:
            h=(hi-lo)/(nt-1);l2=max(lo,bt-h);h2=min(hi,bt+h);n=17
        else: l2=lo;h2=hi;n=nt
        for i in range(n):
            t=l2+(h2-l2)*i/(n-1);e=c0+t*(c4+c1*(1-t)+t*(c2+c3*t))
            if t>0:
                if zu>0:
                    de=Nv+pv*xzu;z=t/de if de>t/8 else 8.;e+=zu*(2*z*t-z*z*d1)
                if zv>0:
                    de=Nu+pu*xzv;z=t/de if de>t/8 else 8.;e+=zv*(2*z*t-z*z*d2)
            if e<best: best=e;bt=t
    return best,bt
@njit(cache=True)
def scan(cs,J,D1,X0,X1,val,Kuu,Kuv,Dl,b,a,ms,nt,s,out,oc,npairs,pi,pj,XZ,keep):
    glob=1e9;nm=len(ms);P=np.zeros((keep,5));c0=cs[0];c1=cs[-1]
    for k in range(npairs):
        u=pi[k];v=pj[k]
        P[:,0]=1e9
        for ci in range(len(cs)):
            for x in range(nm):
                for y in range(nm):
                    e,t=evt(cs[ci],X0[u]+(X1[u]-X0[u])*ms[x],X0[v]+(X1[v]-X0[v])*ms[y],J[u],J[v],D1[u],D1[v],ms[x],ms[y],val[u],val[v],Kuu[u],Kuu[v],Kuv[u,v],Dl[u],Dl[v],b,a,s,nt,XZ[u],XZ[v])
                    if e<P[keep-1,0]:
                        q=keep-1
                        while q>0 and P[q-1,0]>e:
                            P[q]=P[q-1];q-=1
                        P[q,0]=e;P[q,1]=cs[ci];P[q,2]=ms[x];P[q,3]=ms[y];P[q,4]=t
        for q in range(keep):
            if P[q,0]>1e8:
                out[k,q,0]=1e9;continue
            be=P[q,0];z0=P[q,1];z1=P[q,2];z2=P[q,3];bt=P[q,4]
            if q<2:
                h=.5/nm*1.5;hc=(c1-c0)*.5
                for it in range(60):
                    imp=False
                    for d in range(6+8):
                        a0=z0;a1=z1;a2=z2
                        if d==0:a0+=hc
                        elif d==1:a0-=hc
                        elif d==2:a1+=h
                        elif d==3:a1-=h
                        elif d==4:a2+=h
                        elif d==5:a2-=h
                        elif d<10: a1+=h*(1 if d%2 else -1);a2+=h*(1 if d<8 else -1)
                        else: a1+=h*(1 if d%2 else -1)*.3;a2+=h*(1 if d<12 else -1)
                        a0=min(max(a0,c0),c1);a1=min(max(a1,0.),1.);a2=min(max(a2,0.),1.)
                        e,t=evt(a0,X0[u]+(X1[u]-X0[u])*a1,X0[v]+(X1[v]-X0[v])*a2,J[u],J[v],D1[u],D1[v],a1,a2,val[u],val[v],Kuu[u],Kuu[v],Kuv[u,v],Dl[u],Dl[v],b,a,s,nt,XZ[u],XZ[v])
                        if e<be-1e-9: be=e;z0=a0;z1=a1;z2=a2;bt=t;imp=True
                    if not imp:
                        h*=.4;hc*=.4
                        if h<1e-6: break
            out[k,q,0]=be;out[k,q,1]=z0;out[k,q,2]=X0[u]+(X1[u]-X0[u])*z1;out[k,q,3]=X0[v]+(X1[v]-X0[v])*z2;out[k,q,4]=bt
            if be<glob: glob=be
        # tip curve sqrt(mu mu')+sqrt(nu nu')=1 : minimise along it (slot keep)
        be=1e9
        for ci in range(len(cs)):
            c=cs[ci];pu=J[u]-c;pv=J[v]-c
            l0=0.;l1=1.;n=41;bx_=0.
            for rnd_ in range(3):
                bb=1e9
                for i in range(n):
                    xu=l0+(l1-l0)*i/(n-1);mu_=X0[u]+(X1[u]-X0[u])*xu
                    A1=mu_+max(pu,0.);A2=mu_+max(-pu,0.)
                    if np.sqrt(A1*(X0[v]+max(pv,0.)))+np.sqrt(A2*(X0[v]+max(-pv,0.)))>=1 or np.sqrt(A1*(X1[v]+max(pv,0.)))+np.sqrt(A2*(X1[v]+max(-pv,0.)))<1: continue
                    a_=X0[v];b_=X1[v]
                    for it in range(45):
                        h=.5*(a_+b_)
                        if np.sqrt(A1*(h+max(pv,0.)))+np.sqrt(A2*(h+max(-pv,0.)))>=1: b_=h
                        else: a_=h
                    mv=b_+1e-10;xv=(mv-X0[v])/(X1[v]-X0[v])
                    e,t=evt(c,mu_,mv,J[u],J[v],D1[u],D1[v],xu,xv,val[u],val[v],Kuu[u],Kuu[v],Kuv[u,v],Dl[u],Dl[v],b,a,s,5,XZ[u],XZ[v])
                    if e<bb: bb=e;bx_=xu
                    if e<be: be=e;out[k,keep,1]=c;out[k,keep,2]=mu_;out[k,keep,3]=mv;out[k,keep,4]=t
                if bb>1e8: break
                h=(l1-l0)/(n-1);l0=max(0.,bx_-h);l1=min(1.,bx_+h)
        out[k,keep,0]=be
        if be<glob: glob=be
    return glob
def YY(mu,t,de,dz):
    z=np.where(t>0,np.where(dz>t/8,t/np.maximum(dz,1e-12),8.),0.);return -(mu-2*z*t+z*z*de)
ZW=.35
class C:
    def __init__(s,cl,ch,classes=None,DM=.012,a=.8,sr=.5,S=True,blo=.55,bhi=.7,msplit=None,nm=9,nt=33,nc=2,cap=20.,RP=True,ex=None,kconst=False,db=None,Y=False,hand=None):
        s.hand=hand
        s.Y=Y
        s.cl,s.ch,s.a,s.sr,s.DM=cl,ch,a,sr,DM; s.blo,s.bhi=blo,bhi; s.cap=cap
        s.cs=np.linspace(cl,ch,nc); n=int(np.floor((cl+ch)/2))
        cells=[]
        for j in range(1,40):
            M=max(a+j*DM-min((((1-bb)*(j-c)) if j>c else bb*(c-j)) for bb in (blo,bhi)) for c in s.cs)
            if M<=0: continue
            cl_=classes(j) if classes else [(1,1),(2,j)]
            for d1,d2 in cl_:
                # upper-corner range : a+d2*DM ; -(j-d2)Del>=0 dropped
                M2=M-(j-d2)*DM
                sp=[0.]+(msplit(j,d1) if msplit else [])+[1.]
                for x,y in zip(sp,sp[1:]): cells.append((j,d1,d2,round(x*M2*500)/500,y*M2 if y==1. else round(y*M2*500)/500))
        s.cells=[q for q in cells if q[4]>1e-9]; s.kconst=kconst
        s.U=sorted({q[0] for q in s.cells}); s.iv=[(x,y) for i,x in enumerate(s.U) for y in s.U[i:] if x!=s.hand] if S else []
        nC=len(s.cells); s.iT=8*nC; s.iDl=s.iT+len(s.iv); s.ib=s.iDl+len(s.U); s.nv=s.ib+2
        st=[]
        for i,q in enumerate(s.cells):
            for d in sorted({q[1],q[2]},reverse=True): st.append((i,q[0],d,q[3],q[4]))
        s.st=st; ar=np.array(st,float); s.sc=ar[:,0].astype(int); s.J=ar[:,1];s.D=ar[:,2];s.X0=ar[:,3];s.X1=ar[:,4];s.XZ=np.array([ZW/s.cells[int(q)][1]+(1-ZW)/s.cells[int(q)][2] for q in ar[:,0]])
        pr=[(i,j) for i in range(len(st)) for j in range(i,len(st)) if not(s.hand and st[i][1]==s.hand and st[j][1]==s.hand)]
        s.pi=np.array([q[0] for q in pr]);s.pj=np.array([q[1] for q in pr]); s.ms=np.unique(np.r_[np.linspace(0,1,nm),[.004,.015,.035,.06]]);s.nm=nm;s.extra=[]; s.nt=nt; s.RP=RP
        s.jx=np.array([s.U.index(int(j)) for j in s.J])
    def rows(s,P):  # P: array k,c,mu,mv,t
        R=[];Cc=[];V=[];n=len(P);con=np.zeros(n);ar=np.arange(n)
        k=P[:,0].astype(int);c,t=P[:,1],P[:,4]
        def add(co,v): R.append(ar);Cc.append(co if hasattr(co,'__len__') else np.full(n,co));V.append(v)
        nuD=[]
        for u,v,m,mv in ((s.pi[k],s.pj[k],P[:,2],P[:,3]),(s.pj[k],s.pi[k],P[:,3],P[:,2])):
            p=s.J[u]-c;pv=s.J[v]-c;d=s.D[u];mu=m+np.maximum(p,0);nu=m+np.maximum(-p,0);D=np.maximum(mu,nu);nv=mv+np.maximum(-pv,0)
            f=1+1/d; con+=f*mu-s.a; add(s.ib,-f*p); add(s.iDl+s.jx[u],f*(s.J[u]-d)); add(s.iDl+s.jx[v],-(d-1))
            y=np.clip((m-s.X0[u])/(s.X1[u]-s.X0[u]),0,1); b=8*s.sc[u]
            for h,co in ((0,t*(1-t)/D-m/d),(2,-(nv+pv/d-t*t/D)),(4,np.where(p<0,-(m*(nv+pv/d)-m*t*t/D+p/D*(2*s.sr*t-s.sr**2)),0.)),(6,YY(mu,t,nv+pv/d,nv+pv*s.XZ[u]))):
                add(b+h,co*(1-y));add(b+h+1,co*y)
            for i,(x,z) in enumerate(s.iv):
                I=(s.J[u]>=x)&(s.J[u]<=z);Iv=(s.J[v]>=x)&(s.J[v]<=z)
                add(s.iT+i,-(I*(mu*p*(mu+nu)/d+nu*t*(1-t))-(I&Iv)*t**3))
        add(s.nv-1,-np.ones(n))
        M=csr_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(Cc))),shape=(n,s.nv));M.sum_duplicates();return M,-con
    def unpack(s,x):
        nC=len(s.cells);val=x[:8*nC].reshape(nC,8)[s.sc];n=len(s.st);Kuv=np.zeros((n,n))
        for i,(p,q) in enumerate(s.iv):
            I=((s.J>=p)&(s.J<=q))*1.;Kuv+=x[s.iT+i]*np.outer(I,I)
        return val.copy(),np.diag(Kuv).copy(),Kuv,x[s.iDl:s.ib][s.jx].copy(),x[s.ib]
    def oracle(s,x,keep=4,nm=None,nt=None,nc=None):
        val,Ku,Kuv,Dl,b=s.unpack(x);out=np.zeros((len(s.pi),keep+1,6));ms=np.unique(np.r_[np.linspace(0,1,nm),np.linspace(0,.35,nm//2+1)**2]) if nm else s.ms;cs=np.linspace(s.cl,s.ch,nc) if nc else s.cs
        g=scan(cs,s.J,s.D,s.X0,s.X1,val,Ku,Kuv,Dl,b,s.a,ms,nt or s.nt,s.sr,out,None,len(s.pi),s.pi,s.pj,s.XZ,keep)
        return g,out
    def solve(s,maxit=60,tol=1e-4,verbose=0,fine=True,extra=None):
        if extra is not None: s.extra=[extra]
        inf=highspy.kHighsInf;h=highspy.Highs();h.setOptionValue('output_flag',False);h.setOptionValue('threads',1)
        nC=len(s.cells);lo=np.zeros(s.nv);up=np.full(s.nv,s.cap)
        for i,q in enumerate(s.cells):
            up[8*i:8*i+2]=1.
            if q[0]>s.ch-1e-12 or q[0]>s.cl or not s.RP: up[8*i+4:8*i+6]=0
        up[[8*i+q for i in range(nC) for q in (6,7)]]=s.cap if s.Y else 0.
        up[s.iDl:s.ib]=s.DM
        if s.hand:
            for i,q in enumerate(s.cells):
                if q[0]==s.hand: lo[8*i:8*i+2]=1.;up[8*i+2:8*i+8]=0.
            up[s.iDl+s.U.index(s.hand)]=0.
        lo[s.ib]=s.blo;up[s.ib]=s.bhi;lo[-1]=-50;up[-1]=1;cost=np.zeros(s.nv);cost[-1]=-1
        cost[:8*nC]=1e-7;cost[s.iT:s.iDl]=1e-7
        h.addVars(s.nv,lo,up);h.changeColsCost(s.nv,np.arange(s.nv),cost)
        x=np.zeros(s.nv);x[s.ib]=(s.blo+s.bhi)/2;stage=0
        for it in range(maxit):
            g,out=s.oracle(x,keep=6 if it==0 else 4,nm=None if stage==0 else 2*s.nm-1,nt=None if stage==0 else 2*s.nt)
            if it and g>x[-1]-tol:
                if stage==0 and fine: stage=1;continue
                break
            k=np.repeat(np.arange(len(s.pi)),out.shape[1]);o=out.reshape(-1,6);ok=o[:,0]<(x[-1]-tol/2 if it else 1e8)
            P=np.column_stack([k[ok],o[ok][:,1:5]])
            P=np.vstack([P]+s.extra) if s.extra else P;s.ex2=getattr(s,'ex2',[])+s.extra;s.extra=[];X,l=s.rows(P);s.PP=np.vstack([s.PP,P]) if it else P;h.addRows(X.shape[0],l,np.full(X.shape[0],inf),X.nnz,X.indptr[:-1],X.indices,X.data);h.run()
            if h.getModelStatus()!=highspy.HighsModelStatus.kOptimal: return None
            x=np.array(h.getSolution().col_value)
            if verbose: print(it,round(x[-1],5),round(g,5),len(P),flush=True)
        s.x=x;s.it=it;s.g=g;s.du=np.array(h.getSolution().row_dual);return x[-1]
    def duals(s,n=12):
        o=np.argsort(-abs(s.du))[:n]
        for i in o:
            if abs(s.du[i])<1e-4: break
            k,c,mu,mv,t=s.PP[i];u=s.pi[int(k)];v=s.pj[int(k)];print('   w%.3f c%.3f u(j%d d%d m%.4f) v(j%d d%d m%.4f) t%.4f'%(abs(s.du[i]),c,s.J[u],s.D[u],mu,s.J[v],s.D[v],mv,t))
    def show(s):
        nC=len(s.cells);v=s.x[:8*nC].reshape(nC,8)
        for q,r in zip(s.cells,v): print('  cell j%d d%d..%d m[%.3f,%.3f]'%q,'K %.3f %.3f L %.3f %.3f R %.3f %.3f Y %.3f %.3f'%tuple(r))
        print('  theta',{i:round(float(z),4) for i,z in zip(s.iv,s.x[s.iT:s.iDl]) if z>1e-6},'Del',dict(zip(s.U,np.round(s.x[s.iDl:s.ib],5).tolist())),'b %.5f'%s.x[s.ib])
if __name__=='__main__':
    for cl,ch in ((4.8,4.85),(4.95,5.),(5.,5.05),(5.4,5.45),(5.8,5.85),(6.05,6.1),(6.15,6.2),(6.7,6.75),(7.15,7.2)):
        o=[]
        for nm,kw in (('S',dict()),('noS',dict(S=False)),('S d:1,2,3+',dict(classes=lambda j:[(1,1),(2,2),(3,j)] if j>2 else [(1,1),(2,2)])),('S d:1,2..j-1,j',dict(classes=lambda j:[(1,1),(2,j-1),(j,j)] if j>2 else [(1,1),(2,2)])),('S all d',dict(classes=lambda j:[(d,d) for d in range(1,j+1)])),('S one class',dict(classes=lambda j:[(1,j)]))):
            t0=time.time();L=C(cl,ch,**kw);r=L.solve();o.append('%s %.4f (%d,%.0fs)'%(nm,r if r is not None else 9,L.it,time.time()-t0))
        print(cl,ch,' | '.join(o),flush=True)
