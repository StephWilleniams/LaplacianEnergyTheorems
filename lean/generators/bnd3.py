
"""Bounds for the coefficients: the evaluation with `bops` of Edge3.lean, in Python. Used only to choose slot widths;
a width that is too small makes the Lean check fail, it cannot make it pass wrongly."""
def side(C,full,d,P,hp,M,hm,Y,hy):
    mp=M*hp;pm=P*hm;mu=mp+pm if C.pos else mp;nu=mp if C.pos else mp+pm;D=mu if C.pos else nu
    s=hy+7*Y;hph=hp*hy;hpY=hp*Y;f=hph+P*Y;hp2=hp*hp;hm2=hm*hm;hy2=hy*hy;pp=hp*hm
    E=f if full else d*hp;X=Y if full else 1;a=abs
    b0,b1,k,z0,z1,z2,w=[int(a(x*200)) for x in(C.b0,C.b1,C.k,C.z0,C.z1,C.z2,C.w)]
    B=b0*hp+b1*P;G=hph*(3800*hy*mu+2800*(hy+Y)*pm);sB=19*hm*s*B
    g=G if full else G+sB*(f+d*hpY);dU=f if C.cl==2 else 6*hpY if C.cl==1 else hpY;gU=G if C.cl==2 else G+sB*(f+dU)
    zt=z0*pp+z1*pm+z2*mp;w2=w*w;dy=f+hpY if full else (d-1)*hpY;DE=D*E;ph2=pp*hm;q=hp2*hm2;ppy=pp*hy2;zz=3800*D*zt*ppy;r32=hp2*pp;hh=hp2*hy2
    r={}
    r['A0']=D*(200*(E+hp*X)*g*hm+E*hy2*(560000*q+3800*zt*mu)+X*hy2*(3800*k*M*hp2*pp+19*w2*P*mu*(mu+nu)))
    r['At']=19*E*ppy*(200*k*q+w2*nu*D);r['ZE']=zz*E;r['ZX']=zz*X*hp;r['cost']=s*dy*DE*ph2;r['De']=DE*hp*ph2;r['pDe']=DE*P*ph2;r['nDe']=DE*nu*pp
    r['one']=q*hp2*hm;r['mu']=mu*r32*hm;r['nu']=nu*r32*hm;r['D']=D*r32*hm;r['Dmu']=D*mu*hp*pp;r['Dnu']=D*nu*hp*pp
    r['peel']=q*(2800*hm*hh+532*s*dU*pp+gU);r['low']=(f+[1,2,7][C.cl]*hpY)*hy*r32*hm2
    r['lf']=D*pp*(2800*hm*hh+3800*M*hh+gU);r['lv']=q*(532*s*(dU+hpY)*pp+gU);r['b0']=b0;r['b1']=b1;r['w']=w
    return r
def half(v,u,H,TT,T1,h3,z):
    z2=z*z*h3;k=H*u['cost'];return (H*u['A0']+TT*u['At']+T1*u['ZE']+3800*v['b0']*k)*v['De']+(z2*u['ZX']+3800*v['b1']*k)*v['pDe']+z2*u['ZE']*v['nDe']
def F(Cu,Cv,u,v,T,ht,hy,d,he,zu,zv,Y):
    T2=T*T;r=ht+T;ht2=ht*ht;h3=ht2*ht;hy2=hy*hy;H=4096*h3;tr=T*r*ht;TT=4096*tr;T1=128*T*ht2
    main=half(v,u,H,TT,T1*zu,h3,zu)+half(u,v,H,TT,T1*zv,h3,zv)+155648*u['w']*v['w']*T2*T*hy2*u['De']*v['De'];R=r*r;cc=lambda a,b:(a*T2+b*R)*ht;q=200*d*he*h3
    r1=q*(Y[4]*u['peel']+3800*Y[6]*u['low'])+3800*d*he*hy2*200*cc(Y[0],Y[1])*u['one']
    if Cu.cl==0: r1+=q*Y[9]*u['lf']+760000*d*he*hy2*((Y[8]+Y[9])*tr*u['one']+Y[8]*h3*(u['Dnu'] if Cu.pos else u['Dmu']))
    qy=3800*q*hy2;q2=760000*d*he*hy2*cc(Y[2],Y[3]);v1=q*(Y[5]*v['peel']+3800*Y[7]*v['low'])
    r2=qy*(Y[0]*u['mu']*v['mu']+Y[1]*u['nu']*v['nu']);r3=qy*(Y[2]*u['Dmu']*v['Dmu']+Y[3]*u['Dnu']*v['Dnu'])+q2*u['D']*v['D'];rest=r1*v['one']+v1*u['one']+r2+r3
    if Cu.cl==0: rest+=q*Y[9]*u['D']*v['lv']
    return main+rest
def bound(Cu,Cv,ou,ov,bx,zu,zv,Y):
    """bx in the order y t m_u p_u m_v p_v, entries (l,u,d)"""
    n=[abs(l)+abs(u) for l,u,d in bx];h=[2*d for l,u,d in bx];(fu,du),(fv,dv)=ou,ov
    u=side(Cu,fu,du,n[3],h[3],n[2],h[2],n[0],h[0]);v=side(Cv,fv,dv,n[5],h[5],n[4],h[4],n[0],h[0])
    return F(Cu,Cv,u,v,n[1],h[1],h[0],(1 if fu else du)*(1 if fv else dv),h[0]**(fu+fv),zu,zv,Y)
