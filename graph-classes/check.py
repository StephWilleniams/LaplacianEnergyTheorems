#!/usr/bin/env python3
"""Exact checker (fractions reduced to integers) for section 7 certificates; written from the text of PROOF_S2.md, shares no code with genT.cpp.
usage: chkT.py mult tree c [skip/mod]     c = rational bound on the mean degree, or 'inf' (no restriction p >= d-c)"""
import sys
from fractions import Fraction as Q
from itertools import product
def load(fn):
    T=iter(open(fn).read().split()); r=lambda:Q(next(T)); h=[r() for _ in range(6)]; C=[]
    for _ in range(int(next(T))):
        ds=[int(next(T)) for _ in range(int(next(T)))]; C.append((ds,[r() for _ in range(4)],[r() for _ in range(16)]))
    assert next(T,None) is None
    return h,C
def side(C,b,p,m):
    P,g=C[1],C[2]; mu,nu=(m+p,m) if P[0]>=0 else (m,m-p)
    return dict(p=p,m=m,mu=mu,nu=nu,D=max(mu,nu),G=mu-b*p,k=g[0]+g[1]*p,l=g[2]+g[3]*p+g[4]*m,q=g[5]+g[6]*p+g[7]*m,r=g[8]+g[9]*p,s=g[10],L=g[11],M=g[12],Y=g[13],Z=g[14],w=g[15])
def half(h,neg,u,v,d,t,th,y,z):
    """polynomial in t [c0,c1,c2] of the lower bound of D_u D_v e(u;v)"""
    a,b,PM,PN=h[:4]; x=Q(1,d) if d else Q(0); DD=u['D']*v['D']; Dv=v['D']; m=u['m']
    A=[Q(0)]*3
    def add(co,c0,c1,c2): A[0]+=co*c0;A[1]+=co*c1;A[2]+=co*c2
    add(DD,u['w']*(u['G']*x+v['G']-a)-u['k']*m*x-u['l']*(v['nu']+v['p']*x)-u['q']*(v['mu']-v['p']*x),0,0)
    add(Dv*u['k'],0,1,-1); add(Dv*u['l'],0,0,1); add(Dv*u['q'],1,-2,1)
    r,s=u['r'],u['s']
    if neg: add(-r*DD*m,v['nu']+v['p']*x,0,0); add(r*Dv*m,0,0,1); add(-r*Dv*u['p'],-s*s,2*s,0)
    else:   add(-r*DD*m,v['mu']-v['p']*x,0,0); add(r*Dv*m,1,-2,1); add(r*Dv*u['p'],2*s-s*s,-2*s,0)
    add(-DD*x,u['L']*PM+u['M']*PN+u['Y']*u['nu']+u['Z']*u['mu'],0,0)
    add(th[0]*u['L'],-DD*v['nu'],0,Dv); add(th[1]*u['M'],Dv-DD*v['mu'],-2*Dv,Dv)
    if d:
        add(th[2]*u['Y']*DD,2*y-y*y*(v['nu']+(d-1)*v['mu']),-2*y,0); add(th[3]*u['Z']*DD,-z*z*(v['mu']+(d-1)*v['nu']),2*z,0)
    return A
def main(mf,tf,cs):
    h,C=load(mf); a,b,PM,PN,tl,th_=h; c=None if cs=='inf' else Q(cs)
    assert 0<a<1 and a==2*b and PM==a/(1-b) and PN==a/b and tl<=1-PN and th_>=PM       # |1-t| < a/b, |t| < a/(1-b)
    for ds,(p0,p1,m0,m1),g in C:
        assert p0<p1 and m0<m1 and (p0>=0 or p1<=0) and g[15]>0 and all(z>=0 for z in g[11:15])
        for p in (p0,p1):
            assert 0<=g[0]+g[1]*p<=g[15] and g[8]+g[9]*p>=0
            for m in (m0,m1): assert g[2]+g[3]*p+g[4]*m>=0 and g[5]+g[6]*p+g[7]*m>=0
        if 0 in ds: assert g[13]==g[14]==0 and len(ds)==2 and max(ds)>0      # range [d0,infinity): affine in 1/d
    ends=[max(ds) for ds,_,_ in C if 0 in ds]
    if c is None: assert ends; top=max(ends)
    else:
        assert not ends; top=2
        while top+1-c<PM: top+=1
    for d in range(2,top+1):                       # cells tile the (p,m) region for every degree
        S=[]
        for ds,(p0,p1,m0,m1),_ in C:
            if not (d in ds or (0 in ds and d>=max(ds))): continue
            if S and S[-1][:2]==[p0,p1]: assert S[-1][2]==m0; S[-1][2]=m1
            else: assert m0==0; S.append([p0,p1,m1])
        lo=-PN if c is None else max(-PN,d-c)
        assert S[0][0]<=lo and S[-1][1]>=PM and all(x[1]==y[0] for x,y in zip(S,S[1:])) and all(s[2]>=(a-(1-b)*s[0] if s[0]>=0 else a+b*s[1]) for s in S),d
    need=[(i,d) for i in range(len(C)) for d in C[i][0]]; need={(need[u],need[v]) for u in range(len(need)) for v in range(u,len(need))}
    seen=set(); it=(l.split() for l in open(tf)); nl=0; mn=None
    for r in it:
        assert r[0]=='R'; i,d,j,e=map(int,r[1:]); key=((i,d),(j,e)); assert key in need and key not in seen; seen.add(key)
        ni,nj=C[i][1][0]<0,C[j][1][0]<0; P,R=C[i][1],C[j][1]; st=[((P[0],P[1]),(P[2],P[3]),(R[0],R[1]),(R[2],R[3]),(tl,th_))]
        while st:
            B=st.pop(); r=next(it)
            if r[0]=='S':
                k=int(r[1]); l,u=B[k]; mid=(l+u)/2; st.append(B[:k]+((mid,u),)+B[k+1:]); st.append(B[:k]+((l,mid),)+B[k+1:]); continue
            assert r[0]=='L' and len(r)==19; y=[Q(int(z),4096) for z in r[1:15]]; yz=[Q(int(z),256) for z in r[15:]]; assert min(y)>=0 and max(y[6:])<=1
            g=[(l,(l+u)/2,u) for l,u in B]; t0,t1,t2=g[4]; val=[]
            Us=[side(C[i],b,p,m) for p in g[0] for m in g[1]]; Vs=[side(C[j],b,p,m) for p in g[2] for m in g[3]]
            for u in Us:
                for v in Vs:
                    A=half(h,ni,u,v,d,None,y[6:10],yz[0],yz[1]); A2=half(h,nj,v,u,e,None,y[10:14],yz[2],yz[3]); DD=u['D']*v['D']
                    c0=A[0]+A2[0];c1=A[1]+A2[1];c2=A[2]+A2[2]; w1=y[0]+y[4]*DD; w2=y[1]+y[5]*DD
                    c0-=w1*u['mu']*v['mu']+w2*(u['nu']*v['nu']-1)+y[2]*(a-u['G'])+y[3]*(a-v['G']); c1-=2*w2; c2+=w1+w2
                    val+=[c0+c1*t0+c2*t0*t0, c0+c1*(t0+t2)/2+c2*t0*t2, c0+c1*t2+c2*t2*t2]       # Bernstein coefficients in t
            den=1
            from math import lcm
            for z in val: den=lcm(den,z.denominator)
            v=[z.numerator*(den//z.denominator)*16 for z in val]
            for s in (3,9,27,81):
                v=[z if (n//s)%3!=1 else 2*z-(v[n-s]+v[n+s])//2 for n,z in enumerate(v)]
            assert min(v)>=0,(key,B); nl+=1
    assert seen==need,len(need-seen)
    print('EXACT OK a',a,'b',b,'c',cs,'constant',2*a,'cells',len(C),'roots',len(seen),'leaves',nl)
if __name__=='__main__': main(*sys.argv[1:4])
