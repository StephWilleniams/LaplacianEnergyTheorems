"""Figure 1: the 20-vertex counterexample and its Laplacian spectrum."""
import itertools, numpy as np
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
E=[(u,v) for u,v in itertools.combinations(range(12),2) if u//4!=v//4]
extra=[(2,3),(6,7),(10,11)]; K8=list(itertools.combinations(range(12,20),2)); bridge=(0,12)
A=np.zeros((20,20))
for u,v in E+extra+K8+[bridge]: A[u,v]=A[v,u]=1
ev=np.linalg.eigvalsh(np.diag(A.sum(1))-A); c=A.sum()/20; LE=abs(ev-c).sum()
print("edges",int(A.sum()/2),"mean degree",c,"LE",LE,"at or above mean",(ev>c-1e-9).sum(),np.round(ev,4))
plt.rcParams.update({"font.family":"serif","font.size":9})
pos={}
for i in range(12):
    p,j=divmod(i,4); th=np.pi+2*np.pi*(p*4+j+(p*1.0))/15+0.55*0; pos[i]=(-1.45+np.cos(th+2.9),np.sin(th+2.9))
for i in range(12,20):
    th=np.pi+2*np.pi*(i-12)/8; pos[i]=(1.5+.8*np.cos(th),.8*np.sin(th))
r=max(range(12),key=lambda i:pos[i][0]-2*abs(pos[i][1])); 
if r!=0:                      # relabel by rotation so that vertex 0 faces the bridge
    pos[0],pos[r]=pos[r],pos[0]
fig,(a,b)=plt.subplots(1,2,figsize=(6.6,2.6),gridspec_kw={"width_ratios":[1.25,1]})
def draw(es,col,lw,z,al=1):
    for u,v in es: a.plot(*zip(pos[u],pos[v]),color=col,lw=lw,zorder=z,alpha=al)
draw(E,"#7a8fa6",.5,1,.75); draw(K8,"#7a8fa6",.7,1,.8); draw(extra,"#b0305c",1.6,2); draw([bridge],"black",1.8,2)
a.scatter(*zip(*[pos[i] for i in range(20)]),s=26,color=["#1f5fa8"]*12+["#0f7a6c"]*8,zorder=3,edgecolor="white",lw=.6)
a.set_aspect("equal"); a.axis("off")
a.text(-1.45,-1.32,"$K_{4,4,4}$ plus three edges",ha="center"); a.text(1.5,-1.32,"$K_8$",ha="center")
x=np.arange(1,21); b.bar(x,ev-c,bottom=c,color=["#b0305c" if e<c-1e-9 else "#1f5fa8" for e in ev],width=.72)
b.axhline(c,color="black",lw=.8); b.text(20.6,c-.35,"average degree 8",ha="right",va="top",fontsize=8)
b.set_xlabel("eigenvalue number"); b.set_ylabel("Laplacian eigenvalue"); b.set_xticks([1,5,10,15,20])
b.spines[["top","right"]].set_visible(False)
fig.tight_layout(); fig.savefig("figures/counterexample.pdf"); fig.savefig("/tmp/fig.png",dpi=170)
