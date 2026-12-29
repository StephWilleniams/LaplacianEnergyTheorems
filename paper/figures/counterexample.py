"""Figure 1: the 18-vertex counterexample and its Laplacian spectrum."""
import itertools, numpy as np
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
E=[(u,v) for u in range(6) for v in range(6,12)]
extra=[(4,5),(10,11)]; K6=list(itertools.combinations(range(12,18),2)); bridge=(6,12)
A=np.zeros((18,18))
for u,v in E+extra+K6+[bridge]: A[u,v]=A[v,u]=1
ev=np.linalg.eigvalsh(np.diag(A.sum(1))-A); c=A.sum()/18; LE=abs(ev-c).sum()
print("edges",int(A.sum()/2),"mean degree",c,"LE",LE,"at or above mean",(ev>c-1e-9).sum(),np.round(ev,4))
plt.rcParams.update({"font.family":"serif","font.size":9})
pos={i:(-2.5-.12*abs(i-2.5)*0,1-.4*i) for i in range(6)}
pos.update({6+i:(-.75,1-.4*k) for i,k in enumerate([2,0,1,3,4,5])})
pos.update({12+i:(1.55-.8*np.cos(2*np.pi*i/6),.2+.8*np.sin(2*np.pi*i/6)) for i in range(6)})
fig,(a,b)=plt.subplots(1,2,figsize=(6.6,2.5),gridspec_kw={"width_ratios":[1.3,1]})
def draw(es,col,lw,z,al=1):
    for u,v in es: a.plot(*zip(pos[u],pos[v]),color=col,lw=lw,zorder=z,alpha=al)
draw(E,"#7a8fa6",.6,1,.8); draw(K6,"#7a8fa6",.8,1,.9); draw(extra,"#b0305c",2,2); draw([bridge],"black",1.8,2)
a.scatter(*zip(*[pos[i] for i in range(18)]),s=30,color=["#1f5fa8"]*12+["#0f7a6c"]*6,zorder=3,edgecolor="white",lw=.6)
a.set_aspect("equal"); a.axis("off")
a.text(-1.62,-1.45,"$K_{6,6}$ plus two edges",ha="center"); a.text(1.55,-1.45,"$K_6$",ha="center")
x=np.arange(1,19); b.bar(x,ev-c,bottom=c,color=["#b0305c" if e<c-1e-9 else "#1f5fa8" for e in ev],width=.72)
b.axhline(c,color="black",lw=.8); b.text(18.6,c-.3,"average degree 6",ha="right",va="top",fontsize=8)
b.set_xlabel("eigenvalue number"); b.set_ylabel("Laplacian eigenvalue"); b.set_xticks([1,6,12,18])
b.spines[["top","right"]].set_visible(False)
fig.tight_layout(); fig.savefig("figures/counterexample.pdf"); fig.savefig("/tmp/fig.png",dpi=170)
