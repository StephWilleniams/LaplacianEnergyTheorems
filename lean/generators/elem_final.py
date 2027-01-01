"""writes SmallDegree.lean from the slices. usage: elem_final.py CERTDIR LO:HI [LO:HI ...]; the first range is joined with mean degree <= 4.77 (Bounded.lean)"""
import sys,os
from fractions import Fraction as Q
D=sys.argv[1];sl=sorted((tuple(Q(x) for x in f[2:-4].split('_')),f[2:-4]) for f in os.listdir(D) if f.endswith('.txt'))
mod=lambda n:'S'+'__'.join(t.replace('.','_') for t in n.split('_'))
imp=[];th=[];cases=[];rg=[]
for r in sys.argv[2:]:
    a,b=r.split(':');lo,hi=Q(a),Q(b);first=not rg
    cur=Q('4.77') if first else lo;ch=[]
    while cur<hi:
        c=[(x,n) for x,n in sl if x[0]<=cur<x[1]];assert c,(r,cur);x,n=max(c);ch.append((x,n));cur=x[1]
    assert cur>=hi,(r,cur);imp+=[mod(n) for _,n in ch];rg.append((a,b))
    nm='lapEnergy_ge_meanDegree_le_'+b.replace('.','_') if first else f'lapEnergy_ge_meanDegree_'+a.replace('.','_')+'__'+b.replace('.','_')
    o=(f'/-- **LE(G) ≥ (8/5) τ(G) if the mean degree `2m/|V|` is at most {b}.** -/\n' if first else f'/-- **LE(G) ≥ (8/5) τ(G) if the mean degree `2m/|V|` lies in `[{a}, {b}]`.** -/\n')
    o+=f'theorem {nm} '+('' if first else f'(h0 : {a} ≤ 2 * (G.edgeFinset.card : ℝ) / Fintype.card V) ')+f'(h : 2 * (G.edgeFinset.card : ℝ) / Fintype.card V ≤ {b}) :\n    8 / 5 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by\n'
    if first: o+='  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) 4.77 with h0 | h0\n  · exact lapEnergy_ge_meanDegree_4 G h0\n'
    for k,(x,n) in enumerate(ch):
        m=mod(n);pr=f'El.lapEnergy_of_good El.{m}.good G (by constructor <;> norm_num [El.{m}.s] at h0 h ⊢ <;> linarith)'
        if k<len(ch)-1: o+=f'  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) ({x[1]}) with h1 | h0\n  · exact El.lapEnergy_of_good El.{m}.good G (by constructor <;> norm_num [El.{m}.s] at h0 h1 ⊢ <;> linarith)\n'
        else: o+=f'  exact {pr}\n'
    th.append('set_option maxHeartbeats 2000000 in\n'+o+'\n');cases.append((nm,first,a,b))
hyp=' ∨\n      '.join((f'c ≤ {b}' if f else f'({a} ≤ c ∧ c ≤ {b})') for _,f,a,b in cases)
o='''/-
LE(G) ≥ (8/5) τ(G) for small mean degree, by an elementary induction with a penalty for lost edges. Every file `Elem.S<lo>__<hi>` contains an accepted
certificate for the mean degrees in the slice [lo, hi]; `El.lapEnergy_of_good` (ElInd.lean) turns it into the inequality. Mean degree ≤ 4.77: Bounded.lean.
Written by generators/elem_final.py.
-/
import ElInd
import Bounded
'''+''.join(f'import Elem.{m}\n' for m in imp)+'''
universe u
namespace LapEnergy
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

'''+''.join(th)+f'''/-- **All ranges together.** Let `c = 2m/|V|` be the mean degree of `G`. If `c` lies in one of the ranges of the hypothesis, then
`LE(G) ≥ (8/5) τ(G)`. `lapEnergy G` is the sum of `|μ_i - c|` over the eigenvalues `μ_i` of Mathlib's Laplacian matrix, and `τ(G) = |V| - α(G)`. -/
theorem lapEnergy_ge_small_meanDegree {{c : ℝ}} (hc : c = 2 * (G.edgeFinset.card : ℝ) / Fintype.card V)
    (h : {hyp}) :
    8 / 5 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  subst hc
  rcases h with {' | '.join('h' if f else '⟨h0, h⟩' for _,f,_,_ in cases)}
'''+''.join(f'  · exact {nm} G '+('h' if f else 'h0 h')+'\n' for nm,f,_,_ in cases)+'end LapEnergy\n'+''.join(f'#print axioms LapEnergy.{nm}\n' for nm,*_ in cases)+'#print axioms LapEnergy.lapEnergy_ge_small_meanDegree\n'
open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),'SmallDegree.lean'),'w').write(o);print(len(imp),'slices')
