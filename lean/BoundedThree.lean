/- LE(G) ≥ (12/7) τ(G) for graphs of mean degree at most 3.59 (the case n = 3 of the table; the cases n = 4, ..., 13 are in Bounded.lean). -/
import BdsInd
import BdsCert3

universe u
namespace LapEnergy
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **LE(G) ≥ (12/7) τ(G) if the mean degree `2m/|V|` is at most 3.59.** `lapEnergy G` is the sum of `|μ_i - 2m/|V||` over the eigenvalues
`μ_i` of Mathlib's Laplacian matrix, `τ(G) = |V| - α(G)`, and `G.indepNum = α(G)`. -/
theorem lapEnergy_ge_meanDegree_3 (h : 2 * (G.edgeFinset.card : ℝ) / Fintype.card V ≤ 3.59) :
    12 / 7 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  have := Bds.lapEnergy_of_good Bds.C3.good G (h.trans (by norm_num [Bds.C3.r]))
  have e : (4 * (Bds.C3.r.s.n : ℝ) / (3 * Bds.C3.r.s.n - 2)) = 12 / 7 := by norm_num [Bds.C3.r]
  rwa [e] at this

end LapEnergy
#print axioms LapEnergy.lapEnergy_ge_meanDegree_3
