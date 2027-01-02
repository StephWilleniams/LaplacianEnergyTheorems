/- LE(G) ≥ 4n/(3n-2) τ(G) for graphs whose mean degree is at most a constant c(n) slightly below n + 1, for n = 4, ..., 13. -/
import BdInd
import BdCert4
import BdCert5
import BdCert6
import BdCert7
import BdCert8
import BdCert9
import BdCert10
import BdCert11
import BdCert12
import BdCert13

universe u
namespace LapEnergy
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **LE(G) ≥ (8 / 5) τ(G) if the mean degree `2m/|V|` is at most 4.77.** `lapEnergy G` is the sum of `|μ_i - 2m/|V||` over the eigenvalues
`μ_i` of Mathlib's Laplacian matrix, `τ(G) = |V| - α(G)`, and `G.indepNum = α(G)`. -/
theorem lapEnergy_ge_meanDegree_4 (h : 2 * (G.edgeFinset.card : ℝ) / Fintype.card V ≤ 4.77) :
    8 / 5 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  have := Bdg.lapEnergy_of_good Bdg.C4.good G (h.trans (by norm_num [Bdg.C4.s]))
  have e : (4 * (Bdg.C4.s.n : ℝ) / (3 * Bdg.C4.s.n - 2)) = 8 / 5 := by norm_num [Bdg.C4.s]
  rwa [e] at this

/-- **LE(G) ≥ (20 / 13) τ(G) if the mean degree `2m/|V|` is at most 5.86.** `lapEnergy G` is the sum of `|μ_i - 2m/|V||` over the eigenvalues
`μ_i` of Mathlib's Laplacian matrix, `τ(G) = |V| - α(G)`, and `G.indepNum = α(G)`. -/
theorem lapEnergy_ge_meanDegree_5 (h : 2 * (G.edgeFinset.card : ℝ) / Fintype.card V ≤ 5.86) :
    20 / 13 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  have := Bdg.lapEnergy_of_good Bdg.C5.good G (h.trans (by norm_num [Bdg.C5.s]))
  have e : (4 * (Bdg.C5.s.n : ℝ) / (3 * Bdg.C5.s.n - 2)) = 20 / 13 := by norm_num [Bdg.C5.s]
  rwa [e] at this

/-- **LE(G) ≥ (3 / 2) τ(G) if the mean degree `2m/|V|` is at most 6.9.** `lapEnergy G` is the sum of `|μ_i - 2m/|V||` over the eigenvalues
`μ_i` of Mathlib's Laplacian matrix, `τ(G) = |V| - α(G)`, and `G.indepNum = α(G)`. -/
theorem lapEnergy_ge_meanDegree_6 (h : 2 * (G.edgeFinset.card : ℝ) / Fintype.card V ≤ 6.9) :
    3 / 2 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  have := Bdg.lapEnergy_of_good Bdg.C6.good G (h.trans (by norm_num [Bdg.C6.s]))
  have e : (4 * (Bdg.C6.s.n : ℝ) / (3 * Bdg.C6.s.n - 2)) = 3 / 2 := by norm_num [Bdg.C6.s]
  rwa [e] at this

/-- **LE(G) ≥ (28 / 19) τ(G) if the mean degree `2m/|V|` is at most 7.93.** `lapEnergy G` is the sum of `|μ_i - 2m/|V||` over the eigenvalues
`μ_i` of Mathlib's Laplacian matrix, `τ(G) = |V| - α(G)`, and `G.indepNum = α(G)`. -/
theorem lapEnergy_ge_meanDegree_7 (h : 2 * (G.edgeFinset.card : ℝ) / Fintype.card V ≤ 7.93) :
    28 / 19 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  have := Bdg.lapEnergy_of_good Bdg.C7.good G (h.trans (by norm_num [Bdg.C7.s]))
  have e : (4 * (Bdg.C7.s.n : ℝ) / (3 * Bdg.C7.s.n - 2)) = 28 / 19 := by norm_num [Bdg.C7.s]
  rwa [e] at this

/-- **LE(G) ≥ (16 / 11) τ(G) if the mean degree `2m/|V|` is at most 8.95.** `lapEnergy G` is the sum of `|μ_i - 2m/|V||` over the eigenvalues
`μ_i` of Mathlib's Laplacian matrix, `τ(G) = |V| - α(G)`, and `G.indepNum = α(G)`. -/
theorem lapEnergy_ge_meanDegree_8 (h : 2 * (G.edgeFinset.card : ℝ) / Fintype.card V ≤ 8.95) :
    16 / 11 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  have := Bdg.lapEnergy_of_good Bdg.C8.good G (h.trans (by norm_num [Bdg.C8.s]))
  have e : (4 * (Bdg.C8.s.n : ℝ) / (3 * Bdg.C8.s.n - 2)) = 16 / 11 := by norm_num [Bdg.C8.s]
  rwa [e] at this

/-- **LE(G) ≥ (36 / 25) τ(G) if the mean degree `2m/|V|` is at most 9.96.** `lapEnergy G` is the sum of `|μ_i - 2m/|V||` over the eigenvalues
`μ_i` of Mathlib's Laplacian matrix, `τ(G) = |V| - α(G)`, and `G.indepNum = α(G)`. -/
theorem lapEnergy_ge_meanDegree_9 (h : 2 * (G.edgeFinset.card : ℝ) / Fintype.card V ≤ 9.96) :
    36 / 25 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  have := Bdg.lapEnergy_of_good Bdg.C9.good G (h.trans (by norm_num [Bdg.C9.s]))
  have e : (4 * (Bdg.C9.s.n : ℝ) / (3 * Bdg.C9.s.n - 2)) = 36 / 25 := by norm_num [Bdg.C9.s]
  rwa [e] at this

/-- **LE(G) ≥ (10 / 7) τ(G) if the mean degree `2m/|V|` is at most 10.97.** `lapEnergy G` is the sum of `|μ_i - 2m/|V||` over the eigenvalues
`μ_i` of Mathlib's Laplacian matrix, `τ(G) = |V| - α(G)`, and `G.indepNum = α(G)`. -/
theorem lapEnergy_ge_meanDegree_10 (h : 2 * (G.edgeFinset.card : ℝ) / Fintype.card V ≤ 10.97) :
    10 / 7 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  have := Bdg.lapEnergy_of_good Bdg.C10.good G (h.trans (by norm_num [Bdg.C10.s]))
  have e : (4 * (Bdg.C10.s.n : ℝ) / (3 * Bdg.C10.s.n - 2)) = 10 / 7 := by norm_num [Bdg.C10.s]
  rwa [e] at this

/-- **LE(G) ≥ (44 / 31) τ(G) if the mean degree `2m/|V|` is at most 11.97.** `lapEnergy G` is the sum of `|μ_i - 2m/|V||` over the eigenvalues
`μ_i` of Mathlib's Laplacian matrix, `τ(G) = |V| - α(G)`, and `G.indepNum = α(G)`. -/
theorem lapEnergy_ge_meanDegree_11 (h : 2 * (G.edgeFinset.card : ℝ) / Fintype.card V ≤ 11.97) :
    44 / 31 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  have := Bdg.lapEnergy_of_good Bdg.C11.good G (h.trans (by norm_num [Bdg.C11.s]))
  have e : (4 * (Bdg.C11.s.n : ℝ) / (3 * Bdg.C11.s.n - 2)) = 44 / 31 := by norm_num [Bdg.C11.s]
  rwa [e] at this

/-- **LE(G) ≥ (24 / 17) τ(G) if the mean degree `2m/|V|` is at most 12.98.** `lapEnergy G` is the sum of `|μ_i - 2m/|V||` over the eigenvalues
`μ_i` of Mathlib's Laplacian matrix, `τ(G) = |V| - α(G)`, and `G.indepNum = α(G)`. -/
theorem lapEnergy_ge_meanDegree_12 (h : 2 * (G.edgeFinset.card : ℝ) / Fintype.card V ≤ 12.98) :
    24 / 17 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  have := Bdg.lapEnergy_of_good Bdg.C12.good G (h.trans (by norm_num [Bdg.C12.s]))
  have e : (4 * (Bdg.C12.s.n : ℝ) / (3 * Bdg.C12.s.n - 2)) = 24 / 17 := by norm_num [Bdg.C12.s]
  rwa [e] at this

/-- **LE(G) ≥ (52 / 37) τ(G) if the mean degree `2m/|V|` is at most 13.98.** `lapEnergy G` is the sum of `|μ_i - 2m/|V||` over the eigenvalues
`μ_i` of Mathlib's Laplacian matrix, `τ(G) = |V| - α(G)`, and `G.indepNum = α(G)`. -/
theorem lapEnergy_ge_meanDegree_13 (h : 2 * (G.edgeFinset.card : ℝ) / Fintype.card V ≤ 13.98) :
    52 / 37 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  have := Bdg.lapEnergy_of_good Bdg.C13.good G (h.trans (by norm_num [Bdg.C13.s]))
  have e : (4 * (Bdg.C13.s.n : ℝ) / (3 * Bdg.C13.s.n - 2)) = 52 / 37 := by norm_num [Bdg.C13.s]
  rwa [e] at this

end LapEnergy
#print axioms LapEnergy.lapEnergy_ge_meanDegree_4
#print axioms LapEnergy.lapEnergy_ge_meanDegree_5
#print axioms LapEnergy.lapEnergy_ge_meanDegree_6
#print axioms LapEnergy.lapEnergy_ge_meanDegree_7
#print axioms LapEnergy.lapEnergy_ge_meanDegree_8
#print axioms LapEnergy.lapEnergy_ge_meanDegree_9
#print axioms LapEnergy.lapEnergy_ge_meanDegree_10
#print axioms LapEnergy.lapEnergy_ge_meanDegree_11
#print axioms LapEnergy.lapEnergy_ge_meanDegree_12
#print axioms LapEnergy.lapEnergy_ge_meanDegree_13
