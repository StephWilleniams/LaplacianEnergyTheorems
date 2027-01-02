/- LE(G) ≥ (28/19) τ(G) for every finite graph. -/
import RootsAll

open Finset Matrix

universe u

namespace LapEnergy

/-- **LE(G) ≥ (28/19) τ(G) for every finite simple graph `G`**, `τ(G) = n - α(G)` the vertex cover number.
`lapEnergy G` is the sum of `|μ_i - 2m/n|` over the eigenvalues `μ_i` of Mathlib's Laplacian matrix `G.lapMatrix ℝ`
(`m` edges, `n` vertices), and `G.indepNum` is the independence number `α(G)`. There is no condition on `G`. -/
theorem lapEnergy_ge_universal {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    28 / 19 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  set c : ℝ := 2 * (G.edgeFinset.card : ℝ) / Fintype.card V with hc
  obtain ⟨M, N, hM, hN, hMN, hX, tM, tN, -⟩ := parts (G.isHermitian_lapMatrix ℝ) c
  have hX2 : M - N = diagonal (fun u => (G.degree u : ℝ) - c) - G.adjMatrix ℝ := by
    rw [hX]; ext a b
    by_cases h : a = b <;> simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, h]
  -- the parameter y = 1 / max(c, 7)
  set C : ℝ := max c 7 with hC
  have C7 : 7 ≤ C := le_max_right _ _
  have Cc : c ≤ C := le_max_left _ _
  have C0 : 0 < C := by linarith
  have hy : 0 < 1 / C := by positivity
  have hy' : 1 / C ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) C7
  have hcy : c * (1 / C) ≤ 1 := by rw [mul_one_div, div_le_one C0]; exact Cc
  obtain ⟨I, hI, h⟩ := Edge3.univS Edge3.allOk hy hy' _ V G _ rfl (fun v => by linarith) M N ⟨hM, hN, hMN, hX2⟩
  -- the penalty vanishes
  have pen0 : (1 - 7 * (1 / C)) * ∑ u, Edge3.pn G (fun u => (G.degree u : ℝ) - c) (1 / C) u = 0 := by
    rcases le_total c 7 with h7 | h7
    · have : C = 7 := max_eq_right h7
      rw [this]; norm_num
    · have : C = c := max_eq_left h7
      have e : ∀ u, Edge3.pn G (fun u => (G.degree u : ℝ) - c) (1 / C) u = 0 := by
        intro u
        have h1 : c * (1 / C) = 1 := by rw [this]; exact mul_one_div_cancel (by linarith)
        unfold Edge3.pn
        have : 1 + ((G.degree u : ℝ) - c) * (1 / C) - G.degree u * (1 / C) = 0 := by linarith
        rw [this, mul_zero]
      rw [Finset.sum_eq_zero fun u _ => e u, mul_zero]
  have hα : (I.card : ℝ) ≤ G.indepNum := by exact_mod_cast hI.card_le_indepNum
  have htr : M.trace - N.trace = 0 := by
    rw [← Matrix.trace_sub, hX2, Matrix.trace_sub, Matrix.trace_diagonal, sum_shift G]; simp
  rw [pen0, sum_shift G] at h
  have : lapEnergy G = M.trace + N.trace := by
    rw [tM, tN, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => abs_split _ _
  rw [this]; linarith

end LapEnergy
#print axioms LapEnergy.lapEnergy_ge_universal
