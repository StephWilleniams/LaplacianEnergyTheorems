/- The energy of a graph with self-loops at the vertices of `S` (Gutman, Redzepovic, Furtula and Sahal, 2022) is a case of the trace-norm theorem. -/
import Union

open Matrix Finset
universe u
namespace LapEnergy
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- adjacency matrix of `G` with a loop at every vertex of `S` -/
def loopAdj (S : Finset V) : Matrix V V ℝ := G.adjMatrix ℝ + diagonal fun u => if u ∈ S then 1 else 0

/-- **Graphs with loops.** `∑ |λ_i - σ/n| ≥ (4/3) τ(G)`, where `σ` is the number of loops. -/
theorem loopEnergy_ge (S : Finset V) (h : (loopAdj G S).IsHermitian) :
    4 / 3 * ((Fintype.card V : ℝ) - G.indepNum) ≤ ∑ i, |h.eigenvalues i - (S.card : ℝ) / Fintype.card V| := by
  have e : G.adjMatrix ℝ - diagonal (fun u => (S.card : ℝ) / Fintype.card V - if u ∈ S then 1 else 0) = loopAdj G S - ((S.card : ℝ) / Fintype.card V) • (1 : Matrix V V ℝ) := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [loopAdj] <;> ring
    · simp [loopAdj, hab]
  have hH : (G.adjMatrix ℝ - diagonal (fun u => (S.card : ℝ) / Fintype.card V - if u ∈ S then 1 else 0)).IsHermitian := by
    rw [e]; exact h.sub (by simp [Matrix.IsHermitian])
  have t := traceNorm_ge G _ hH
  have z : ∑ u : V, ((S.card : ℝ) / Fintype.card V - if u ∈ S then 1 else 0) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rcases isEmpty_or_nonempty V with hV | hV
    · simp [Finset.eq_empty_of_isEmpty S]
    · have : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      simp; field_simp; simp
  rw [z, mul_zero, add_zero, ← tn_eq hH] at t
  rw [tn_shift h, ← e]; exact t
end LapEnergy
#print axioms LapEnergy.loopEnergy_ge
