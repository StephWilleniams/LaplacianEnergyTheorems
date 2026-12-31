/- Consequences of the bounds for small average degree in terms of the number of edges (outerplanar and planar graphs). -/
import Bounded

universe u
namespace LapEnergy
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma mean_le {k : ℝ} (hk : 0 ≤ k) (h : (G.edgeFinset.card : ℝ) ≤ k * Fintype.card V) :
    2 * (G.edgeFinset.card : ℝ) / Fintype.card V ≤ 2 * k := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h0
  · rw [h0]; simp; exact hk
  · have : (0 : ℝ) < Fintype.card V := by exact_mod_cast h0
    rw [div_le_iff₀ this]; linarith

/-- **LE(G) ≥ (8/5) τ(G) for every graph with at most `2 |V|` edges.** An outerplanar graph with `n ≥ 2` vertices has at most
`2n - 3` edges (this known fact is not proved here, because Mathlib has no notion of an outerplanar graph), so the bound holds for all
outerplanar graphs. -/
theorem lapEnergy_ge_of_card_edges_le_two_mul (h : G.edgeFinset.card ≤ 2 * Fintype.card V) :
    8 / 5 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  have h' : (G.edgeFinset.card : ℝ) ≤ 2 * Fintype.card V := by exact_mod_cast h
  exact lapEnergy_ge_meanDegree_4 G ((mean_le G (by norm_num) h').trans (by norm_num))

/-- **LE(G) ≥ (3/2) τ(G) for every graph with at most `3 |V|` edges.** A planar graph with `n ≥ 3` vertices has at most `3n - 6` edges
(this known fact is not proved here, because Mathlib has no notion of a planar graph), so the bound holds for all planar graphs. -/
theorem lapEnergy_ge_of_card_edges_le_three_mul (h : G.edgeFinset.card ≤ 3 * Fintype.card V) :
    3 / 2 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  have h' : (G.edgeFinset.card : ℝ) ≤ 3 * Fintype.card V := by exact_mod_cast h
  exact lapEnergy_ge_meanDegree_6 G ((mean_le G (by norm_num) h').trans (by norm_num))
end LapEnergy
#print axioms LapEnergy.lapEnergy_ge_of_card_edges_le_two_mul
#print axioms LapEnergy.lapEnergy_ge_of_card_edges_le_three_mul
