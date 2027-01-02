/- Laplacian energy and vertex cover number for graphs of maximum degree at most 3 and at most 4. -/
import MdInd
import BoundedThree
import MdAa
import MdAb
import MdBa
import MdBb
import MdCa
import MdCb

universe u
namespace LapEnergy
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma mean_nonneg : 0 ≤ 2 * (G.edgeFinset.card : ℝ) / Fintype.card V := by positivity

lemma mean_le_of_degree_le {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) : 2 * (G.edgeFinset.card : ℝ) / Fintype.card V ≤ Δ := by
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
  have h1 : 2 * G.edgeFinset.card ≤ Δ * Fintype.card V := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    refine (Finset.sum_le_card_nsmul _ _ Δ fun v _ => hΔ v).trans ?_
    simp [mul_comm]
  exact_mod_cast h1

/-- **LE(G) ≥ (11/6) τ(G) if every vertex has degree at most 3.** `lapEnergy G` is the sum of `|μ_i - 2m/|V||` over the eigenvalues
`μ_i` of Mathlib's Laplacian matrix, and `τ(G) = |V| - α(G)` with `α(G) = G.indepNum`. -/
theorem lapEnergy_ge_maxDegree_three (hΔ : ∀ v, G.degree v ≤ 3) :
    11 / 6 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  have h0 := mean_nonneg G
  have h3 := mean_le_of_degree_le G hΔ
  have key : ∀ (S : Md.Cell), Md.Good S 3 → (2 * (S.a / S.Q) : ℝ) = 11 / 6 → (S.c0 / S.Cd : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) / Fintype.card V →
      2 * (G.edgeFinset.card : ℝ) / Fintype.card V ≤ S.c1 / S.Cd → 11 / 6 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
    intro S hS e h1 h2
    rw [← e]; exact Md.lapEnergy_of_good hS G hΔ h1 h2
  generalize 2 * (G.edgeFinset.card : ℝ) / Fintype.card V = c at *
  push_cast at h3
  rcases le_total c (2) with h | h
  · exact key Md.MdA.c0 Md.MdA.good0 (by norm_num [Md.MdA.c0]) (by norm_num [Md.MdA.c0]; linarith) (by norm_num [Md.MdA.c0]; linarith)
  rcases le_total c (23/10) with h | h
  · exact key Md.MdA.c1 Md.MdA.good1 (by norm_num [Md.MdA.c1]) (by norm_num [Md.MdA.c1]; linarith) (by norm_num [Md.MdA.c1]; linarith)
  rcases le_total c (12/5) with h | h
  · exact key Md.MdA.c2 Md.MdA.good2 (by norm_num [Md.MdA.c2]) (by norm_num [Md.MdA.c2]; linarith) (by norm_num [Md.MdA.c2]; linarith)
  rcases le_total c (49/20) with h | h
  · exact key Md.MdA.c3 Md.MdA.good3 (by norm_num [Md.MdA.c3]) (by norm_num [Md.MdA.c3]; linarith) (by norm_num [Md.MdA.c3]; linarith)
  rcases le_total c (5/2) with h | h
  · exact key Md.MdA.c4 Md.MdA.good4 (by norm_num [Md.MdA.c4]) (by norm_num [Md.MdA.c4]; linarith) (by norm_num [Md.MdA.c4]; linarith)
  rcases le_total c (51/20) with h | h
  · exact key Md.MdA.c5 Md.MdA.good5 (by norm_num [Md.MdA.c5]) (by norm_num [Md.MdA.c5]; linarith) (by norm_num [Md.MdA.c5]; linarith)
  rcases le_total c (13/5) with h | h
  · exact key Md.MdA.c6 Md.MdA.good6 (by norm_num [Md.MdA.c6]) (by norm_num [Md.MdA.c6]; linarith) (by norm_num [Md.MdA.c6]; linarith)
  rcases le_total c (27/10) with h | h
  · exact key Md.MdA.c7 Md.MdA.good7 (by norm_num [Md.MdA.c7]) (by norm_num [Md.MdA.c7]; linarith) (by norm_num [Md.MdA.c7]; linarith)
  exact key Md.MdA.c8 Md.MdA.good8 (by norm_num [Md.MdA.c8]) (by norm_num [Md.MdA.c8]; linarith) (by norm_num [Md.MdA.c8]; linarith)

/-- **LE(G) ≥ (7/4) τ(G) if every vertex has degree at most 4 and the mean degree `2m/|V|` is not between 2.93 and 3.05.** -/
theorem lapEnergy_ge_maxDegree_four (hΔ : ∀ v, G.degree v ≤ 4)
    (hc : 2 * (G.edgeFinset.card : ℝ) / Fintype.card V ≤ 2.93 ∨ 3.05 ≤ 2 * (G.edgeFinset.card : ℝ) / Fintype.card V) :
    7 / 4 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  have h0 := mean_nonneg G
  have h3 := mean_le_of_degree_le G hΔ
  have key : ∀ (S : Md.Cell), Md.Good S 4 → (2 * (S.a / S.Q) : ℝ) = 7 / 4 → (S.c0 / S.Cd : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) / Fintype.card V →
      2 * (G.edgeFinset.card : ℝ) / Fintype.card V ≤ S.c1 / S.Cd → 7 / 4 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
    intro S hS e h1 h2
    rw [← e]; exact Md.lapEnergy_of_good hS G hΔ h1 h2
  generalize 2 * (G.edgeFinset.card : ℝ) / Fintype.card V = c at *
  push_cast at h3
  rcases hc with hc | hc
  · rcases le_total c (2) with h | h
    · exact key Md.MdB.c0 Md.MdB.good0 (by norm_num [Md.MdB.c0]) (by norm_num [Md.MdB.c0]; linarith) (by norm_num [Md.MdB.c0]; linarith)
    rcases le_total c (23/10) with h | h
    · exact key Md.MdB.c1 Md.MdB.good1 (by norm_num [Md.MdB.c1]) (by norm_num [Md.MdB.c1]; linarith) (by norm_num [Md.MdB.c1]; linarith)
    rcases le_total c (13/5) with h | h
    · exact key Md.MdB.c2 Md.MdB.good2 (by norm_num [Md.MdB.c2]) (by norm_num [Md.MdB.c2]; linarith) (by norm_num [Md.MdB.c2]; linarith)
    rcases le_total c (14/5) with h | h
    · exact key Md.MdB.c3 Md.MdB.good3 (by norm_num [Md.MdB.c3]) (by norm_num [Md.MdB.c3]; linarith) (by norm_num [Md.MdB.c3]; linarith)
    rcases le_total c (29/10) with h | h
    · exact key Md.MdB.c4 Md.MdB.good4 (by norm_num [Md.MdB.c4]) (by norm_num [Md.MdB.c4]; linarith) (by norm_num [Md.MdB.c4]; linarith)
    exact key Md.MdB.c5 Md.MdB.good5 (by norm_num [Md.MdB.c5]) (by norm_num [Md.MdB.c5]; linarith) (by norm_num [Md.MdB.c5]; linarith)
  · rcases le_total c (31/10) with h | h
    · exact key Md.MdC.c0 Md.MdC.good0 (by norm_num [Md.MdC.c0]) (by norm_num [Md.MdC.c0]; linarith) (by norm_num [Md.MdC.c0]; linarith)
    rcases le_total c (33/10) with h | h
    · exact key Md.MdC.c1 Md.MdC.good1 (by norm_num [Md.MdC.c1]) (by norm_num [Md.MdC.c1]; linarith) (by norm_num [Md.MdC.c1]; linarith)
    rcases le_total c (7/2) with h | h
    · exact key Md.MdC.c2 Md.MdC.good2 (by norm_num [Md.MdC.c2]) (by norm_num [Md.MdC.c2]; linarith) (by norm_num [Md.MdC.c2]; linarith)
    rcases le_total c (37/10) with h | h
    · exact key Md.MdC.c3 Md.MdC.good3 (by norm_num [Md.MdC.c3]) (by norm_num [Md.MdC.c3]; linarith) (by norm_num [Md.MdC.c3]; linarith)
    exact key Md.MdC.c4 Md.MdC.good4 (by norm_num [Md.MdC.c4]) (by norm_num [Md.MdC.c4]; linarith) (by norm_num [Md.MdC.c4]; linarith)

/-- **LE(G) ≥ (12/7) τ(G) if every vertex has degree at most 4.** -/
theorem lapEnergy_ge_maxDegree_four' (hΔ : ∀ v, G.degree v ≤ 4) :
    12 / 7 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) 3.05 with h | h
  · exact lapEnergy_ge_meanDegree_3 G (h.trans (by norm_num))
  · refine le_trans ?_ (lapEnergy_ge_maxDegree_four G hΔ (Or.inr h))
    have : (G.indepNum : ℝ) ≤ Fintype.card V := by
      obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
      rw [← hI.card_eq]; exact_mod_cast Finset.card_le_univ I
    linarith
end LapEnergy
#print axioms LapEnergy.lapEnergy_ge_maxDegree_three
#print axioms LapEnergy.lapEnergy_ge_maxDegree_four
#print axioms LapEnergy.lapEnergy_ge_maxDegree_four'
