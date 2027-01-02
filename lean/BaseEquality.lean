/- Equality in Lemma B (BaseLemma2.lean) for disjoint edges with weights `p = 1`. -/
import BaseLemma2

open Matrix Finset

universe u

namespace LapEnergy

/-- **Equality in Lemma B.** Let `G` be a disjoint union of edges (every vertex has degree 1), and let `p = 1`. Then the two sides of `lemmaB` are equal:
with `μ_i` the eigenvalues of `1 - A(G)`, `n - α(G) = n/6 + (1/3) ∑ max(μ_i, 0) + 2 ∑ max(-μ_i, 0)`; both sides are `n/2`. -/
theorem lemmaB_eq {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (h1 : ∀ v, G.degree v = 1)
    (hH : (diagonal (fun _ => (1 : ℝ)) - G.adjMatrix ℝ).IsHermitian) :
    (Fintype.card V : ℝ) - G.indepNum
      = Fintype.card V / 6 + 1 / 3 * ∑ i, max (hH.eigenvalues i) 0 + 2 * ∑ i, max (-hH.eigenvalues i) 0 ∧
    (Fintype.card V : ℝ) - G.indepNum = Fintype.card V / 2 := by
  have L : diagonal (fun _ => (1 : ℝ)) - G.adjMatrix ℝ = G.lapMatrix ℝ := by
    ext a b; by_cases hab : a = b <;> simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hab, h1]
  have P : (diagonal (fun _ => (1 : ℝ)) - G.adjMatrix ℝ).PosSemidef := L ▸ G.posSemidef_lapMatrix ℝ
  have nn : ∀ i, 0 ≤ hH.eigenvalues i := P.eigenvalues_nonneg
  have s1 : ∑ i, max (hH.eigenvalues i) 0 = Fintype.card V := by
    have t := hH.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at t
    rw [Finset.sum_congr rfl fun i _ => max_eq_left (nn i), ← t]; simp [Matrix.trace_sub]
  have s2 : ∑ i, max (-hH.eigenvalues i) 0 = 0 :=
    Finset.sum_eq_zero fun i _ => max_eq_right (by linarith [nn i])
  have lb := lemmaB G (fun _ => 1) hH
  -- an independent set contains at most half of the vertices
  have ub : 2 * G.indepNum ≤ Fintype.card V := by
    obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
    have ex : ∀ v, ∃ w, G.Adj v w := fun v => (G.degree_pos_iff_exists_adj v).1 (by rw [h1]; exact one_pos)
    choose f hf using ex
    have inj : Set.InjOn f I := by
      intro a _ b _ hab
      obtain ⟨y, -, hy⟩ := G.degree_eq_one_iff_existsUnique_adj.1 (h1 (f a))
      rw [hy a (hf a).symm, hy b (hab ▸ (hf b).symm)]
    have dis : Disjoint I (I.image f) := by
      rw [Finset.disjoint_left]; intro v hv hv'
      obtain ⟨w, hw, e⟩ := Finset.mem_image.1 hv'
      have hadj : G.Adj w v := e ▸ hf w
      exact hI.isIndepSet hw hv hadj.ne hadj
    have := Finset.card_le_univ (I ∪ I.image f)
    rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injOn inj, hI.card_eq] at this
    omega
  have ub' : 2 * (G.indepNum : ℝ) ≤ Fintype.card V := by exact_mod_cast ub
  rw [s1, s2] at lb ⊢
  constructor <;> linarith
end LapEnergy
#print axioms LapEnergy.lemmaB_eq
