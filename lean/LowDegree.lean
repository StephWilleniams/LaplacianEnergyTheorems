/- `LE(G) ≥ (4 - 2c) τ(G)` for average degree `c ≤ 2`, by the projection away from the constant vectors on each component. -/
import ClsTools
import Examples1

open Matrix Finset

universe u

namespace LapEnergy
section low
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- a connected component with `k` vertices has at least `k - 1` edges -/
lemma E2_component [DecidableEq G.ConnectedComponent] (K : G.ConnectedComponent) :
    2 * (((Finset.univ.filter fun v => G.connectedComponentMk v = K).card : ℝ) - 1) ≤ E2 G (Finset.univ.filter fun v => G.connectedComponentMk v = K) := by
  classical
  set S := Finset.univ.filter fun v => G.connectedComponentMk v = K with hS
  have mem : ∀ v, v ∈ S ↔ v ∈ K.supp := fun v => by simp [hS, SimpleGraph.ConnectedComponent.mem_supp_iff]
  let H := G.induce (S : Set V)
  have hc : H.Connected := by
    have e : (S : Set V) = K.supp := by ext v; simpa using mem v
    have h := K.connected_toSimpleGraph
    show (G.induce (S : Set V)).Connected
    rw [e]; exact h
  have h1 := hc.card_vert_le_card_edgeSet_add_one
  have h2 : Nat.card (S : Set V) = S.card := by simp
  have h3 : Nat.card H.edgeSet = H.edgeFinset.card := by rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  have h4 : E2 G S = 2 * (H.edgeFinset.card : ℝ) := by
    have := H.sum_degrees_eq_twice_card_edges
    have h5 : (∑ v, (H.degree v : ℝ)) = 2 * (H.edgeFinset.card : ℝ) := by exact_mod_cast this
    rw [← h5]; unfold E2
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [LS.deg_eq H u, ← Finset.sum_coe_sort S]
    rfl
  rw [h2, h3] at h1
  have : (S.card : ℝ) ≤ H.edgeFinset.card + 1 := by exact_mod_cast h1
  rw [h4]; linarith

lemma Wset_low [DecidableEq G.ConnectedComponent] (c : ℝ) (K : G.ConnectedComponent) :
    Wset G (2 - c) 0 c (Finset.univ.filter fun v => G.connectedComponentMk v = K) := by
  classical
  have hE := E2_component K
  set S := Finset.univ.filter fun v => G.connectedComponentMk v = K with hS
  obtain ⟨x, hx⟩ : S.Nonempty := by
    obtain ⟨v, hv⟩ := K.nonempty_supp
    exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩⟩
  have k0 : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.2 ⟨x, hx⟩
  let Q : Matrix V V ℝ := Matrix.of fun u v => if u ∈ S ∧ v ∈ S then (if u = v then 1 else 0) - 1 / (S.card : ℝ) else 0
  have hQ : ∀ u ∈ S, ∀ v ∈ S, Q u v = (if u = v then 1 else 0) - 1 / (S.card : ℝ) := fun u hu v hv => by simp [Q, hu, hv]
  refine ⟨{x}, by simpa using hx, by simp, Q, ⟨fun u v => ?_, ?_, fun u v hu => by simp [Q, hu]⟩, ?_⟩
  · simp only [Q, Matrix.of_apply, and_comm, eq_comm]
  · ext u v
    rw [Matrix.mul_apply]
    by_cases hu : u ∈ S
    · by_cases hv : v ∈ S
      · rw [← Finset.sum_subset (Finset.subset_univ S) fun w _ hw => by simp [Q, hw], Finset.sum_congr rfl fun w hw => by rw [hQ u hu w hw, hQ w hw v hv], hQ u hu v hv]
        simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', hu, hv, ite_true, Finset.sum_const, nsmul_eq_mul]
        field_simp; ring
      · rw [Finset.sum_eq_zero fun w _ => by simp [Q, hv]]; simp [Q, hv]
    · rw [Finset.sum_eq_zero fun w _ => by simp [Q, hu]]; simp [Q, hu]
  · have a1 : Fq G S c Q = E2 G S - c * (S.card - 1) := by
      unfold Fq E2
      congr 1
      · refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
        by_cases h : G.Adj u v
        · rw [ite_eq_left h, ite_eq_left h, hQ u hu u hu, hQ u hu v hv, ite_eq_left rfl, ite_eq_right h.ne]; ring
        · rw [ite_eq_right h, ite_eq_right h]
      · rw [Finset.sum_congr rfl fun u hu => by rw [hQ u hu u hu, ite_eq_left rfl], Finset.sum_const, nsmul_eq_mul]
        field_simp
    rw [a1, Finset.card_singleton]; push_cast; linarith

/-- **Small average degree.** `LE(G) ≥ (4 - 2c) τ(G)`, where `c` is the average degree. -/
theorem lapEnergy_ge_low (h : 2 * (G.edgeFinset.card : ℝ) / Fintype.card V ≤ 2) :
    (4 - 2 * (2 * (G.edgeFinset.card : ℝ) / Fintype.card V)) * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  classical
  have := lapEnergy_ge_of_Wset (G := G) (a := 2 - 2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (b := 0) (by linarith) (Wset.univ fun K => Wset_low _ K)
  linarith

/-- the original conjecture holds if the average degree is at most one -/
theorem lapEnergy_ge_two_tau_of_avg_le_one (h : 2 * (G.edgeFinset.card : ℝ) / Fintype.card V ≤ 1) :
    2 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  refine le_trans (mul_le_mul_of_nonneg_right (by linarith) ?_) (lapEnergy_ge_low (G := G) (by linarith))
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  have : G.indepNum ≤ Fintype.card V := hs.card_eq ▸ Finset.card_le_univ s
  have : (G.indepNum : ℝ) ≤ Fintype.card V := by exact_mod_cast this
  linarith
end low

/-- **The constant is exact.** For `t` copies of `K_2` and `s` isolated vertices the average degree `c = 2t / (2t + s)` is at most one,
and `LE(G) = (4 - 2c) τ(G)`. -/
theorem low_sharp (t s : ℕ) (ht : 0 < t) :
    ((Fintype.card ((Fin t × Fin 2) ⊕ (Fin s × Fin 1)) : ℝ) - (copies (Fin t) (⊤ : SimpleGraph (Fin 2)) ⊕g copies (Fin s) (⊤ : SimpleGraph (Fin 1))).indepNum = t) ∧
    2 * ((copies (Fin t) (⊤ : SimpleGraph (Fin 2)) ⊕g copies (Fin s) (⊤ : SimpleGraph (Fin 1))).edgeFinset.card : ℝ) / Fintype.card ((Fin t × Fin 2) ⊕ (Fin s × Fin 1)) = 2 * t / (2 * t + s) ∧
    lapEnergy (copies (Fin t) (⊤ : SimpleGraph (Fin 2)) ⊕g copies (Fin s) (⊤ : SimpleGraph (Fin 1))) = (4 - 2 * (2 * t / (2 * t + s))) * t := by
  have t0 : (0 : ℝ) < t := by exact_mod_cast ht
  have s0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have n : (Fintype.card ((Fin t × Fin 2) ⊕ (Fin s × Fin 1)) : ℝ) = 2 * t + s := by simp; ring
  have m : 2 * ((copies (Fin t) (⊤ : SimpleGraph (Fin 2)) ⊕g copies (Fin s) (⊤ : SimpleGraph (Fin 1))).edgeFinset.card : ℝ) = 2 * t := by
    rw [two_card_edges_sum, two_card_edges_copies, two_card_edges_copies, two_card_edges_top, two_card_edges_top]; simp; ring
  have c0 : (0 : ℝ) ≤ 2 * t / (2 * t + s) := by positivity
  have c1 : (2 * t / (2 * t + s) : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine ⟨?_, by rw [m, n], ?_⟩
  · rw [n, indepNum_sum, indepNum_copies, indepNum_copies, indepNum_top, indepNum_top]; push_cast; simp only [Fintype.card_fin]; ring
  · rw [lapEnergy_eq_tn, m, n, tn_lapS_sum, tn_lapS_copies, tn_lapS_copies, tn_lapS_top c0 (by simp; linarith), tn_lapS_top c0 (by simp; linarith)]
    simp only [Fintype.card_fin]
    have : (2 * t / (2 * t + s) : ℝ) * (2 * t + s) = 2 * t := by field_simp
    push_cast
    nlinarith
end LapEnergy
#print axioms LapEnergy.low_sharp
#print axioms LapEnergy.lapEnergy_ge_two_tau_of_avg_le_one
#print axioms LapEnergy.lapEnergy_ge_low
