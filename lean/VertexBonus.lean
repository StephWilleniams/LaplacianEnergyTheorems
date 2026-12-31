/- `tr(I - A)^+ ≥ (3/2) n - α(G)`, and LE(G) ≥ 2 τ(G) for regular graphs. -/
import Union
import KumarPragada

open Matrix Finset

universe u

namespace LapEnergy

theorem bonus_core (k : ℕ) : ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = k → ∀ M N : Matrix V V ℝ, Pair G (fun _ => 1) M N →
      ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ 3 / 2 * (Fintype.card V : ℝ) - I.card ≤ M.trace := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro V _ _ G _ hk M N h
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨∅, by simp, by simp [Matrix.trace]⟩
  obtain ⟨v, -, hv⟩ := Finset.exists_min_image (univ : Finset V) (fun u => N u u) univ_nonempty
  have Mu : ∀ u, M u u = 1 + N u u := fun u => by have := h.diag u; linarith
  have N0 := h.N0 v
  have D0 : 0 < M v v := by rw [Mu]; linarith
  have hD : max (M v v) (N v v) = M v v := max_eq_left (by rw [Mu]; linarith)
  obtain ⟨M', N', h', ht⟩ := h.del_nbhd (v := v) (by rw [hD]; exact D0)
  rw [hD] at ht
  have hcard : (Fintype.card V : ℝ) = 1 + G.degree v + (far G v).card := by
    have := split_sum G v (fun _ => (1:ℝ)); simpa using this
  obtain ⟨I, hI, hb⟩ := ih _ (by rw [← hk]; exact Finset.card_lt_univ_of_notMem (x := v) (by simp [far])) _ _ (Fintype.card_coe (far G v)) M' N' h'
  obtain ⟨I', h1, h2⟩ := lift_indep (far G v) {v} (by simp) (by simp [far]) (by
    intro a ha z hz hadj
    rw [Finset.mem_singleton.1 ha] at hadj
    simp only [far, mem_filter, mem_univ, true_and] at hz
    exact hz.2 hadj) hI
  refine ⟨I', h1, ?_⟩
  rw [h2, Finset.card_singleton]; push_cast
  rw [Fintype.card_coe] at hb
  have e1 : M.trace = M v v + ∑ u ∈ G.neighborFinset v, M u u + ∑ u ∈ far G v, M u u := split_sum G v fun u => M u u
  rw [e1, hcard]
  set ξ := ∑ w ∈ far G v, M v w ^ 2
  suffices 1 / 2 + 3 / 2 * (G.degree v : ℝ) ≤ M v v + ∑ u ∈ G.neighborFinset v, M u u + ξ / M v v by linarith
  rcases Nat.eq_zero_or_pos (G.degree v) with hd | hd
  · have nb : G.neighborFinset v = ∅ := by rw [← Finset.card_eq_zero, SimpleGraph.card_neighborFinset_eq_degree, hd]
    have ξ0 : 0 ≤ ξ / M v v := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) D0.le
    rw [nb, hd, Finset.sum_empty, Mu]; push_cast
    rw [Mu] at ξ0; linarith
  have d0 : (0 : ℝ) < G.degree v := by exact_mod_cast hd
  have row := h.row v
  have R := h.RR v hd D0 D0 (by rw [Mu]; linarith) le_rfl
  have R1 : (∑ u ∈ G.neighborFinset v, M v u ^ 2) / M v v ≤ ∑ u ∈ G.neighborFinset v, N u u + 1 := by
    have e : ∑ u ∈ G.neighborFinset v, (N u u + 1 / (G.degree v : ℝ)) = ∑ u ∈ G.neighborFinset v, N u u + 1 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]; field_simp
    rw [e] at R
    refine le_trans (le_of_eq ?_) R
    field_simp; ring
  have key : 0 ≤ ∑ u ∈ G.neighborFinset v, (N u u - 1 + (1 - (1 + M v u) ^ 2) / M v v) := by
    refine Finset.sum_nonneg fun u hu => ?_
    have hu : G.Adj v u := by simpa using hu
    have m := minor h.hN v u
    rw [h.adj hu] at m
    have e : N u u - 1 + (1 - (1 + M v u) ^ 2) / M v v = ((N u u - 1) * M v v + 1 - (1 + M v u) ^ 2) / M v v := by field_simp; ring
    rw [e]
    refine div_nonneg ?_ D0.le
    rw [Mu]
    have := hv u (mem_univ u)
    linarith
  have ξe : ξ / M v v = (∑ u ∈ G.neighborFinset v, (-M v u) * (1 + M v u)) / M v v - N v v := by
    rw [row]; field_simp; ring
  have s1 : ∑ u ∈ G.neighborFinset v, M u u = G.degree v + ∑ u ∈ G.neighborFinset v, N u u := by
    simp only [Mu, Finset.sum_add_distrib, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
  have s2 : ∑ u ∈ G.neighborFinset v, (N u u - 1 + (1 - (1 + M v u) ^ 2) / M v v)
      = ∑ u ∈ G.neighborFinset v, N u u - G.degree v + 2 * ((∑ u ∈ G.neighborFinset v, (-M v u) * (1 + M v u)) / M v v)
        + (∑ u ∈ G.neighborFinset v, M v u ^ 2) / M v v := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one,
      add_assoc, Finset.sum_div, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [s2] at key
  rw [ξe, s1, Mu]
  rw [Mu] at key R1
  linarith

section
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **`tr (I - A)^+ ≥ (3/2) n - α(G)`:** the sum of `max (1 - λ_i, 0)` over the adjacency eigenvalues `λ_i`. -/
theorem sum_one_sub_ge : 3 / 2 * (Fintype.card V : ℝ) - G.indepNum ≤ ∑ i, max (1 - (adj_herm G).eigenvalues i) 0 := by
  obtain ⟨M, N, hM, hN, hMN, hX, tM, tN, -⟩ := parts (adj_herm G) 1
  have hNM : N * M = 0 := by
    have := congrArg conjTranspose hMN
    rwa [conjTranspose_mul, hM.isHermitian.eq, hN.isHermitian.eq, conjTranspose_zero] at this
  obtain ⟨I, hI, h⟩ := bonus_core _ V G rfl N M ⟨hN, hM, hNM, by rw [← neg_sub M N, hX]; ext a b; by_cases h : a = b <;> simp [h]⟩
  have hα : (I.card : ℝ) ≤ G.indepNum := by exact_mod_cast hI.card_le_indepNum
  rw [tN] at h; linarith

/-- **Equivalent form:** `∑ max (λ_i - 1, 0) ≥ n/2 - α(G)`. -/
theorem sum_sub_one_ge : (Fintype.card V : ℝ) / 2 - G.indepNum ≤ ∑ i, max ((adj_herm G).eigenvalues i - 1) 0 := by
  have h := sum_one_sub_ge G
  have t : ∑ i, (adj_herm G).eigenvalues i = 0 := by rw [sum_eigenvalues]; simp
  have e : ∑ i, max ((adj_herm G).eigenvalues i - 1) 0 = ∑ i, max (1 - (adj_herm G).eigenvalues i) 0 + ∑ i, ((adj_herm G).eigenvalues i - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total ((adj_herm G).eigenvalues i) 1 with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  rw [e, Finset.sum_sub_distrib, t]; simp; linarith

/-- For a regular graph the Laplacian energy is the energy of the adjacency matrix. -/
theorem lapEnergy_regular {k : ℕ} (hG : G.IsRegularOfDegree k) : lapEnergy G = ∑ i, |(adj_herm G).eigenvalues i| := by
  rcases isEmpty_or_nonempty V with hV | hV
  · unfold lapEnergy; simp
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hm : 2 * (G.edgeFinset.card : ℝ) / Fintype.card V = k := by
    rw [two_card_edges, Finset.sum_congr rfl fun u _ => by rw [hG u]]; simp
  rw [lapEnergy_eq_tn, hm, ← tn_eq, ← tn_neg (lapS_herm G _)]
  congr 1
  ext a b; rw [Matrix.neg_apply, lapS_apply, hG]; simp

/-- **LE(G) ≥ 2 τ(G) for every regular graph.** -/
theorem lapEnergy_ge_two_tau_of_regular {k : ℕ} (hG : G.IsRegularOfDegree k) : 2 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  rw [lapEnergy_regular G hG]; exact energy_ge_two_tau G
end
end LapEnergy
#print axioms LapEnergy.sum_one_sub_ge
#print axioms LapEnergy.sum_sub_one_ge
#print axioms LapEnergy.lapEnergy_ge_two_tau_of_regular
