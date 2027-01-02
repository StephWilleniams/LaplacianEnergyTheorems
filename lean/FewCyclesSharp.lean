/- The constant `λ₂ = (43√5 - 15)/41` is best possible, already for graphs of maximum degree 2: unions of 5-cycles and single edges. -/
import FewCycles

open Matrix Finset Filter Topology

namespace LapEnergy

lemma c5_degree (u : Fin 5) : (SimpleGraph.cycleGraph 5).degree u = 2 := by revert u; decide

lemma tn_lapS_c5 {c : ℝ} (h1 : (5 - √5) / 2 ≤ c) (h2 : c ≤ 2) : tn (lapS (SimpleGraph.cycleGraph 5) c) = c + 2 * √5 := by
  rw [← c5_exact h1 h2]; congr 1
  ext i j; simp only [lapS_apply, Cyc.X, Matrix.of_apply, c5_degree, con5]; push_cast; rfl

lemma indepNum_c5 : (SimpleGraph.cycleGraph 5).indepNum ≤ 2 := by
  obtain ⟨I, hI⟩ := (SimpleGraph.cycleGraph 5).exists_isNIndepSet_indepNum
  rw [← hI.card_eq]
  have key : ∀ I : Finset (Fin 5), (∀ x ∈ I, ∀ y ∈ I, Cyc.con 5 true x y = false) → I.card ≤ 2 := by decide +kernel
  refine key I fun x hx y hy => ?_
  rw [← Bool.not_eq_true, ← con5]
  intro h
  exact hI.isIndepSet hx hy h.ne h

/-- the union of `x` 5-cycles and `y` edges -/
abbrev c5k2 (x y : ℕ) : SimpleGraph ((Fin x × Fin 5) ⊕ (Fin y × Fin 2)) := copies (Fin x) (SimpleGraph.cycleGraph 5) ⊕g copies (Fin y) ⊤

lemma c5k2_energy {x y : ℕ} (hx : 0 < x) (hc : (5 - √5) / 2 * (5 * x + 2 * y) ≤ 10 * x + 2 * y) :
    lapEnergy (c5k2 x y) = x * ((10 * x + 2 * y) / (5 * x + 2 * y) + 2 * √5) + y * 2 := by
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hy' : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  have P : (0 : ℝ) < 5 * x + 2 * y := by linarith
  have m : 2 * ((c5k2 x y).edgeFinset.card : ℝ) / Fintype.card ((Fin x × Fin 5) ⊕ (Fin y × Fin 2)) = (10 * x + 2 * y) / (5 * x + 2 * y) := by
    rw [two_card_edges_sum, two_card_edges_copies, two_card_edges_copies, two_card_edges_top, two_card_edges]
    have n : (Fintype.card ((Fin x × Fin 5) ⊕ (Fin y × Fin 2)) : ℝ) = 5 * x + 2 * y := by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    rw [n]; congr 1
    simp only [c5_degree, Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; push_cast; ring
  rw [lapEnergy_eq_tn, m]
  have c2 : (10 * x + 2 * y : ℝ) / (5 * x + 2 * y) ≤ 2 := by rw [div_le_iff₀ P]; linarith
  have c0 : (0 : ℝ) ≤ (10 * x + 2 * y) / (5 * x + 2 * y) := by positivity
  rw [tn_lapS_sum, tn_lapS_copies, tn_lapS_copies, tn_lapS_c5 (by rwa [le_div_iff₀ P]) c2, tn_lapS_top c0 (by simpa using c2)]
  simp only [Fintype.card_fin]; push_cast; ring

/-- **`λ₂` is best possible for graphs of maximum degree 2** (and so also for graphs whose components have at most one cycle). -/
theorem lam2_best (ε : ℝ) (hε : 0 < ε) : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    (∀ v, G.degree v ≤ 2) ∧ (∃ u v, G.Adj u v) ∧ lapEnergy G < (lam2 + ε) * ((Fintype.card V : ℝ) - G.indepNum) := by
  have s := sq5; have l := s5l; have uu := s5u
  -- the ratio as a function of `u = y/x`; `ρ` is the critical value
  let h : ℝ → ℝ := fun u => ((10 + 2 * u) / (5 + 2 * u) + 2 * √5 + 2 * u) / (3 + u)
  let ρ : ℝ := 5 * (1 + √5) / 4
  have hρ : h ρ = lam2 := by
    simp only [h, ρ, lam2]
    have a : 5 + 2 * (5 * (1 + √5) / 4) ≠ 0 := by positivity
    have b : 3 + 5 * (1 + √5) / 4 ≠ 0 := by positivity
    rw [div_eq_iff b, div_add' _ _ _ a, div_add' _ _ _ a, div_eq_iff a]
    linear_combination (-(2815 / 328) - 1075 / 328 * √5) * s
  have hcont : ContinuousAt h ρ := by
    have a : 5 + 2 * ρ ≠ 0 := by simp only [ρ]; positivity
    have b : 3 + ρ ≠ 0 := by simp only [ρ]; positivity
    simp only [h]
    exact ((((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).div (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) a).add continuousAt_const).add
      (continuousAt_const.mul continuousAt_id)).div (continuousAt_const.add continuousAt_id) b
  have ev := hcont.eventually (gt_mem_nhds (show h ρ < lam2 + ε by rw [hρ]; linarith))
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 ev
  have ρ1 : 1 < ρ := by simp only [ρ]; linarith
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 1 (ρ - δ) < ρ from max_lt ρ1 (by linarith))
  have q1 : (1 : ℝ) < q := (le_max_left _ _).trans_lt hq1
  have hlt := hδ (y := (q : ℝ)) (by rw [Real.dist_eq, abs_lt]; have := (le_max_right _ _).trans_lt hq1; constructor <;> linarith)
  have q0 : 0 < q := by exact_mod_cast (show (0 : ℝ) < q by linarith)
  obtain ⟨x, hx⟩ : ∃ x : ℕ, x = q.den := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℕ, y = q.num.toNat := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; exact q.den_pos
  have x0' : (0 : ℝ) < x := by exact_mod_cast x0
  have hqy : (y : ℝ) = q * x := by
    have h1 : ((q.num.toNat : ℤ)) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 q0.le)
    have h2 : (q : ℝ) = (q.num : ℝ) / q.den := by exact_mod_cast (Rat.num_div_den q).symm
    have h3 : (y : ℝ) = q.num := by rw [hy]; exact_mod_cast h1
    rw [h3, h2, hx]; have : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
    field_simp
  refine ⟨_, inferInstance, inferInstance, c5k2 x y, inferInstance, ?_, ⟨.inl (⟨0, x0⟩, 0), .inl (⟨0, x0⟩, 1), ?_⟩, ?_⟩
  · rintro (⟨i, v⟩ | ⟨i, v⟩)
    · rw [sum_degree_inl, copies_degree, c5_degree]
    · rw [sum_degree_inr, copies_degree]; simp
  · rw [SimpleGraph.sum_adj_inl]; exact ⟨rfl, (con5 0 1).2 (by decide)⟩
  · have hc : (5 - √5) / 2 * (5 * x + 2 * y) ≤ 10 * x + 2 * y := by
      rw [hqy]
      have : (5 - √5) / 2 * (5 + 2 * q) ≤ 10 + 2 * q := by
        have : (3 - √5) * (ρ - q) ≥ 0 := mul_nonneg (by linarith) (by linarith)
        simp only [ρ] at this; nlinarith
      nlinarith [mul_le_mul_of_nonneg_right this x0'.le]
    rw [c5k2_energy x0 hc]
    have a : ((c5k2 x y).indepNum : ℝ) ≤ 2 * x + y := by
      have : (c5k2 x y).indepNum ≤ 2 * x + y := by
        rw [indepNum_sum, indepNum_copies, indepNum_copies, indepNum_top]
        have := Nat.mul_le_mul_left x indepNum_c5
        simp only [Fintype.card_fin]; omega
      exact_mod_cast this
    have n : (Fintype.card ((Fin x × Fin 5) ⊕ (Fin y × Fin 2)) : ℝ) = 5 * x + 2 * y := by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    have L0 : 0 < lam2 + ε := by unfold lam2; have : 0 < (43 * √5 - 15) / 41 := by linarith
                                 linarith
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (show x * (3 + (q : ℝ)) ≤ (Fintype.card ((Fin x × Fin 5) ⊕ (Fin y × Fin 2)) : ℝ) - (c5k2 x y).indepNum by
      rw [n]; nlinarith) L0.le)
    have q3 : (0 : ℝ) < 3 + q := by linarith
    have q5 : (5 + 2 * (q : ℝ)) ≠ 0 := by linarith
    simp only [h] at hlt
    rw [div_lt_iff₀ q3] at hlt
    have := mul_lt_mul_of_pos_left hlt x0'
    refine lt_of_eq_of_lt ?_ (this.trans_eq (by ring))
    rw [hqy]
    have e : (10 * (x : ℝ) + 2 * (q * x)) / (5 * x + 2 * (q * x)) = (10 + 2 * q) / (5 + 2 * q) := by
      rw [show 10 * (x : ℝ) + 2 * (q * x) = (10 + 2 * q) * x by ring, show 5 * (x : ℝ) + 2 * (q * x) = (5 + 2 * q) * x by ring, mul_div_mul_right _ _ x0'.ne']
    rw [e]; ring
end LapEnergy
#print axioms LapEnergy.lam2_best
