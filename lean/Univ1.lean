/- Lemmas for LE ≥ (28/19) τ: (Y2+), Lemma H', the double count, the penalty function, the ranges. -/
import MatrixFacts

open Finset Matrix

namespace LapEnergy

section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {p : V → ℝ}
  {M N : Matrix V V ℝ}

/-- (Y2+): for real `z v ≥ 0` on the neighbours of `u`, `t = - M u v`, `d = deg u`. -/
lemma Pair.Y2 (h : Pair G p M N) (u : V) (hd : 0 < G.degree u) (z : V → ℝ) (hz : ∀ v, 0 ≤ z v) :
    ∑ v ∈ G.neighborFinset u, (2 * z v * (-M u v) - z v ^ 2 * (N v v + p v * (1 / G.degree u)) - M u u) ≤ 0 := by
  set J := G.neighborFinset u with hJ
  set d : ℝ := (G.degree u : ℝ) with hdd
  have d0 : 0 < d := by rw [hdd]; exact_mod_cast hd
  have hcard : (J.card : ℝ) = d := by simp [hJ, hdd]
  have huJ : u ∉ J := by simp [hJ]
  set x : V → ℝ := fun v => z v / d with hx
  have x0 : ∀ v, 0 ≤ x v := fun v => div_nonneg (hz v) d0.le
  -- N on the neighbours
  have h1 : ∑ v ∈ J, ∑ w ∈ J, x v * N v w * x w ≤ d * ∑ v ∈ J, x v ^ 2 * N v v := by
    have hp : ∀ v w, x v * N v w * x w ≤ (x v ^ 2 * N v v + x w ^ 2 * N w w) / 2 := by
      intro v w
      have mn := minor h.hN v w
      have a := h.N0 v
      have b := h.N0 w
      refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
      calc (x v * N v w * x w) ^ 2 = (x v * x w) ^ 2 * N v w ^ 2 := by ring
        _ ≤ (x v * x w) ^ 2 * (N v v * N w w) := mul_le_mul_of_nonneg_left mn (sq_nonneg _)
        _ ≤ _ := by nlinarith [sq_nonneg (x v ^ 2 * N v v - x w ^ 2 * N w w)]
    refine (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => hp v w).trans (le_of_eq ?_)
    simp only [add_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hcard, ← Finset.sum_div]
    ring
  -- M on the neighbours
  have h2 : ∑ v ∈ J, ∑ w ∈ J, x v * M v w * x w ≤ ∑ v ∈ J, ∑ w ∈ J, x v * N v w * x w + ∑ v ∈ J, p v * x v ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    have : ∑ w ∈ J, x v * M v w * x w ≤ ∑ w ∈ J, (x v * N v w * x w + if v = w then p v * x v ^ 2 else 0) := by
      refine Finset.sum_le_sum fun w _ => ?_
      have e := h.ent v w
      have xx := mul_nonneg (x0 v) (x0 w)
      by_cases hvw : v = w
      · subst hvw
        simp only [if_true, G.irrefl, if_false, sub_zero] at e ⊢
        have : M v v = N v v + p v := by linarith
        rw [this]; linarith
      · simp only [hvw, if_false] at e ⊢
        have : M v w ≤ N v w := by split_ifs at e <;> linarith
        nlinarith [mul_le_mul_of_nonneg_left this xx]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hv] at this
    exact this
  -- the test vector
  have h3 := quad_nonneg h.hM (fun v => if v = u then 1 else if v ∈ J then x v else 0)
  have e3 : ∑ a, ∑ b, (if a = u then 1 else if a ∈ J then x a else 0) * M a b * (if b = u then 1 else if b ∈ J then x b else 0)
      = M u u + 2 * ∑ v ∈ J, x v * M u v + ∑ v ∈ J, ∑ w ∈ J, x v * M v w * x w := by
    have s1 : ∀ f : V → ℝ, ∑ a, (if a = u then 1 else if a ∈ J then x a else 0) * f a = f u + ∑ v ∈ J, x v * f v := by
      intro f
      have : ∀ a, (if a = u then 1 else if a ∈ J then x a else 0) * f a
          = (if a = u then f a else 0) + (if a ∈ J then x a * f a else 0) := by
        intro a
        by_cases ha : a = u
        · subst ha; simp [huJ]
        · simp [ha]
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_mem, Finset.univ_inter]
    have s2 : ∀ a, ∑ b, (if a = u then 1 else if a ∈ J then x a else 0) * M a b * (if b = u then 1 else if b ∈ J then x b else 0)
        = (if a = u then 1 else if a ∈ J then x a else 0) * (M a u + ∑ w ∈ J, x w * M a w) := by
      intro a
      rw [← s1 fun b => M a b, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    simp only [s2]
    rw [s1 fun a => M a u + ∑ w ∈ J, x w * M a w]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have s3 : ∑ v ∈ J, x v * M v u = ∑ v ∈ J, x v * M u v := Finset.sum_congr rfl fun v _ => by rw [h.Mc v u]
    have s4 : ∑ v ∈ J, ∑ w ∈ J, x v * (x w * M v w) = ∑ v ∈ J, ∑ w ∈ J, x v * M v w * x w :=
      Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by ring
    rw [s3, s4, ← Finset.mul_sum]; ring
  rw [e3] at h3
  have fin : ∑ v ∈ J, (2 * z v * (-M u v) - z v ^ 2 * (N v v + p v * (1 / d)) - M u u)
      = - d * (M u u + 2 * ∑ v ∈ J, x v * M u v + (d * ∑ v ∈ J, x v ^ 2 * N v v + ∑ v ∈ J, p v * x v ^ 2)) := by
    have : ∀ v ∈ J, 2 * z v * (-M u v) - z v ^ 2 * (N v v + p v * (1 / d)) - M u u
        = - d * (2 * (x v * M u v)) - d * (d * (x v ^ 2 * N v v)) - d * (p v * x v ^ 2) - M u u := by
      intro v _; simp only [hx]; field_simp; ring
    rw [Finset.sum_congr rfl this]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard]; ring
  rw [fin]
  nlinarith

/-- (2.3): the double count of the lost edges. -/
lemma lost_edges (G : SimpleGraph V) [DecidableRel G.Adj] (B : V → ℝ) (hB : ∀ v, 0 ≤ B v) :
    ∑ v, ∑ w ∈ far G v, B w * ((G.neighborFinset w ∩ G.neighborFinset v).card : ℝ)
      ≤ ∑ u, ((G.degree u : ℝ) - 1) * ∑ w ∈ G.neighborFinset u, B w := by
  have e : ∀ v w, ((G.neighborFinset w ∩ G.neighborFinset v).card : ℝ) = ∑ u, if G.Adj u v ∧ G.Adj u w then (1 : ℝ) else 0 := by
    intro v w
    rw [Finset.sum_boole]
    congr 2; ext u; simp [G.adj_comm, and_comm]
  have l : ∑ v, ∑ w ∈ far G v, B w * ((G.neighborFinset w ∩ G.neighborFinset v).card : ℝ)
      ≤ ∑ v, ∑ w, ∑ u, if G.Adj u v ∧ G.Adj u w ∧ v ≠ w then B w else 0 := by
    refine Finset.sum_le_sum fun v _ => ?_
    refine le_trans (Finset.sum_le_sum (g := fun w => ∑ u, if G.Adj u v ∧ G.Adj u w ∧ v ≠ w then B w else 0) fun w hw => ?_)
      (Finset.sum_le_univ_sum_of_nonneg fun w => Finset.sum_nonneg fun u _ => by split_ifs; exacts [hB w, le_refl _])
    have hvw : v ≠ w := by simp only [far, mem_filter, mem_univ, true_and] at hw; exact hw.1.symm
    rw [e, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj u w <;> simp [h1, h2, hvw]
  refine l.trans (le_of_eq ?_)
  have sw : ∑ v, ∑ w, ∑ u, (if G.Adj u v ∧ G.Adj u w ∧ v ≠ w then B w else 0)
      = ∑ u, ∑ w, ∑ v, (if G.Adj u v ∧ G.Adj u w ∧ v ≠ w then B w else 0) := by
    rw [Finset.sum_congr rfl fun v _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
  rw [sw]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (G.neighborFinset u)) (fun w _ hw => by
    have : ¬ G.Adj u w := by simpa using hw
    simp [this])]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hw : G.Adj u w := by simpa using hw
  have : ∀ v, (if G.Adj u v ∧ G.Adj u w ∧ v ≠ w then B w else 0) = if v ∈ (G.neighborFinset u).erase w then B w else 0 := by
    intro v; by_cases h1 : G.Adj u v <;> by_cases h2 : v = w <;> simp [h1, h2, hw]
  simp only [this, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.card_erase_of_mem (by simpa using hw), SimpleGraph.card_neighborFinset_eq_degree,
    Nat.cast_sub ((G.degree_pos_iff_exists_adj u).2 ⟨w, hw⟩)]
  simp
end

/-! ### The penalty function -/

/-- B(p): 0 for p ≤ 0, affine between the knots 0, 1/2, 1, 3/2 with values 0, 2/25, 1/8, 7/50, constant after 3/2. -/
noncomputable def pen (p : ℝ) : ℝ :=
  if p ≤ 0 then 0 else if p ≤ 1 / 2 then 4 / 25 * p else if p ≤ 1 then 7 / 200 + 9 / 100 * p
  else if p ≤ 3 / 2 then 19 / 200 + 3 / 100 * p else 7 / 50

lemma pen_nonneg (p : ℝ) : 0 ≤ pen p := by unfold pen; split_ifs <;> linarith
lemma pen_le (p : ℝ) : pen p ≤ 7 / 50 := by unfold pen; split_ifs <;> linarith
lemma pen_neg {p : ℝ} (h : p ≤ 0) : pen p = 0 := by unfold pen; rw [if_pos h]

/-! ### Lemma H' -/

/-- the quadratic inequality at the end of Lemma H' -/
lemma quadS {t a' S : ℝ} (h0 : 0 ≤ t) (ht1 : t ≤ 1) (ha1 : 1 / 2 ≤ a') (ha2 : a' ≤ 1) (S0 : 0 < S)
    (hS : 2 * (1 - t) ≤ S) (hX : 2 * t ≤ S) : 0 ≤ a' * S ^ 2 + (2 * (1 - a') * t - 2 * a') * S + 4 * (t * (1 - t)) := by
  -- a quadratic in S
  have b0 : 0 ≤ 1 - a' := by linarith
  have b1 : 0 ≤ 1 - t := by linarith
  rcases le_total (t * (1 + a')) a' with c' | c'
  · -- S ≥ 2(1-t)
    obtain ⟨w, hw, rfl⟩ : ∃ w, 0 ≤ w ∧ S = 2 * (1 - t) + w := ⟨S - 2 * (1 - t), by linarith, by ring⟩
    have e : a' * (2 * (1 - t) + w) ^ 2 + (2 * (1 - a') * t - 2 * a') * (2 * (1 - t) + w) + 4 * (t * (1 - t))
        = 8 * ((1 - t) * ((1 - a') * t)) + a' * w ^ 2 + w * (2 * (a' - t * (1 + a')) + 4 * ((1 - a') * t)) := by ring
    rw [e]
    have := sub_nonneg.2 c'
    positivity
  rcases le_total 1 (t * (1 + a')) with c2 | c2
  · obtain ⟨w, hw, rfl⟩ : ∃ w, 0 ≤ w ∧ S = 2 * t + w := ⟨S - 2 * t, by linarith, by ring⟩
    have e : a' * (2 * t + w) ^ 2 + (2 * (1 - a') * t - 2 * a') * (2 * t + w) + 4 * (t * (1 - t))
        = 4 * (t * (1 - a')) + a' * w ^ 2 + 2 * (w * (t * (1 + a') - a')) := by ring
    rw [e]
    have := sub_nonneg.2 c'
    positivity
  · have e : a' * (a' * S ^ 2 + (2 * (1 - a') * t - 2 * a') * S + 4 * (t * (1 - t)))
        = (a' * S - (a' - (1 - a') * t)) ^ 2 + (t * (1 + a') - a') * (1 - t * (1 + a')) + t * ((3 * a' - 1) * (1 - a'))
          + a' * (1 - a') := by ring
    refine nonneg_of_mul_nonneg_right (a := a') ?_ (by linarith)
    rw [e]
    have := sub_nonneg.2 c'
    have := sub_nonneg.2 c2
    have : 0 ≤ 3 * a' - 1 := by linarith
    positivity

set_option maxHeartbeats 2000000 in
/-- Lemma H' (6.1), in the form: both `p ≤ 0`; `P = |p|`, `x = 1/d`, `θ = d y`; `m, ν = m + P`. -/
lemma lemmaH {y m m' P P' t d d' : ℝ} (hy : 0 < y) (hy' : y ≤ 1 / 7) (hm : 0 ≤ m) (hm' : 0 ≤ m') (hP : 0 ≤ P) (hP' : 0 ≤ P')
    (hP1 : P ≤ 6 / 5) (hP1' : P' ≤ 6 / 5) (hν : 0 < m + P) (hν' : 0 < m' + P') (hd : 1 ≤ d) (hd' : 1 ≤ d')
    (he : d * y ≤ 1 - P * y) (he' : d' * y ≤ 1 - P' * y) (hmb : m ≤ 1) (hmb' : m' ≤ 1)
    (c1 : t ^ 2 ≤ m * m') (c2 : (1 - t) ^ 2 ≤ (m + P) * (m' + P')) :
    0 ≤ ((1 + 1 / d) * (m + 14 / 19 * (1 - y) * P) - 14 / 19 + t * (1 - t) / (m + P) - m / d)
      + ((1 + 1 / d') * (m' + 14 / 19 * (1 - y) * P') - 14 / 19 + t * (1 - t) / (m' + P') - m' / d') := by
  -- the lower bound for one end
  have one : ∀ {m P d : ℝ}, 0 ≤ m → 0 ≤ P → P ≤ 6 / 5 → 1 ≤ d → d * y ≤ 1 - P * y →
      m + (14 / 19 * (1 + y ^ 2 / (1 - y))) * P - 14 / 19 * (1 + y ^ 2 / (1 - y))
        ≤ (1 + 1 / d) * (m + 14 / 19 * (1 - y) * P) - 14 / 19 - m / d := by
    intro m P d hm hP hP1 hd he
    have h1y : 0 < 1 - y := by linarith
    have hPy : 0 < 1 - P * y := by nlinarith
    have d0 : 0 < d := by linarith
    have hx : y / (1 - P * y) ≤ 1 / d := by
      rw [div_le_div_iff₀ hPy d0]; linarith
    have k1 : (y / (1 - P * y)) * (14 / 19 * (1 - y) * P) ≤ 1 / d * (14 / 19 * (1 - y) * P) :=
      mul_le_mul_of_nonneg_right hx (by positivity)
    have k2 : 14 / 19 * (y ^ 2 / (1 - y)) * P - 14 / 19 * (y ^ 2 / (1 - y)) ≤ (1 + y / (1 - P * y)) * (14 / 19 * (1 - y) * P) - 14 / 19 * P := by
      have : (1 + y / (1 - P * y)) * (14 / 19 * (1 - y) * P) - 14 / 19 * P - (14 / 19 * (y ^ 2 / (1 - y)) * P - 14 / 19 * (y ^ 2 / (1 - y)))
          = 14 / 19 * y ^ 2 * (1 - P) ^ 2 / ((1 - y) * (1 - P * y)) := by
        have n1 : 1 - y ≠ 0 := h1y.ne'
        have n2 : 1 - P * y ≠ 0 := hPy.ne'
        have w1 : y / (1 - P * y) = y * (1 - y) / ((1 - y) * (1 - P * y)) := by
          rw [mul_comm y, mul_div_mul_left _ _ n1]
        have w2 : y ^ 2 / (1 - y) = y ^ 2 * (1 - P * y) / ((1 - y) * (1 - P * y)) := (mul_div_mul_right _ _ n2).symm
        have w3 : (1 : ℝ) = (1 - y) * (1 - P * y) / ((1 - y) * (1 - P * y)) := (div_self (mul_ne_zero n1 n2)).symm
        have w4 : ∀ Q : ℝ, Q ≠ 0 → (1 + y * (1 - y) / Q) * (14 / 19 * (1 - y) * P) - 14 / 19 * P
            - (14 / 19 * (y ^ 2 * (1 - P * y) / Q) * P - 14 / 19 * (y ^ 2 * (1 - P * y) / Q))
            = (Q * (14 / 19 * (1 - y) * P) - Q * (14 / 19 * P) + y * (1 - y) * (14 / 19 * (1 - y) * P)
              - 14 / 19 * (y ^ 2 * (1 - P * y)) * P + 14 / 19 * (y ^ 2 * (1 - P * y))) / Q := by
          intro Q hQ; field_simp; ring
        rw [w1, w2, w4 _ (mul_ne_zero n1 n2)]
        congr 1; ring
      have h0 : 0 ≤ 14 / 19 * y ^ 2 * (1 - P) ^ 2 / ((1 - y) * (1 - P * y)) := by positivity
      linarith
    have : m / d = 1 / d * m := by ring
    rw [this]; nlinarith
  set a' := 14 / 19 * (1 + y ^ 2 / (1 - y)) with ha'
  have ha1 : 14 / 19 ≤ a' := by
    have : 0 ≤ y ^ 2 / (1 - y) := div_nonneg (sq_nonneg _) (by linarith)
    rw [ha']; linarith
  have ha2 : a' ≤ 43 / 57 := by
    have : y ^ 2 / (1 - y) ≤ 1 / 42 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    rw [ha']; linarith
  have o1 := one hm hP hP1 hd he
  have o2 := one hm' hP' hP1' hd' he'
  set ν := m + P with hνd
  set ν' := m' + P' with hνd'
  have eP : P = ν - m := by rw [hνd]; ring
  have eP' : P' = ν' - m' := by rw [hνd']; ring
  have hX : 2 * |t| ≤ m + m' := by
    have : |2 * t| ≤ m + m' := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (m - m')]) (by linarith)
    rwa [abs_mul, abs_two] at this
  have hS : 2 * |1 - t| ≤ ν + ν' := by
    have : |2 * (1 - t)| ≤ ν + ν' := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (ν - ν')]) (by linarith)
    rwa [abs_mul, abs_two] at this
  have ht1 : |t| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
  set X := m + m' with hXd
  set S := ν + ν' with hSd
  have S0 : 0 < S := by linarith
  suffices hmain : 0 ≤ (1 - a') * X + a' * S - 2 * a' + (t * (1 - t) / ν + t * (1 - t) / ν') by
    rw [eP] at o1; rw [eP'] at o2; nlinarith
  have hsum : t * (1 - t) / ν + t * (1 - t) / ν' = t * (1 - t) * (S / (ν * ν')) := by rw [hSd]; field_simp; ring
  rw [hsum]
  rcases le_total t 0 with h0 | h0
  · -- t ≤ 0
    rw [abs_of_nonpos h0] at hX ht1
    rw [abs_of_nonneg (by linarith)] at hS
    have q : 0 < (1 - t) ^ 2 := by nlinarith
    have r : S / (ν * ν') ≤ S / (1 - t) ^ 2 := div_le_div_of_nonneg_left S0.le q c2
    have r2 : t * (1 - t) * (S / (1 - t) ^ 2) ≤ t * (1 - t) * (S / (ν * ν')) :=
      mul_le_mul_of_nonpos_left r (mul_nonpos_of_nonpos_of_nonneg h0 (by linarith))
    have e : t * (1 - t) * (S / (1 - t) ^ 2) = S * (t / (1 - t)) := by
      have : (1 - t) ≠ 0 := by linarith
      field_simp
    have h2 : -(1 / 2) ≤ t / (1 - t) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have k1 : 2 * (1 - t) * (a' + t / (1 - t)) ≤ S * (a' + t / (1 - t)) := mul_le_mul_of_nonneg_right hS (by linarith)
    have k2 : 2 * (1 - t) * (a' + t / (1 - t)) = 2 * (1 - t) * a' + 2 * t := by
      have : (1 - t) ≠ 0 := by linarith
      field_simp
    have k3 := mul_le_mul_of_nonneg_left hX (show 0 ≤ 1 - a' by linarith)
    rw [e] at r2; nlinarith
  · rw [abs_of_nonneg h0] at hX ht1
    rw [abs_of_nonneg (by linarith)] at hS
    -- 1/ν + 1/ν' ≥ 4/S
    have r : 4 / S ≤ S / (ν * ν') := by
      rw [div_le_div_iff₀ S0 (by positivity), hSd]; nlinarith [sq_nonneg (ν - ν')]
    have tt : 0 ≤ t * (1 - t) := mul_nonneg h0 (by linarith)
    have r2 := mul_le_mul_of_nonneg_left r tt
    have k3 := mul_le_mul_of_nonneg_left hX (show 0 ≤ 1 - a' by linarith)
    have hSX : X ≤ S := by rw [hXd, hSd, hνd, hνd']; linarith
    suffices h : 0 ≤ (1 - a') * (2 * t) + a' * S - 2 * a' + t * (1 - t) * (4 / S) by linarith
    have e : (1 - a') * (2 * t) + a' * S - 2 * a' + t * (1 - t) * (4 / S)
        = (a' * S ^ 2 + (2 * (1 - a') * t - 2 * a') * S + 4 * (t * (1 - t))) / S := by field_simp; ring
    rw [e]
    refine div_nonneg ?_ S0.le
    exact quadS h0 ht1 (by linarith) (by linarith) S0 hS (hX.trans hSX)
end LapEnergy
