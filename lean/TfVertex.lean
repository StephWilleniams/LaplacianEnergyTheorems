/- Triangle-free graphs: the inequalities at a vertex, (K), (R), (Q), (R'), (Q'), (X1), (X2), (Y1), (Y2). -/
import BdCore

open Finset Matrix
open LapEnergy

universe u

namespace Tf

section gen
variable {V : Type*} [Fintype V] [DecidableEq V] {A A' : Matrix V V ℝ}

/-- The basic inequality for two positive semidefinite matrices that have the same off-diagonal entries on `B`, whose columns at `u` differ by a constant on `B`. -/
lemma genRR (hA : A.PosSemidef) (hA' : A'.PosSemidef) (u : V) (B : Finset V) (hB : B.Nonempty) (κ : ℝ) (π : V → ℝ) (h1 : ∀ v ∈ B, A' v u = κ + A v u)
    (h2 : ∀ v ∈ B, ∀ w ∈ B, v ≠ w → A v w = A' v w) (h3 : ∀ v ∈ B, A v v - A' v v = π v) {q q' : ℝ} (hq : 0 < q) (hq' : 0 < q') (hN : A' u u ≤ q) (hM : A u u ≤ q') :
    (∑ v ∈ B, A v u ^ 2 - (∑ v ∈ B, A v u) ^ 2 / B.card) / q + (∑ v ∈ B, A v u) ^ 2 / (B.card * q') ≤ ∑ v ∈ B, (A' v v + π v / B.card) := by
  have hd0 : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.2 hB
  set d : ℝ := (B.card : ℝ) with hdd
  set T := ∑ v ∈ B, A v u with hT
  have a := sum_le_card_trace (psd_sub hA' u hq hN) B
  simp only [Matrix.sub_apply, Matrix.of_apply, Finset.sum_sub_distrib] at a
  have e1 : ∑ v ∈ B, ∑ w ∈ B, A' v u * A' w u / q = (d * κ + T) ^ 2 / q := by
    have : ∑ v ∈ B, A' v u = d * κ + T := by
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]; simp [hT, hdd]
    rw [← this, sq, Finset.sum_mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun v _ => by rw [Finset.sum_div]
  have e2 : ∑ v ∈ B, A' v u * A' v u / q = (d * κ ^ 2 + 2 * κ * T + ∑ v ∈ B, A v u ^ 2) / q := by
    have : ∑ v ∈ B, A' v u * A' v u = d * κ ^ 2 + 2 * κ * T + ∑ v ∈ B, A v u ^ 2 := by
      rw [Finset.sum_congr rfl fun v hv => show A' v u * A' v u = κ ^ 2 + 2 * κ * A v u + A v u ^ 2 by rw [h1 v hv]; ring]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; simp [hT, hdd]
    rw [← this, Finset.sum_div]
  rw [e1, e2, ← hdd] at a
  have b : ∑ v ∈ B, ∑ w ∈ B, A v w - ∑ v ∈ B, π v = ∑ v ∈ B, ∑ w ∈ B, A' v w := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have : ∀ w ∈ B, A v w = (if v = w then π v else 0) + A' v w := by
      intro w hw; split_ifs with h
      · subst h; linarith [h3 v hv]
      · rw [h2 v hv w hw h, zero_add]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hv]; ring
  have c : T ^ 2 / q' ≤ ∑ v ∈ B, ∑ w ∈ B, A v w := by
    have h1 := cs hA u hq' hM (fun v => if v ∈ B then 1 else 0)
    have e : ∑ v, A v u * (if v ∈ B then (1:ℝ) else 0) = T := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter, hT]
    have e' : ∑ v, ∑ w, (if v ∈ B then (1:ℝ) else 0) * A v w * (if w ∈ B then 1 else 0) = ∑ v ∈ B, ∑ w ∈ B, A v w := by simp
    rwa [e, e'] at h1
  rw [Finset.sum_add_distrib, ← Finset.sum_div]
  set s := ∑ v ∈ B, A v u ^ 2
  set nn := ∑ v ∈ B, A' v v
  set P := ∑ v ∈ B, π v
  have key : T ^ 2 / q' - P + ((d * s - T ^ 2) / q) ≤ d * nn := by
    have : (d * s - T ^ 2) / q = d * ((d * κ ^ 2 + 2 * κ * T + s) / q) - (d * κ + T) ^ 2 / q := by ring
    rw [this]; linarith
  have e3 : (s - T ^ 2 / d) / q + T ^ 2 / (d * q') = (T ^ 2 / q' + (d * s - T ^ 2) / q) / d := by field_simp; ring
  have e4 : nn + P / d = (d * nn + P) / d := by field_simp
  rw [e3, e4]
  exact div_le_div_of_nonneg_right (by linarith) hd0.le

/-- (R) and (Q) -/
lemma genR (hA : A.PosSemidef) (hA' : A'.PosSemidef) (u : V) (B : Finset V) (hB : B.Nonempty) (κ : ℝ) (π : V → ℝ) (h1 : ∀ v ∈ B, A' v u = κ + A v u)
    (h2 : ∀ v ∈ B, ∀ w ∈ B, v ≠ w → A v w = A' v w) (h3 : ∀ v ∈ B, A v v - A' v v = π v) {D : ℝ} (hD : 0 < D) (hN : A' u u ≤ D) (hM : A u u ≤ D) :
    (∑ v ∈ B, A v u ^ 2) / D ≤ ∑ v ∈ B, (A' v v + π v / B.card) := by
  have hd0 : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.2 hB
  refine le_trans (le_of_eq ?_) (genRR hA hA' u B hB κ π h1 h2 h3 hD hD hN hM)
  field_simp; ring

/-- (R') and (Q'): `m = A u u = min`, `D = m + x` -/
lemma genR' (hA : A.PosSemidef) (hA' : A'.PosSemidef) (u : V) (B : Finset V) (hB : B.Nonempty) (κ : ℝ) (π : V → ℝ) (h1 : ∀ v ∈ B, A' v u = κ + A v u)
    (h2 : ∀ v ∈ B, ∀ w ∈ B, v ≠ w → A v w = A' v w) (h3 : ∀ v ∈ B, A v v - A' v v = π v) {x : ℝ} (hx : 0 ≤ x) (hD : 0 < A u u + x) (hN : A' u u ≤ A u u + x)
    (c : V → ℝ) (hc : ∀ v ∈ B, c v ^ 2 = A v u ^ 2) (hc' : (∑ v ∈ B, c v) ^ 2 = (∑ v ∈ B, A v u) ^ 2) (s : ℝ) :
    0 ≤ A u u * ∑ v ∈ B, (A' v v + π v / B.card) - A u u * (∑ v ∈ B, c v ^ 2) / (A u u + x) - x / (A u u + x) * (2 * s * (∑ v ∈ B, c v) - s ^ 2 * B.card) := by
  have hd0 : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.2 hB
  have m0 : 0 ≤ A u u := diag_nn hA u
  rw [Finset.sum_congr rfl hc]
  have R1 := genR hA hA' u B hB κ π h1 h2 h3 hD hN (by linarith)
  set S1 := ∑ v ∈ B, (A' v v + π v / B.card)
  set S2 := ∑ v ∈ B, A v u ^ 2
  set S3 := ∑ v ∈ B, c v
  set d : ℝ := (B.card : ℝ)
  have cs3 : 2 * s * S3 - s ^ 2 * d ≤ S3 ^ 2 / d := by
    rw [le_div_iff₀ hd0]; nlinarith [sq_nonneg (S3 - s * d)]
  rcases m0.eq_or_lt with h0 | hpos
  · have z : ∀ v ∈ B, A v u ^ 2 = 0 := fun v _ => by
      have := minor hA v u; rw [← h0, mul_zero] at this; exact le_antisymm this (sq_nonneg _)
    have t0 : S3 = 0 := Finset.sum_eq_zero fun v hv => by have := hc v hv; rw [z v hv] at this; exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    rw [t0, ← h0]
    have e : (0 : ℝ) * S1 - 0 * S2 / (0 + x) - x / (0 + x) * (2 * s * 0 - s ^ 2 * d) = x / (0 + x) * (s ^ 2 * d) := by ring
    rw [e]; positivity
  · have e := genRR hA hA' u B hB κ π h1 h2 h3 hD hpos hN le_rfl
    rw [← hc'] at e
    have e' := mul_le_mul_of_nonneg_left e m0
    have : A u u * ((S2 - S3 ^ 2 / d) / (A u u + x) + S3 ^ 2 / (d * A u u)) = A u u * S2 / (A u u + x) + x / (A u u + x) * (S3 ^ 2 / d) := by
      field_simp; ring
    rw [this] at e'
    have := mul_le_mul_of_nonneg_left cs3 (show 0 ≤ x / (A u u + x) by positivity)
    linarith

/-- (X1) and (X2) -/
lemma genX (hA : A.PosSemidef) (hA' : A'.PosSemidef) (u : V) (B : Finset V) (κ : ℝ) (π : V → ℝ) (h1 : ∀ v ∈ B, A' v u = κ + A v u)
    (h2 : ∀ v ∈ B, ∀ w ∈ B, v ≠ w → A v w = A' v w) (h3 : ∀ v ∈ B, A v v - A' v v = π v) {D P : ℝ} (hD : 0 < D) (hN : A' u u ≤ D) (hM : A u u ≤ D) (P0 : 0 ≤ P) (hP : ∀ v ∈ B, π v ≤ P) :
    ∑ v ∈ B, max 0 (A v u ^ 2 / D - A' v v) ≤ P := by
  let B' := B.filter fun v => 0 < A v u ^ 2 / D - A' v v
  have e : ∑ v ∈ B, max 0 (A v u ^ 2 / D - A' v v) = ∑ v ∈ B', (A v u ^ 2 / D - A' v v) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with h
    · exact max_eq_right h.le
    · exact max_eq_left (not_lt.1 h)
  rw [e]
  rcases B'.eq_empty_or_nonempty with h | h
  · rw [h]; simpa using P0
  have sub : B' ⊆ B := Finset.filter_subset _ _
  have := genR hA hA' u B' h κ π (fun v hv => h1 v (sub hv)) (fun v hv w hw => h2 v (sub hv) w (sub hw)) (fun v hv => h3 v (sub hv)) hD hN hM
  have hd0 : (0 : ℝ) < B'.card := by exact_mod_cast Finset.card_pos.2 h
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_div] at this
  have avg : (∑ v ∈ B', π v) / B'.card ≤ P := by
    rw [div_le_iff₀ hd0]
    have := Finset.sum_le_card_nsmul B' π P fun v hv => hP v (sub hv)
    rw [nsmul_eq_mul] at this; linarith
  rw [Finset.sum_sub_distrib]; linarith

/-- (Y1) and (Y2), with factors `θ ∈ [0, 1]` -/
lemma genY (hA : A.PosSemidef) (hA' : A'.PosSemidef) (u : V) (B : Finset V) (hu : u ∉ B)
    (h2 : ∀ v ∈ B, ∀ w ∈ B, v ≠ w → A v w = A' v w) (y θ : V → ℝ) (hθ : ∀ v ∈ B, 0 ≤ θ v ∧ θ v ≤ 1) :
    ∑ v ∈ B, θ v * (2 * y v * A' v u - y v ^ 2 * (A' v v + ((B.card : ℝ) - 1) * A v v)) ≤ A' u u := by
  let z : V → ℝ := fun v => θ v * y v
  have hsym : ∀ v w, A' v w = A' w v := fun v w => by have := hA'.isHermitian.apply w v; simpa using this
  -- the quadratic form of A' at (1, -z)
  have q := quad_nonneg hA' (fun v => (if v = u then 1 else 0) - if v ∈ B then z v else 0)
  have e : ∑ v, ∑ w, ((if v = u then (1 : ℝ) else 0) - if v ∈ B then z v else 0) * A' v w * ((if w = u then 1 else 0) - if w ∈ B then z w else 0)
      = A' u u - 2 * ∑ v ∈ B, z v * A' v u + ∑ v ∈ B, ∑ w ∈ B, z v * A' v w * z w := by
    have inner : ∀ v, ∑ w, ((if v = u then (1 : ℝ) else 0) - if v ∈ B then z v else 0) * A' v w * ((if w = u then 1 else 0) - if w ∈ B then z w else 0)
        = ((if v = u then (1 : ℝ) else 0) - if v ∈ B then z v else 0) * (A' v u - ∑ w ∈ B, A' v w * z w) := by
      intro v
      have : ∀ w, ((if v = u then (1 : ℝ) else 0) - if v ∈ B then z v else 0) * A' v w * ((if w = u then 1 else 0) - if w ∈ B then z w else 0)
          = ((if v = u then (1 : ℝ) else 0) - if v ∈ B then z v else 0) * ((if w = u then A' v w else 0) - if w ∈ B then A' v w * z w else 0) := by
        intro w; split_ifs <;> ring
      rw [Finset.sum_congr rfl fun w _ => this w, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (mem_univ _), Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.sum_congr rfl fun v _ => inner v]
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ, if_true, Finset.sum_ite_mem, Finset.univ_inter]
    have a1 : ∑ w ∈ B, A' u w * z w = ∑ v ∈ B, z v * A' v u := Finset.sum_congr rfl fun w _ => by rw [hsym u w]; ring
    have a2 : ∑ v ∈ B, z v * (A' v u - ∑ w ∈ B, A' v w * z w) = ∑ v ∈ B, z v * A' v u - ∑ v ∈ B, ∑ w ∈ B, z v * A' v w * z w := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun v _ => ?_
      rw [mul_sub, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun w _ => by ring
    rw [a1, a2]; ring
  rw [e] at q
  -- the off-diagonal part, estimated with A
  have off : ∑ v ∈ B, ∑ w ∈ B, z v * A' v w * z w ≤ ∑ v ∈ B, z v ^ 2 * (A' v v + ((B.card : ℝ) - 1) * A v v) := by
    have t : ∀ v ∈ B, ∀ w ∈ B, z v * A' v w * z w ≤ (z v ^ 2 * A v v + z w ^ 2 * A w w) / 2 + if v = w then z v ^ 2 * (A' v v - A v v) else 0 := by
      intro v hv w hw
      split_ifs with h
      · subst h; nlinarith
      · rw [← h2 v hv w hw h, add_zero]
        have mn := minor hA v w
        have n1 := diag_nn hA v; have n2 := diag_nn hA w
        have : (z v * A v w * z w) ^ 2 ≤ ((z v ^ 2 * A v v + z w ^ 2 * A w w) / 2) ^ 2 := by
          have h1 : (z v * A v w * z w) ^ 2 ≤ (z v ^ 2 * A v v) * (z w ^ 2 * A w w) := by
            have := mul_le_mul_of_nonneg_left mn (show 0 ≤ z v ^ 2 * z w ^ 2 by positivity)
            linarith
          nlinarith [sq_nonneg (z v ^ 2 * A v v - z w ^ 2 * A w w)]
        exact (abs_le.1 (abs_le_of_sq_le_sq this (by positivity))).2
    refine (Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun w hw => t v hv w hw).trans (le_of_eq ?_)
    have : ∀ v ∈ B, ∑ w ∈ B, ((z v ^ 2 * A v v + z w ^ 2 * A w w) / 2 + if v = w then z v ^ 2 * (A' v v - A v v) else 0)
        = (B.card * (z v ^ 2 * A v v) + ∑ w ∈ B, z w ^ 2 * A w w) / 2 + z v ^ 2 * (A' v v - A v v) := by
      intro v hv
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hv, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have : ∑ v ∈ B, z v ^ 2 * (A' v v + ((B.card : ℝ) - 1) * A v v) = B.card * ∑ v ∈ B, z v ^ 2 * A v v + ∑ v ∈ B, z v ^ 2 * (A' v v - A v v) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
    rw [this]; ring
  have each : ∀ v ∈ B, θ v * (2 * y v * A' v u - y v ^ 2 * (A' v v + ((B.card : ℝ) - 1) * A v v)) ≤ 2 * (z v * A' v u) - z v ^ 2 * (A' v v + ((B.card : ℝ) - 1) * A v v) := by
    intro v hv
    have b1 : (1 : ℝ) ≤ B.card := by exact_mod_cast Finset.card_pos.2 ⟨v, hv⟩
    have e0 : 0 ≤ A' v v + ((B.card : ℝ) - 1) * A v v := add_nonneg (diag_nn hA' v) (mul_nonneg (by linarith) (diag_nn hA v))
    obtain ⟨t0, t1⟩ := hθ v hv
    have : 0 ≤ (θ v - θ v ^ 2) * (y v ^ 2 * (A' v v + ((B.card : ℝ) - 1) * A v v)) := mul_nonneg (by nlinarith) (mul_nonneg (sq_nonneg _) e0)
    simp only [z]; nlinarith
  refine (Finset.sum_le_sum each).trans ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; linarith
end gen
end Tf
