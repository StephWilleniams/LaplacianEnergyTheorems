/- Lemma B: τ(G) ≤ ∑ (1/6 + μ_u/3 + 2 ν_u), where μ, ν are the diagonals of the positive and negative parts of `P - A`. -/
import MatrixFacts

open Matrix Finset

universe u

namespace LapEnergy

/-! ### Scalar inequalities; `i = 1/D` -/
namespace BL

variable {D i μ ν t g1 g2 : ℝ}

/-- neighbours of type ν with t ≥ 0 (E1, E2) -/
lemma typeNu (hD : 0 < D) (hi : D * i = 1) (ht : 0 ≤ t) (h1 : D ≤ ν) (h2 : (1 - t) ^ 2 * i ≤ ν) (h3 : t ^ 2 * i ≤ μ)
    (g10 : 0 ≤ g1) (g20 : 0 ≤ g2) (hg : g1 + g2 = 1 / 3) :
    1 ≤ g1 * μ + (1 + g2) * ν + (t ^ 2 + 2 * t * (1 - t)) * i := by
  have i0 : 0 < i := by by_contra h; push Not at h; nlinarith
  have ν0 : 0 ≤ ν := hD.le.trans h1
  have a3 := mul_le_mul_of_nonneg_left h3 g10
  have m0 : 0 ≤ g1 * (t ^ 2 * i) := by positivity
  have b2 := mul_nonneg g20 ν0
  have e : (t ^ 2 + 2 * t * (1 - t)) * i = i - (1 - t) ^ 2 * i := by ring
  rw [e]
  have amgm : 2 ≤ D + i := by nlinarith [sq_nonneg (D - 1), sq_nonneg (D - i)]
  by_cases hq : (1 - t) ^ 2 ≤ 1
  · rcases le_total 1 D with h | h
    · have : 0 ≤ (1 - (1 - t) ^ 2) * i := mul_nonneg (by linarith) i0.le
      nlinarith
    · have : 1 ≤ i := by nlinarith
      nlinarith
  · push Not at hq
    have ht2 : 2 < t := by nlinarith
    obtain ⟨r, rfl⟩ : ∃ r, t = 1 + r := ⟨t - 1, by ring⟩
    have r1 : 1 < r := by linarith
    have e2 : (1 - (1 + r)) ^ 2 = r ^ 2 := by ring
    rw [e2] at h2 ⊢
    have a4 : g1 * (r ^ 2 * i) ≤ g1 * ((1 + r) ^ 2 * i) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by nlinarith) i0.le) g10
    rcases le_total D r with h | h
    · have b3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 + g2 by linarith)
      have k : g1 * (r ^ 2 * i) + (1 + g2) * (r ^ 2 * i) + (i - r ^ 2 * i) = (1 + r ^ 2 / 3) * i := by
        have : g2 = 1 / 3 - g1 := by linarith
        rw [this]; ring
      have k2 : 1 ≤ (1 + r ^ 2 / 3) * i := by
        have : D ≤ 1 + r ^ 2 / 3 := by nlinarith [sq_nonneg (2 * r - 3)]
        nlinarith [mul_le_mul_of_nonneg_right this i0.le]
      linarith
    · have b3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + g2 by linarith)
      have k : (1 - g1) * (r ^ 2 * i) ≤ (1 - g1) * D := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        have : r ^ 2 ≤ D ^ 2 := by nlinarith
        calc r ^ 2 * i ≤ D ^ 2 * i := mul_le_mul_of_nonneg_right this i0.le
          _ = D := by rw [sq, mul_assoc, hi, mul_one]
      have k3 : 1 ≤ D / 3 + i := by nlinarith [sq_nonneg (2 * D - 3), sq_nonneg (D - 1)]
      have : (1 + g2) * D - (1 - g1) * D = D / 3 := by
        have : g2 = 1 / 3 - g1 := by linarith
        rw [this]; ring
      linarith

/-- type ν with t < 0 -/
lemma typeY (hD : 0 < D) (hi : D * i = 1) (ht : t < 0) (h1 : D ≤ ν) (h2 : (1 - t) ^ 2 * i ≤ ν) (hμ : 0 ≤ μ) :
    7 / 6 ≤ μ / 3 + 2 * ν - 5 / 6 ∧ 7 / 6 ≤ μ / 3 + 2 * ν + 2 * (t * (1 - t)) * i - 5 / 6 := by
  have i0 : 0 < i := by by_contra h; push Not at h; nlinarith
  obtain ⟨r, rfl⟩ : ∃ r, t = 1 - r := ⟨1 - t, by ring⟩
  have r1 : 1 < r := by linarith
  have e : (1 - (1 - r)) ^ 2 = r ^ 2 := by ring
  rw [e] at h2
  have e2 : 2 * ((1 - r) * (1 - (1 - r))) * i = 2 * (r * i) - 2 * (r ^ 2 * i) := by ring
  rw [e2]
  rcases le_total D r with h | h
  · have k : 1 ≤ r * i := by nlinarith
    have k2 : r * i ≤ r ^ 2 * i := by nlinarith [mul_pos (show 0 < r by linarith) i0]
    constructor <;> linarith
  · have k2 : r ^ 2 * i ≤ r := by
      calc r ^ 2 * i = r * (r * i) := by ring
        _ ≤ r * 1 := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
        _ = r := mul_one r
    refine ⟨by linarith, ?_⟩
    -- D + (r - r²)/D ≥ 1
    have : 0 ≤ (D - r) * (D + r - 1) * i := mul_nonneg (mul_nonneg (by linarith) (by linarith)) i0.le
    have e3 : (D - r) * (D + r - 1) * i = D * (D * i) - D * i + r * i - r ^ 2 * i := by ring
    rw [e3, hi] at this
    linarith
end BL

/-! ### Star inequality -/

lemma wsum_le {V : Type*} [Fintype V] [DecidableEq V] {W : Matrix V V ℝ} (hW : W.PosSemidef) (B : Finset V) (z : V → ℝ)
    (hz : ∀ u, 0 ≤ z u) : ∑ u ∈ B, ∑ w ∈ B, z u * W u w * z w ≤ (∑ u ∈ B, z u) * ∑ u ∈ B, z u * W u u := by
  have h : ∀ u w, z u * W u w * z w ≤ (z w * (z u * W u u) + z u * (z w * W w w)) / 2 := by
    intro u w
    have m := minor hW u w
    have a := diag_nn hW u
    have b := diag_nn hW w
    have k : W u w ≤ (W u u + W w w) / 2 := by nlinarith [sq_nonneg (W u u - W w w), sq_nonneg (W u u + W w w)]
    nlinarith [mul_le_mul_of_nonneg_left k (mul_nonneg (hz u) (hz w))]
  refine (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => h u w).trans (le_of_eq ?_)
  simp only [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- Lemma S. `t u = - M v u`. -/
lemma Pair.star {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {p : V → ℝ}
    {M N : Matrix V V ℝ} (h : Pair G p M N) {v : V} {D : ℝ} (hD : 0 < D) (hM : M v v ≤ D) (hN : N v v ≤ D)
    (B : Finset V) (hB : ∀ u ∈ B, G.Adj v u) (z : V → ℝ) (hz : ∀ u, 0 ≤ z u) :
    (∑ u ∈ B, z u) * (∑ u ∈ B, z u * (-M v u) ^ 2) / D
      ≤ ∑ u ∈ B, (z u ^ 2 * M u u + z u * ((∑ u ∈ B, z u) - z u) * N u u) := by
  set Z := ∑ u ∈ B, z u with hZ
  set T := ∑ u ∈ B, z u * M v u with hT
  have a := wsum_le (psd_sub h.hN v hD hN) B z hz
  have b := cs h.hM v hD hM (fun u => if u ∈ B then z u else 0)
  have e1 : ∑ u, M u v * (if u ∈ B then z u else 0) = T := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter, hT]
    exact Finset.sum_congr rfl fun u _ => by rw [h.Mc u v]; ring
  have e2 : ∑ u, ∑ w, (if u ∈ B then z u else 0) * M u w * (if w ∈ B then z w else 0)
      = ∑ u ∈ B, ∑ w ∈ B, z u * M u w * z w := by simp
  rw [e1, e2] at b
  have hNt : ∀ u ∈ B, N u v = 1 + M v u := fun u hu => by rw [h.Nc u v, h.adj (hB u hu)]
  have e3 : ∑ u ∈ B, ∑ w ∈ B, z u * (N - Matrix.of fun u w => N u v * N w v / D) u w * z w
      = ∑ u ∈ B, ∑ w ∈ B, z u * N u w * z w - (Z + T) ^ 2 / D := by
    have : Z + T = ∑ u ∈ B, z u * N u v := by
      rw [hZ, hT, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u hu => by rw [hNt u hu]; ring
    rw [this, sq, Finset.sum_mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Matrix.sub_apply, Matrix.of_apply]; ring
  have e4 : ∑ u ∈ B, z u * (N - Matrix.of fun u w => N u v * N w v / D) u u
      = ∑ u ∈ B, z u * N u u - (Z + 2 * T + ∑ u ∈ B, z u * (-M v u) ^ 2) / D := by
    have : Z + 2 * T + ∑ u ∈ B, z u * (-M v u) ^ 2 = ∑ u ∈ B, z u * (N u v) ^ 2 := by
      rw [hZ, hT, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u hu => by rw [hNt u hu]; ring
    rw [this, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by simp only [Matrix.sub_apply, Matrix.of_apply]; ring
  rw [e3, e4] at a
  have c : ∑ u ∈ B, ∑ w ∈ B, z u * M u w * z w - ∑ u ∈ B, z u ^ 2 * (M u u - N u u) ≤ ∑ u ∈ B, ∑ w ∈ B, z u * N u w * z w := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun u hu => ?_
    have : ∑ w ∈ B, z u * M u w * z w ≤ ∑ w ∈ B, (z u * N u w * z w + if u = w then z u ^ 2 * (M u u - N u u) else 0) := by
      refine Finset.sum_le_sum fun w _ => ?_
      by_cases huw : u = w
      · subst huw; rw [if_pos rfl]; linarith
      · have e := h.ent u w
        rw [if_neg huw] at e
        have : M u w ≤ N u w := by split_ifs at e <;> linarith
        rw [if_neg huw]
        nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg (hz u) (hz w))]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hu] at this
    linarith
  set S2 := ∑ u ∈ B, z u * (-M v u) ^ 2
  have f1 : ∑ u ∈ B, (z u ^ 2 * M u u + z u * (Z - z u) * N u u)
      = Z * ∑ u ∈ B, z u * N u u + ∑ u ∈ B, z u ^ 2 * (M u u - N u u) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
  rw [f1]
  have f2 : Z * S2 / D = Z * ((Z + 2 * T + S2) / D) - (Z + T) ^ 2 / D + T ^ 2 / D := by ring
  rw [f2]
  linarith

namespace BL
lemma amgm {D i a b s : ℝ} (hD : 0 < D) (i0 : 0 < i) (hi : D * i = 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (h : s ^ 2 ≤ 4 * (a * b)) : s ≤ a * D + b * i := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have : (a * D + b * i) ^ 2 = (a * D - b * i) ^ 2 + 4 * (a * b) * (D * i) := by ring
  rw [this, hi]; nlinarith [sq_nonneg (a * D - b * i)]

/-- lower bound for a sum over a finset split into a part with at most one element and the rest -/
lemma sum_split {ι : Type*} (B : Finset ι) (low : ι → Prop) [DecidablePred low] (f : ι → ℝ) {a b : ℝ}
    (h1 : ∀ u ∈ B, low u → a ≤ f u) (h2 : ∀ u ∈ B, ¬ low u → b ≤ f u) :
    ((B.filter low).card : ℝ) * a + ((B.filter fun u => ¬ low u).card : ℝ) * b ≤ ∑ u ∈ B, f u := by
  rw [← Finset.sum_filter_add_sum_filter_not B low]
  refine add_le_add ?_ ?_
  · rw [← nsmul_eq_mul]; exact Finset.card_nsmul_le_sum _ _ _ fun u hu => h1 u (mem_filter.1 hu).1 (mem_filter.1 hu).2
  · rw [← nsmul_eq_mul]; exact Finset.card_nsmul_le_sum _ _ _ fun u hu => h2 u (mem_filter.1 hu).1 (mem_filter.1 hu).2

set_option maxHeartbeats 1000000 in
/-- The inequality at the chosen vertex, `J` = its neighbours, `D i = 1`; at most one neighbour is `low`. -/
lemma localB {ι : Type*} [DecidableEq ι] (J : Finset ι) (μ ν t : ι → ℝ) {D i : ℝ} (hD : 0 < D) (hi : D * i = 1)
    (h1 : ∀ u ∈ J, t u ^ 2 * i ≤ μ u) (h2 : ∀ u ∈ J, (1 - t u) ^ 2 * i ≤ ν u) (low : ι → Prop) [DecidablePred low]
    (hl : ∀ u ∈ J, ∀ u' ∈ J, low u → low u' → u = u') (hh : ∀ u ∈ J, ¬ low u → D ≤ μ u ∨ D ≤ ν u) (hd : 4 ≤ J.card)
    (star : ∀ B ⊆ J, ∀ z : ι → ℝ, (∀ u, 0 ≤ z u) → (∑ u ∈ B, z u) * (∑ u ∈ B, z u * t u ^ 2) * i
      ≤ ∑ u ∈ B, (z u ^ 2 * μ u + z u * ((∑ u ∈ B, z u) - z u) * ν u)) :
    0 ≤ 1 / 6 + D / 3 + ∑ u ∈ J, (μ u / 3 + 2 * ν u - 5 / 6) ∨
      0 ≤ 1 / 6 + D / 3 + ∑ u ∈ J, (μ u / 3 + 2 * ν u + 2 * (t u * (1 - t u)) * i - 5 / 6) := by
  classical
  have i0 : 0 < i := by by_contra h; push Not at h; nlinarith
  have μ0 : ∀ u ∈ J, 0 ≤ μ u := fun u hu => (by positivity : 0 ≤ t u ^ 2 * i).trans (h1 u hu)
  have ν0 : ∀ u ∈ J, 0 ≤ ν u := fun u hu => (by positivity : 0 ≤ (1 - t u) ^ 2 * i).trans (h2 u hu)
  let isY : ι → Prop := fun u => ¬ low u ∧ μ u < D ∧ t u < 0
  set Y := J.filter isY with hY
  set B := J.filter fun u => ¬ isY u with hB
  have BJ : B ⊆ J := Finset.filter_subset _ _
  have hYa : ∀ u ∈ Y, _ := fun u hu => by
    obtain ⟨hu, hn, hm, ht⟩ := mem_filter.1 hu
    exact typeY hD hi ht ((hh u hu hn).resolve_left (by linarith)) (h2 u hu) (μ0 u hu)
  have hcard : (Y.card : ℝ) + B.card = J.card := by exact_mod_cast Finset.card_filter_add_card_filter_not (s := J) isY
  have hd' : (4 : ℝ) ≤ J.card := by exact_mod_cast hd
  -- vertices of type ν in B have t ≥ 0
  have hBt : ∀ u ∈ B, ¬ low u → D ≤ μ u ∨ (D ≤ ν u ∧ 0 ≤ t u) := by
    intro u hu hn
    obtain ⟨hu, hy⟩ := mem_filter.1 hu
    rcases le_or_gt D (μ u) with h | h
    · exact Or.inl h
    · refine Or.inr ⟨(hh u hu hn).resolve_left (by linarith), ?_⟩
      by_contra h0; push Not at h0; exact hy ⟨hn, h, h0⟩
  by_cases hn2 : B.card ≤ 2
  · left
    have hn2 : (B.card : ℝ) ≤ 2 := by exact_mod_cast hn2
    have s1 : (Y.card : ℝ) * (7 / 6) ≤ ∑ u ∈ Y, (μ u / 3 + 2 * ν u - 5 / 6) := by
      rw [← nsmul_eq_mul]; exact Finset.card_nsmul_le_sum _ _ _ fun u hu => (hYa u hu).1
    have s2 : (B.card : ℝ) * (-(5 / 6)) ≤ ∑ u ∈ B, (μ u / 3 + 2 * ν u - 5 / 6) := by
      rw [← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun u hu => by linarith [μ0 u (BJ hu), ν0 u (BJ hu)]
    rw [← Finset.sum_filter_add_sum_filter_not J isY, ← hY, ← hB]
    linarith
  right
  have s1 : (Y.card : ℝ) * (7 / 6) ≤ ∑ u ∈ Y, (μ u / 3 + 2 * ν u + 2 * (t u * (1 - t u)) * i - 5 / 6) := by
    rw [← nsmul_eq_mul]; exact Finset.card_nsmul_le_sum _ _ _ fun u hu => (hYa u hu).2
  rw [← Finset.sum_filter_add_sum_filter_not J isY, ← hY, ← hB]
  have Y0 : (0 : ℝ) ≤ Y.card := Nat.cast_nonneg _
  set n : ℝ := (B.card : ℝ) with hn
  -- the star inequality with equal weights
  have st := star B BJ (fun _ => 1) (fun _ => zero_le_one)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul, one_pow, ← hn] at st
  by_cases hn3 : B.card = 3
  · have n3 : n = 3 := by rw [hn, hn3]; norm_num
    rw [n3] at st hcard
    have k : 3 * i - 5 / 2 ≤ ∑ u ∈ B, (μ u / 3 + 2 * ν u + 2 * (t u * (1 - t u)) * i - 5 / 6) := by
      have a : ∑ u ∈ B, (i + (2 * (t u * (1 - t u)) * i + (4 / 3) * ν u + t u ^ 2 * i - i)) ≤ ∑ u ∈ B, (μ u / 3 + 2 * ν u + 2 * (t u * (1 - t u)) * i) := by
        have : ∑ u ∈ B, (t u ^ 2 * i) ≤ ∑ u ∈ B, (μ u / 3 + (2 / 3) * ν u) := by
          rw [← Finset.sum_mul]
          have : ∑ u ∈ B, (μ u + (3 - 1) * ν u) = 3 * ∑ u ∈ B, (μ u / 3 + (2 / 3) * ν u) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
          rw [this] at st; linarith
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at this ⊢
        have e : ∑ u ∈ B, 4 / 3 * ν u + ∑ u ∈ B, 2 / 3 * ν u = ∑ u ∈ B, 2 * ν u := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
        linarith
      have b : ∑ u ∈ B, i ≤ ∑ u ∈ B, (i + (2 * (t u * (1 - t u)) * i + (4 / 3) * ν u + t u ^ 2 * i - i)) := by
        refine Finset.sum_le_sum fun u hu => ?_
        have := h2 u (BJ hu)
        have e : 2 * (t u * (1 - t u)) * i + t u ^ 2 * i - i = - ((1 - t u) ^ 2 * i) := by ring
        linarith [ν0 u (BJ hu)]
      rw [Finset.sum_const, nsmul_eq_mul, ← hn, n3] at b
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hn, n3]; linarith
    have := amgm hD i0 hi (show (0:ℝ) ≤ 1 / 3 by norm_num) (show (0:ℝ) ≤ 3 by norm_num) (show (0:ℝ) ≤ 2 by norm_num) (by norm_num)
    linarith
  have hn4 : 4 ≤ B.card := by omega
  have n4 : 4 ≤ n := by rw [hn]; exact_mod_cast hn4
  set L := B.filter low with hL
  set H := B.filter fun u => ¬ low u with hH
  have hLH : (L.card : ℝ) + H.card = n := by rw [hn]; exact_mod_cast Finset.card_filter_add_card_filter_not (s := B) low
  have L1 : L.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb =>
    hl a (BJ (mem_filter.1 ha).1) b (BJ (mem_filter.1 hb).1) (mem_filter.1 ha).2 (mem_filter.1 hb).2
  by_cases hs : B.card = 4 ∧ L.card = 1
  · -- four neighbours, one of them low
    obtain ⟨hB4, hL1⟩ := hs
    have n4' : n = 4 := by rw [hn, hB4]; norm_num
    have l1 : (L.card : ℝ) = 1 := by rw [hL1]; norm_num
    have h3 : (H.card : ℝ) = 3 := by linarith
    have sw := star B BJ (fun u => if low u then 6 else 5) (fun u => by split_ifs <;> norm_num)
    have Z : ∑ u ∈ B, (if low u then (6 : ℝ) else 5) = 21 := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← hL, ← hH, l1, h3]; norm_num
    rw [Z] at sw
    let g : ι → ℝ := fun u => if low u then 7 / 6 * ν u + (7 / 6 * t u ^ 2 + 2 * t u * (1 - t u)) * i - 5 / 6
      else 11 / 108 * μ u + 34 / 27 * ν u + (35 / 36 * t u ^ 2 + 2 * t u * (1 - t u)) * i - 5 / 6
    have hg : ∑ u ∈ B, g u ≤ ∑ u ∈ B, (μ u / 3 + 2 * ν u + 2 * (t u * (1 - t u)) * i - 5 / 6) := by
      have e : ∑ u ∈ B, (μ u / 3 + 2 * ν u + 2 * (t u * (1 - t u)) * i - 5 / 6) - ∑ u ∈ B, g u
          = 1 / 108 * (∑ u ∈ B, ((if low u then (6 : ℝ) else 5) ^ 2 * μ u + (if low u then (6 : ℝ) else 5) * (21 - if low u then (6 : ℝ) else 5) * ν u)
            - 21 * (∑ u ∈ B, (if low u then (6 : ℝ) else 5) * t u ^ 2) * i) := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [g]; split_ifs <;> ring
      linarith
    have low1 : ∀ u ∈ B, low u → 13 / 12 * i - 5 / 6 ≤ g u := by
      intro u hu hlu
      simp only [g, if_pos hlu]
      have := h2 u (BJ hu)
      have k : 0 ≤ (1 / 3 * (t u - 1 / 2) ^ 2) * i := by positivity
      nlinarith
    set gs := 11 / 108 * D + 218 / 225 * i - 5 / 6 with hgs
    have hi1 : ∀ u ∈ B, ¬ low u → min gs 0 ≤ g u := by
      intro u hu hlu
      simp only [g, if_neg hlu]
      rcases hBt u hu hlu with h | ⟨h, ht⟩
      · refine (min_le_left _ _).trans ?_
        have := h2 u (BJ hu)
        have k : 0 ≤ (25 / 108 * (t u - 28 / 25) ^ 2) * i := by positivity
        have e : (25 / 108 * (t u - 28 / 25) ^ 2) * i = 34 / 27 * ((1 - t u) ^ 2 * i) + (35 / 36 * t u ^ 2 + 2 * t u * (1 - t u)) * i - 218 / 225 * i := by ring
        rw [hgs]; linarith
      · refine (min_le_right _ _).trans ?_
        have := typeNu (g1 := 2 / 27) (g2 := 7 / 27) hD hi ht h (h2 u (BJ hu)) (h1 u (BJ hu)) (by norm_num) (by norm_num) (by norm_num)
        have k := h1 u (BJ hu)
        have e : (35 / 36 * t u ^ 2 + 2 * t u * (1 - t u)) * i = (t u ^ 2 + 2 * t u * (1 - t u)) * i - 1 / 36 * (t u ^ 2 * i) := by ring
        rw [e]; linarith
    have tot := sum_split B low g low1 hi1
    rw [← hL, ← hH, l1, h3] at tot
    rcases le_total gs 0 with h0 | h0
    · rw [min_eq_left h0] at tot
      have := amgm hD i0 hi (show (0:ℝ) ≤ 23 / 36 by norm_num) (show (0:ℝ) ≤ 399 / 100 by norm_num) (show (0:ℝ) ≤ 19 / 6 by norm_num) (by norm_num)
      rw [hgs] at tot; linarith
    · rw [min_eq_right h0] at tot
      have := amgm hD i0 hi (show (0:ℝ) ≤ 1 / 3 by norm_num) (show (0:ℝ) ≤ 13 / 12 by norm_num) (show (0:ℝ) ≤ 2 / 3 by norm_num) (by norm_num)
      linarith
  · -- the general case
    have n0 : 0 < n := by linarith
    have nn : n * (1 / n) = 1 := by field_simp
    have in0 : 0 < 1 / n := by positivity
    have in4 : 1 / n ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) n4
    set e := 1 / n with he
    let g : ι → ℝ := fun u => (1 / 3 - e) * μ u + (1 + e) * ν u + (t u ^ 2 + 2 * t u * (1 - t u)) * i - 5 / 6
    have hg : ∑ u ∈ B, g u ≤ ∑ u ∈ B, (μ u / 3 + 2 * ν u + 2 * (t u * (1 - t u)) * i - 5 / 6) := by
      have ee : ∑ u ∈ B, (μ u / 3 + 2 * ν u + 2 * (t u * (1 - t u)) * i - 5 / 6) - ∑ u ∈ B, g u
          = e * (∑ u ∈ B, (μ u + (n - 1) * ν u) - n * (∑ u ∈ B, t u ^ 2) * i) := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [g]
        linear_combination (t u ^ 2 * i - ν u) * nn
      have := mul_nonneg in0.le (sub_nonneg.2 st)
      linarith
    have low1 : ∀ u ∈ B, low u → i - 5 / 6 ≤ g u := by
      intro u hu _
      simp only [g]
      have a := mul_nonneg (show 0 ≤ 1 / 3 - e by linarith) (μ0 u (BJ hu))
      have b := mul_nonneg in0.le (ν0 u (BJ hu))
      have := h2 u (BJ hu)
      have ee : (t u ^ 2 + 2 * t u * (1 - t u)) * i = i - (1 - t u) ^ 2 * i := by ring
      rw [ee]; linarith
    set gs := (1 / 3 - e) * D + i - 5 / 6 with hgs
    have hi1 : ∀ u ∈ B, ¬ low u → min gs 0 ≤ g u := by
      intro u hu hlu
      simp only [g]
      rcases hBt u hu hlu with h | ⟨h, ht⟩
      · refine (min_le_left _ _).trans ?_
        have a := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 / 3 - e by linarith)
        have b := mul_nonneg in0.le (ν0 u (BJ hu))
        have := h2 u (BJ hu)
        have ee : (t u ^ 2 + 2 * t u * (1 - t u)) * i = i - (1 - t u) ^ 2 * i := by ring
        rw [ee, hgs]; linarith
      · refine (min_le_right _ _).trans ?_
        have := typeNu (g1 := 1 / 3 - e) (g2 := e) hD hi ht h (h2 u (BJ hu)) (h1 u (BJ hu)) (by linarith) in0.le (by ring)
        linarith
    have tot := sum_split B low g low1 hi1
    rw [← hL, ← hH] at tot
    have base := amgm hD i0 hi (show (0:ℝ) ≤ 1 / 3 by norm_num) (show (0:ℝ) ≤ 1 by norm_num) (show (0:ℝ) ≤ 2 / 3 by norm_num) (by norm_num)
    have Lc : L.card = 0 ∨ L.card = 1 := by omega
    rcases Lc with l0 | l1
    · have l0 : (L.card : ℝ) = 0 := by rw [l0]; norm_num
      have hH' : (H.card : ℝ) = n := by linarith
      rw [l0, hH'] at tot
      rcases le_total gs 0 with h0 | h0
      · rw [min_eq_left h0] at tot
        have := amgm hD i0 hi (a := (n - 2) / 3) (b := n) (s := (5 * n - 1) / 6) (by linarith) n0.le (by linarith) (by nlinarith)
        have ee : n * gs = (n - 3) / 3 * D + n * i - 5 / 6 * n := by rw [hgs]; linear_combination (-D) * nn
        rw [ee] at tot; linarith
      · rw [min_eq_right h0] at tot; linarith
    · have n5 : 5 ≤ n := by
        have : 5 ≤ B.card := by
          rcases Nat.lt_or_ge 4 B.card with h | h
          · exact h
          · exact absurd ⟨by omega, l1⟩ hs
        rw [hn]; exact_mod_cast this
      have l1 : (L.card : ℝ) = 1 := by rw [l1]; norm_num
      have hH' : (H.card : ℝ) = n - 1 := by linarith
      rw [l1, hH'] at tot
      rcases le_total gs 0 with h0 | h0
      · rw [min_eq_left h0] at tot
        have := amgm hD i0 hi (a := (n - 3 + 3 * e) / 3) (b := n) (s := (5 * n - 1) / 6) (by linarith) n0.le (by linarith) (by
          have : (n - 3 + 3 * e) / 3 * n = (n ^ 2 - 3 * n + 3) / 3 := by linear_combination nn
          rw [this]; nlinarith)
        have ee : (n - 1) * gs = (n - 4 + 3 * e) / 3 * D + (n - 1) * i - 5 / 6 * (n - 1) := by rw [hgs]; linear_combination (-D) * nn
        rw [ee] at tot; linarith
      · rw [min_eq_right h0] at tot; linarith
end BL
end LapEnergy
