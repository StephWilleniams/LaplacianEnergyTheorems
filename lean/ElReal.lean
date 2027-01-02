/- The edge inequality of the elementary proof over the reals. -/
import ElSound
import BdReal

open Finset
open Kron

namespace El

section Quantities
variable (k : Con) (C : Cell) (c m : ℝ)
/-- `p = j - c`, `|p|`, `μ`, `ν`, `G = μ - b p` of a state; `m = min(μ, ν)` -/
noncomputable def pR : ℝ := C.j - c
noncomputable def apR : ℝ := if C.pos then pR C c else -pR C c
noncomputable def muR : ℝ := if C.pos then m + pR C c else m
noncomputable def nuR : ℝ := if C.pos then m else m - pR C c
noncomputable def GR : ℝ := muR C c m - k.B / k.Q * pR C c
/-- the penalty, the bound for `G`, the multipliers κ, λ, r, ζ, the kernel -/
noncomputable def deR : ℝ := C.de / k.Q
noncomputable def kaR : ℝ := (C.k0 + C.k1 * m) / k.Q
noncomputable def laR : ℝ := (C.l0 + C.l1 * m) / k.Q
noncomputable def rR : ℝ := (C.r0 + C.r1 * m) / k.Q
noncomputable def zeR : ℝ := (C.z0 + C.z1 * m) / k.Q
noncomputable def KR (C C' : Cell) : ℝ := (dot k.th C.w C'.w : ℤ) / k.Q

/-- `e(u;v)` of the proof; `d` is the degree of `u`, `de'` the penalty of `v`, `z = z_uv` -/
noncomputable def eR (d de' z νv pv t : ℝ) : ℝ :=
  let D := m + apR C c
  (1 + 1 / d) * (GR k C c m + (C.j - d) * deR k C) - k.A / k.Q - (d - 1) * de' + kaR k C m * (t * (1 - t) / D - m / d)
    - laR k C m * (νv + pv / d - t ^ 2 / D) - rR k C m * (m * (νv + pv / d) - m * t ^ 2 / D - apR C c / D * (t - 1 / 4))
    - zeR k C m * (muR C c m - 2 * z * t + z ^ 2 * (νv + pv / d))
    - KR k C C * (muR C c m * pR C c * (muR C c m + nuR C c m) / d + nuR C c m * (t * (1 - t)))

/-- `d D e(u;v)` without the terms that contain the state of `v` or `z` -/
noncomputable def alR (d de' t : ℝ) : ℝ :=
  let D := m + apR C c
  D * ((d + 1) * (GR k C c m + (C.j - d) * deR k C) - k.A / k.Q * d - d * (d - 1) * de' - kaR k C m * m - d * (zeR k C m * muR C c m)
    - KR k C C * (muR C c m * pR C c * (muR C c m + nuR C c m) + d * nuR C c m * (t * (1 - t))))
    + d * (kaR k C m * (t * (1 - t)) + (laR k C m + rR k C m * m) * t ^ 2 + rR k C m * apR C c * (t - 1 / 4))
end Quantities

lemma eR_mul (k : Con) (C : Cell) (c m d de' z νv pv t : ℝ) (h : m + apR C c ≠ 0) (hd : d ≠ 0) :
    d * (m + apR C c) * eR k C c m d de' z νv pv t = alR k C c m d de' t
      - (m + apR C c) * (laR k C m + rR k C m * m + z ^ 2 * zeR k C m) * (d * νv + pv) + 2 * d * z * zeR k C m * t * (m + apR C c) := by
  unfold eR alR
  generalize apR C c = x at *
  generalize GR k C c m = G
  generalize muR C c m = mu
  generalize nuR C c m = nu
  generalize kaR k C m = ka
  generalize laR k C m = la
  generalize rR k C m = r
  generalize zeR k C m = ze
  generalize KR k C C = K
  generalize deR k C = de
  generalize (k.A : ℝ) / k.Q = a
  simp only
  field_simp
  ring

/-- interpolation in the degree of one end, with fixed numbers `z` -/
lemma deg_interp (k : Con) (C C' : Cell) (c m m' d d' d1 d2 z z' t : ℝ) (hd1 : 0 < d1) (h1 : d1 ≤ d) (h2 : d ≤ d2)
    (hde : 0 ≤ deR k C + deR k C')
    (e1 : 0 ≤ eR k C c m d1 (deR k C') z (nuR C' c m') (pR C' c) t + eR k C' c m' d' (deR k C) z' (nuR C c m) (pR C c) t + 2 * KR k C C' * t ^ 3)
    (e2 : 0 ≤ eR k C c m d2 (deR k C') z (nuR C' c m') (pR C' c) t + eR k C' c m' d' (deR k C) z' (nuR C c m) (pR C c) t + 2 * KR k C C' * t ^ 3) :
    0 ≤ eR k C c m d (deR k C') z (nuR C' c m') (pR C' c) t + eR k C' c m' d' (deR k C) z' (nuR C c m) (pR C c) t + 2 * KR k C C' * t ^ 3 := by
  rcases h1.eq_or_lt with rfl | h1
  · exact e1
  have h12 : 0 < d2 - d1 := by linarith
  have d0 : 0 < d := by linarith
  have d20 : 0 < d2 := by linarith
  refine nonneg_of_mul_nonneg_right (a := (d2 - d1) * d) ?_ (by positivity)
  generalize hX : eR k C' c m' d' (deR k C) z' (nuR C c m) (pR C c) t + 2 * KR k C C' * t ^ 3 = X at *
  rw [add_assoc, hX] at e1 e2 ⊢
  have key : (d2 - d1) * d * (eR k C c m d (deR k C') z (nuR C' c m') (pR C' c) t + X)
      = (d2 - d) * d1 * (eR k C c m d1 (deR k C') z (nuR C' c m') (pR C' c) t + X)
        + (d - d1) * d2 * (eR k C c m d2 (deR k C') z (nuR C' c m') (pR C' c) t + X)
        + (deR k C + deR k C') * ((d - d1) * (d2 - d) * (d2 - d1)) := by
    unfold eR
    generalize muR C c m = mu
    generalize nuR C c m = nu
    generalize kaR k C m = ka
    generalize laR k C m = la
    generalize rR k C m = r
    generalize zeR k C m = ze
    generalize KR k C C = K
    generalize deR k C = de
    generalize deR k C' = de'
    generalize (k.A : ℝ) / k.Q = a
    generalize GR k C c m = G
    simp only
    generalize t * (1 - t) / (m + apR C c) = x1
    generalize m * t ^ 2 / (m + apR C c) = x4
    generalize t ^ 2 / (m + apR C c) = x2
    generalize apR C c / (m + apR C c) = x5
    field_simp
    ring
  rw [key]
  have := mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 h2)
  have p1 := mul_nonneg (mul_nonneg (sub_nonneg.2 h2) hd1.le) e1
  have p2 := mul_nonneg (mul_nonneg (sub_nonneg.2 h1.le) d20.le) e2
  have p3 := mul_nonneg hde (mul_nonneg this h12.le)
  linarith

set_option maxHeartbeats 2000000 in
lemma side_eq (k : Con) (C : Cell) (d de z : ℤ) (c m t : ℝ) (hQ : (k.Q : ℝ) ≠ 0) :
    let s := side rops k C d de z c 1 m 1 t 1
    s.al = 4 * k.Q * alR k C c m d (de / k.Q) t ∧ s.be = 4096 * k.Q * ((m + apR C c) * (laR k C m + rR k C m * m + (z / 64) ^ 2 * zeR k C m)) ∧
    s.D = m + apR C c ∧ s.nx = (m + apR C c) * nuR C c m ∧ s.px = (m + apR C c) * pR C c ∧ s.zn = k.Q * zeR k C m ∧
    s.mu = muR C c m ∧ s.nu = nuR C c m ∧ s.G = k.Q * GR k C c m := by
  have k1 : (C.k0 : ℝ) + C.k1 * m = k.Q * kaR k C m := by unfold kaR; field_simp
  have k2 : (C.l0 : ℝ) + C.l1 * m = k.Q * laR k C m := by unfold laR; field_simp
  have k3 : (C.r0 : ℝ) + C.r1 * m = k.Q * rR k C m := by unfold rR; field_simp
  have k4 : (C.z0 : ℝ) + C.z1 * m = k.Q * zeR k C m := by unfold zeR; field_simp
  have k5 : ((dot k.th C.w C.w : ℤ) : ℝ) = k.Q * KR k C C := by unfold KR; field_simp
  have k6 : (C.de : ℝ) = k.Q * deR k C := by unfold deR; field_simp
  obtain ⟨de', hde⟩ : ∃ x : ℝ, (de : ℝ) / k.Q = x := ⟨_, rfl⟩
  have k7 : (de : ℝ) = k.Q * de' := by rw [← hde]; field_simp
  obtain ⟨a, ha⟩ : ∃ x : ℝ, (k.A : ℝ) / k.Q = x := ⟨_, rfl⟩
  have k8 : (k.A : ℝ) = k.Q * a := by rw [← ha]; field_simp
  obtain ⟨b, hb⟩ : ∃ x : ℝ, (k.B : ℝ) / k.Q = x := ⟨_, rfl⟩
  have k9 : (k.B : ℝ) = k.Q * b := by rw [← hb]; field_simp
  unfold side alR GR
  rw [hde, ha, hb]
  generalize kaR k C m = ka at *
  generalize laR k C m = la at *
  generalize rR k C m = r at *
  generalize zeR k C m = ze at *
  generalize KR k C C = K at *
  generalize deR k C = de1 at *
  cases h : C.pos <;> simp only [apR, muR, nuR, pR, h, if_true, if_false, Bool.false_eq_true, Bool.cond_true, Bool.cond_false, rops] <;>
    simp only [mul_one, one_mul, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_ofNat, Int.cast_one, Int.cast_zero, Int.cast_natCast, k1, k2, k3, k4, k5, k6, k7, k8, k9] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring1

set_option maxHeartbeats 2000000 in
lemma F1_eq (k : Con) (Cu Cv : Cell) (d d' zu zv : ℤ) (c mu mv t y1 y2 y3 y4 y5 y6 : ℝ) (hQ : (k.Q : ℝ) ≠ 0)
    (hu : mu + apR Cu c ≠ 0) (hv : mv + apR Cv c ≠ 0) (hd : (d : ℝ) ≠ 0) (hd' : (d' : ℝ) ≠ 0) :
    F1 k Cu Cv d d' zu zv c mu mv t y1 y2 y3 y4 y5 y6 = (4 * k.Q * d * d' : ℝ) * (4096 * ((mu + apR Cu c) * (mv + apR Cv c) *
      (eR k Cu c mu d (deR k Cv) (zu / 64) (nuR Cv c mv) (pR Cv c) t + eR k Cv c mv d' (deR k Cu) (zv / 64) (nuR Cu c mu) (pR Cu c) t + 2 * KR k Cu Cv * t ^ 3))
      - (y1 + y5 * ((mu + apR Cu c) * (mv + apR Cv c))) * (muR Cu c mu * muR Cv c mv - t ^ 2)
      - (y2 + y6 * ((mu + apR Cu c) * (mv + apR Cv c))) * (nuR Cu c mu * nuR Cv c mv - (1 - t) ^ 2)
      - y3 * (Cu.bd / k.Q - GR k Cu c mu) - y4 * (Cv.bd / k.Q - GR k Cv c mv)) := by
  have e1 := eR_mul k Cu c mu d (deR k Cv) (zu / 64) (nuR Cv c mv) (pR Cv c) t hu hd
  have e2 := eR_mul k Cv c mv d' (deR k Cu) (zv / 64) (nuR Cu c mu) (pR Cu c) t hv hd'
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := side_eq k Cu d Cv.de zu c mu t hQ
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := side_eq k Cv d' Cu.de zv c mv t hQ
  have k5 : ((dot k.th Cu.w Cv.w : ℤ) : ℝ) = k.Q * KR k Cu Cv := by unfold KR; field_simp
  obtain ⟨Bu, hBu⟩ : ∃ x : ℝ, (Cu.bd : ℝ) / k.Q = x := ⟨_, rfl⟩
  have k7 : (Cu.bd : ℝ) = k.Q * Bu := by rw [← hBu]; field_simp
  obtain ⟨Bv, hBv⟩ : ∃ x : ℝ, (Cv.bd : ℝ) / k.Q = x := ⟨_, rfl⟩
  have k8 : (Cv.bd : ℝ) = k.Q * Bv := by rw [← hBv]; field_simp
  unfold F1 Fall F
  simp only [a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9]
  rw [hBu, hBv]
  simp only [rops]
  push_cast
  rw [k5, k7, k8]
  rw [show (Cv.de : ℝ) / k.Q = deR k Cv from rfl, show (Cu.de : ℝ) / k.Q = deR k Cu from rfl]
  generalize eR k Cu c mu d (deR k Cv) (zu / 64) (nuR Cv c mv) (pR Cv c) t = E1 at *
  generalize eR k Cv c mv d' (deR k Cu) (zv / 64) (nuR Cu c mu) (pR Cu c) t = E2 at *
  generalize alR k Cu c mu d (deR k Cv) t = al at *
  generalize alR k Cv c mv d' (deR k Cu) t = al' at *
  linear_combination (-(4 * 4096 * k.Q * d' * (mv + apR Cv c)) : ℝ) * e1 + (-(4 * 4096 * k.Q * d * (mu + apR Cu c)) : ℝ) * e2

/-- Lemma H for two hand cells -/
lemma hand_EI (k : Con) (C C' : Cell) (c m m' d d' t : ℝ) (a b : ℝ) (ha : (k.A : ℝ) / k.Q = a) (hb : (k.B : ℝ) / k.Q = b) (a45 : a = 4 / 5)
    (hp : C.pos = false) (hp' : C'.pos = false) (pc : pR C c ≤ 0) (pc' : pR C' c ≤ 0) (m0 : 0 ≤ m) (m0' : 0 ≤ m') (ma : m ≤ a) (ma' : m' ≤ a)
    (d0 : 0 < d) (d0' : 0 < d') (hd : a * d ≤ (d + 1) * b) (hd' : a * d' ≤ (d' + 1) * b)
    (Du : 0 < m + apR C c) (Dv : 0 < m' + apR C' c)
    (de0 : deR k C = 0) (de0' : deR k C' = 0) (ka : kaR k C m = 1) (ka' : kaR k C' m' = 1) (la : laR k C m = 0) (la' : laR k C' m' = 0)
    (r : rR k C m = 0) (r' : rR k C' m' = 0) (ze : zeR k C m = 0) (ze' : zeR k C' m' = 0)
    (K : KR k C C = 0) (K' : KR k C' C' = 0) (KK : KR k C C' = 0)
    (h1 : t ^ 2 ≤ muR C c m * muR C' c m') (h2 : (1 - t) ^ 2 ≤ nuR C c m * nuR C' c m') (z z' : ℝ) :
    0 ≤ eR k C c m d (deR k C') z (nuR C' c m') (pR C' c) t + eR k C' c m' d' (deR k C) z' (nuR C c m) (pR C c) t + 2 * KR k C C' * t ^ 3 := by
  have H := Bdg.lemmaH (a := a) (mu := m) (mv := m') (Pu := -pR C c) (Pv := -pR C' c) (t := t) (by rw [a45]; norm_num) (by rw [a45]; norm_num) m0 m0'
    (by linarith) (by linarith) (by simpa [apR, hp] using Du) (by simpa [apR, hp'] using Dv) ma ma'
    (by simpa [muR, hp, hp'] using h1) (by simpa [nuR, hp, hp', sub_eq_add_neg] using h2)
  have key : ∀ (C : Cell) (m d x : ℝ), C.pos = false → pR C c ≤ 0 → 0 < d → a * d ≤ (d + 1) * b →
      m + a * (-pR C c) - a + x ≤ (1 + 1 / d) * (m - b * pR C c) - a + 1 * (x - m / d) := by
    intro C m d x _ hp d0 hd
    have : a ≤ (1 + 1 / d) * b := by
      have e : (1 + 1 / d) * b = (d + 1) * b / d := by field_simp
      rw [e, le_div_iff₀ d0]; exact hd
    have := mul_le_mul_of_nonneg_right this (neg_nonneg.2 hp)
    have e : (1 + 1 / d) * (m - b * pR C c) - a + 1 * (x - m / d) = m + (1 + 1 / d) * b * (-pR C c) - a + x := by ring
    rw [e]; linarith
  have q1 := key C m d (t * (1 - t) / (m + -pR C c)) hp pc d0 hd
  have q2 := key C' m' d' (t * (1 - t) / (m' + -pR C' c)) hp' pc' d0' hd'
  simp only [eR, ka, ka', la, la', r, r', ze, ze', K, K', KK, de0, de0', GR, ha, hb]
  simp only [apR, muR, hp, hp', Bool.false_eq_true, if_false, mul_zero, add_zero, zero_mul, sub_zero]
  linarith
end El
