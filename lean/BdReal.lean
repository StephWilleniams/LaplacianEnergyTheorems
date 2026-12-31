/- The edge inequality for bounded mean degree in mathematical form, and Lemma H. -/
import BdSound

open Finset
open Kron

namespace Bdg

section Quantities
variable (a b Q : ℝ) (C : Cell) (p m : ℝ)
/-- the state of an end is `p`, `m = min(μ, ν)`; `C.pos` tells the sign of `p` -/
noncomputable def apR : ℝ := if C.pos then p else -p
noncomputable def muR : ℝ := if C.pos then m + p else m
noncomputable def nuR : ℝ := if C.pos then m else m - p
noncomputable def GR : ℝ := m + (if C.pos then (1 - b) * p else b * (-p))
/-- the multipliers κ, λ, q, r -/
noncomputable def kaR : ℝ := (C.k0 + C.k1 * p) / Q
noncomputable def laR : ℝ := (C.l0 + C.l1 * p + C.l2 * m) / Q
noncomputable def qR : ℝ := (C.q0 + C.q1 * p + C.q2 * m) / Q
noncomputable def rR : ℝ := (C.r0 + C.r1 * p) / Q

/-- `e(u;v)` of the proof; `d`, `d'` are the degrees of `u`, `v` -/
noncomputable def eR (d d' μv νv pv t : ℝ) : ℝ :=
  let D := m + apR C p
  GR b C p m * (1 + 1 / d) - a + kaR Q C p * (t * (1 - t) / D - m / d) - laR Q C p m * (νv + pv / d - t ^ 2 / D)
    - qR Q C p m * (μv + (d' - 1 - pv) / d - (1 - t) ^ 2 / D)
    - rR Q C p * (m * (νv + pv / d) - m * t ^ 2 / D - apR C p / D * (2 * (C.s / Q) * t - (C.s / Q) ^ 2))

/-- `d D e(u;v)` without the terms that contain the state of `v` -/
noncomputable def alR (d t : ℝ) : ℝ :=
  let D := m + apR C p
  D * (GR b C p m * (d + 1) - a * d - kaR Q C p * m) + d * (kaR Q C p * (t * (1 - t)) + laR Q C p m * t ^ 2
    + qR Q C p m * (1 - t) ^ 2 + rR Q C p * (m * t ^ 2 + apR C p * (2 * (C.s / Q) * t - (C.s / Q) ^ 2)))
end Quantities

lemma eR_mul (a b Q : ℝ) (C : Cell) (p m d d' μv νv pv t : ℝ) (h : m + apR C p ≠ 0) (hd : d ≠ 0) :
    d * (m + apR C p) * eR a b Q C p m d d' μv νv pv t = alR a b Q C p m d t
      - (m + apR C p) * (laR Q C p m + rR Q C p * m) * (d * νv + pv) - (m + apR C p) * qR Q C p m * (d * μv + (d' - 1) - pv) := by
  unfold eR alR
  generalize apR C p = x at *
  generalize GR b C p m = G
  generalize kaR Q C p = ka
  generalize laR Q C p m = la
  generalize qR Q C p m = q
  generalize rR Q C p = r
  generalize (C.s : ℝ) / Q = s
  simp only
  field_simp
  ring

/-- interpolation in the degree of one end: `d (e(u;v) + e(v;u))` is a concave quadratic function of `d = d_u` -/
lemma deg_interp (a b Q : ℝ) (C C' : Cell) (p m p' m' d d' d1 d2 t : ℝ) (hd1 : 0 < d1) (h1 : d1 ≤ d) (h2 : d ≤ d2) (hd' : 0 < d')
    (hq : 0 ≤ qR Q C' p' m')
    (e1 : 0 ≤ eR a b Q C p m d1 d' (muR C' p' m') (nuR C' p' m') p' t + eR a b Q C' p' m' d' d1 (muR C p m) (nuR C p m) p t)
    (e2 : 0 ≤ eR a b Q C p m d2 d' (muR C' p' m') (nuR C' p' m') p' t + eR a b Q C' p' m' d' d2 (muR C p m) (nuR C p m) p t) :
    0 ≤ eR a b Q C p m d d' (muR C' p' m') (nuR C' p' m') p' t + eR a b Q C' p' m' d' d (muR C p m) (nuR C p m) p t := by
  rcases h1.eq_or_lt with rfl | h1
  · exact e1
  have h12 : 0 < d2 - d1 := by linarith
  have d0 : 0 < d := by linarith
  have d20 : 0 < d2 := by linarith
  refine nonneg_of_mul_nonneg_right (a := (d2 - d1) * d) ?_ (by positivity)
  have key : (d2 - d1) * d * (eR a b Q C p m d d' (muR C' p' m') (nuR C' p' m') p' t + eR a b Q C' p' m' d' d (muR C p m) (nuR C p m) p t)
      = (d2 - d) * d1 * (eR a b Q C p m d1 d' (muR C' p' m') (nuR C' p' m') p' t + eR a b Q C' p' m' d' d1 (muR C p m) (nuR C p m) p t)
        + (d - d1) * d2 * (eR a b Q C p m d2 d' (muR C' p' m') (nuR C' p' m') p' t + eR a b Q C' p' m' d' d2 (muR C p m) (nuR C p m) p t)
        + qR Q C' p' m' / d' * ((d - d1) * (d2 - d) * (d2 - d1)) := by
    unfold eR
    generalize kaR Q C p = ka
    generalize laR Q C p m = la
    generalize qR Q C p m = q
    generalize rR Q C p = r
    generalize GR b C p m = G
    generalize kaR Q C' p' = ka'
    generalize laR Q C' p' m' = la'
    generalize qR Q C' p' m' = q'
    generalize rR Q C' p' = r'
    generalize GR b C' p' m' = G'
    simp only
    generalize t * (1 - t) / (m + apR C p) = x1
    generalize m * t ^ 2 / (m + apR C p) = x4
    generalize (1 - t) ^ 2 / (m + apR C p) = x3
    generalize t ^ 2 / (m + apR C p) = x2
    generalize apR C p / (m + apR C p) = x5
    generalize t * (1 - t) / (m' + apR C' p') = z1
    generalize m' * t ^ 2 / (m' + apR C' p') = z4
    generalize (1 - t) ^ 2 / (m' + apR C' p') = z3
    generalize t ^ 2 / (m' + apR C' p') = z2
    generalize apR C' p' / (m' + apR C' p') = z5
    field_simp
    ring
  rw [key]
  have := mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 h2)
  have p1 := mul_nonneg (mul_nonneg (sub_nonneg.2 h2) hd1.le) e1
  have p2 := mul_nonneg (mul_nonneg (sub_nonneg.2 h1.le) d20.le) e2
  have p3 := mul_nonneg (div_nonneg hq hd'.le) (mul_nonneg this h12.le)
  linarith

set_option maxHeartbeats 1000000 in
lemma side_eq (C : Cell) (n Q d : ℤ) (a b p m t : ℝ) (hQ : (Q : ℝ) ≠ 0) (ha : a * (3 * n - 2) = 2 * n) (hb : b * (3 * n - 2) = 2 * n - 2) :
    let s := side rops C n Q d p 1 m 1 t 1
    let e : ℝ := 3 * n - 2
    s.al = e * Q ^ 3 * alR a b Q C p m d t ∧ s.be = Q * ((m + apR C p) * (laR Q C p m + rR Q C p * m)) ∧
    s.ga = Q * ((m + apR C p) * qR Q C p m) ∧ s.D = m + apR C p ∧
    s.nx = (m + apR C p) * nuR C p m ∧ s.mx = (m + apR C p) * muR C p m ∧ s.px = (m + apR C p) * p ∧ s.hx = m + apR C p ∧
    s.mu = muR C p m ∧ s.nu = nuR C p m ∧ s.G = e * GR b C p m := by
  have k1 : (C.k0 : ℝ) + C.k1 * p = Q * kaR Q C p := by unfold kaR; field_simp
  have k2 : (C.l0 : ℝ) + C.l1 * p + C.l2 * m = Q * laR Q C p m := by unfold laR; field_simp
  have k3 : (C.q0 : ℝ) + C.q1 * p + C.q2 * m = Q * qR Q C p m := by unfold qR; field_simp
  have k4 : (C.r0 : ℝ) + C.r1 * p = Q * rR Q C p := by unfold rR; field_simp
  obtain ⟨s, hs⟩ : ∃ s : ℝ, (C.s : ℝ) / Q = s := ⟨_, rfl⟩
  have k5 : (C.s : ℝ) = Q * s := by rw [← hs]; field_simp
  unfold side alR
  rw [hs]
  generalize kaR Q C p = ka at *
  generalize laR Q C p m = la at *
  generalize qR Q C p m = q at *
  generalize rR Q C p = r at *
  cases h : C.pos <;> simp only [apR, GR, muR, nuR, h, if_true, if_false, Bool.false_eq_true, Bool.cond_true, Bool.cond_false, rops] <;>
    simp only [mul_one, one_mul, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_ofNat, Int.cast_one, Int.cast_zero, k1, k2, k3, k4, k5]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | trivial
      | ring1
      | linear_combination p * hb
      | linear_combination ((Q:ℝ) ^ 3 * (m - p) * d) * ha + ((Q:ℝ) ^ 3 * (m - p) * (d + 1) * p) * hb
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | trivial
      | ring1
      | linear_combination p * hb
      | linear_combination ((Q:ℝ) ^ 3 * (m + p) * d) * ha + ((Q:ℝ) ^ 3 * (m + p) * (d + 1) * p) * hb

set_option maxHeartbeats 1000000 in
lemma F1_eq (Cu Cv : Cell) (n Q d d' : ℤ) (a b pu mu pv mv t y1 y2 y3 y4 y5 y6 : ℝ) (hQ : (Q : ℝ) ≠ 0) (ha : a * (3 * n - 2) = 2 * n)
    (hb : b * (3 * n - 2) = 2 * n - 2) (hu : mu + apR Cu pu ≠ 0) (hv : mv + apR Cv pv ≠ 0) (hd : (d : ℝ) ≠ 0) (hd' : (d' : ℝ) ≠ 0) :
    F1 Cu Cv n Q d d' pu mu pv mv t y1 y2 y3 y4 y5 y6 = (d * d' * (3 * n - 2) * Q ^ 3 : ℝ) * (4096 * ((mu + apR Cu pu) * (mv + apR Cv pv) *
      (eR a b Q Cu pu mu d d' (muR Cv pv mv) (nuR Cv pv mv) pv t + eR a b Q Cv pv mv d' d (muR Cu pu mu) (nuR Cu pu mu) pu t))
      - (y1 + y5 * ((mu + apR Cu pu) * (mv + apR Cv pv))) * (muR Cu pu mu * muR Cv pv mv - t ^ 2)
      - (y2 + y6 * ((mu + apR Cu pu) * (mv + apR Cv pv))) * (nuR Cu pu mu * nuR Cv pv mv - (1 - t) ^ 2)
      - y3 * (a - GR b Cu pu mu) - y4 * (a - GR b Cv pv mv)) := by
  have e1 := eR_mul a b Q Cu pu mu d d' (muR Cv pv mv) (nuR Cv pv mv) pv t hu hd
  have e2 := eR_mul a b Q Cv pv mv d' d (muR Cu pu mu) (nuR Cu pu mu) pu t hv hd'
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := side_eq Cu n Q d a b pu mu t hQ ha hb
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := side_eq Cv n Q d' a b pv mv t hQ ha hb
  unfold F1 Fall F
  simp only [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11]
  simp only [rops]
  push_cast
  generalize eR a b Q Cu pu mu d d' (muR Cv pv mv) (nuR Cv pv mv) pv t = E1 at *
  generalize eR a b Q Cv pv mv d' d (muR Cu pu mu) (nuR Cu pu mu) pu t = E2 at *
  generalize alR a b Q Cu pu mu d t = al at *
  generalize alR a b Q Cv pv mv d' t = al' at *
  linear_combination (-(4096 * d' * (3 * n - 2) * Q ^ 3 * (mv + apR Cv pv)) : ℝ) * e1 + (-(4096 * d * (3 * n - 2) * Q ^ 3 * (mu + apR Cu pu)) : ℝ) * e2
    + (d * d' * Q ^ 3 * (y3 + y4) : ℝ) * ha

set_option maxHeartbeats 1000000 in
/-- **Lemma H**, the core inequality. -/
lemma lemmaH {a mu mv Pu Pv t : ℝ} (ha : 1 / 2 ≤ a) (ha1 : a < 1) (m0 : 0 ≤ mu) (m0' : 0 ≤ mv) (P0 : 0 ≤ Pu) (P0' : 0 ≤ Pv)
    (hu : 0 < mu + Pu) (hv : 0 < mv + Pv) (mua : mu ≤ a) (mva : mv ≤ a)
    (h1 : t ^ 2 ≤ mu * mv) (h2 : (1 - t) ^ 2 ≤ (mu + Pu) * (mv + Pv)) :
    0 ≤ (mu + a * Pu - a + t * (1 - t) / (mu + Pu)) + (mv + a * Pv - a + t * (1 - t) / (mv + Pv)) := by
  set S := (mu + Pu) + (mv + Pv) with hS
  set X := mu + mv with hX
  have S0 : 0 < S := by linarith
  have X0 : 0 ≤ X := by linarith
  have hX2 : (2 * t) ^ 2 ≤ X ^ 2 := by nlinarith [sq_nonneg (mu - mv)]
  have hS2 : (2 * (1 - t)) ^ 2 ≤ S ^ 2 := by nlinarith [sq_nonneg ((mu + Pu) - (mv + Pv))]
  obtain ⟨x1, x2⟩ := abs_le.1 (abs_le_of_sq_le_sq hX2 X0)
  obtain ⟨s1, s2⟩ := abs_le.1 (abs_le_of_sq_le_sq hS2 S0.le)
  have hta : t ^ 2 ≤ a ^ 2 := h1.trans (by nlinarith)
  obtain ⟨t1, t2⟩ := abs_le.1 (abs_le_of_sq_le_sq hta (by linarith))
  have e : t * (1 - t) / (mu + Pu) + t * (1 - t) / (mv + Pv) = t * (1 - t) * S / ((mu + Pu) * (mv + Pv)) := by
    rw [hS]; field_simp; ring
  have Y0 : 0 < (mu + Pu) * (mv + Pv) := mul_pos hu hv
  suffices 0 ≤ (1 - a) * X + a * S - 2 * a + t * (1 - t) * S / ((mu + Pu) * (mv + Pv)) by rw [← e] at this; rw [hS, hX] at this; linarith
  rcases le_total t 0 with ht | ht
  · have q : t * S / (1 - t) ≤ t * (1 - t) * S / ((mu + Pu) * (mv + Pv)) := by
      rw [div_le_div_iff₀ (by linarith) Y0]
      have := mul_nonneg (mul_nonneg (neg_nonneg.2 ht) S0.le) (sub_nonneg.2 h2)
      linarith
    have q2 : t * S / (1 - t) = S * (t / (1 - t)) := by ring
    have q3 : -a ≤ t / (1 - t) := by rw [le_div_iff₀ (by linarith)]; nlinarith
    have q4 := mul_nonneg (show 0 ≤ S - 2 * (1 - t) by linarith) (show 0 ≤ a + t / (1 - t) by linarith)
    have q5 : 2 * (1 - t) * (t / (1 - t)) = 2 * t := by
      have : 1 - t ≠ 0 := by linarith
      field_simp
    have q6 := mul_nonneg (show 0 ≤ X + 2 * t by linarith) (show 0 ≤ 1 - a by linarith)
    rw [q2] at q
    linarith
  · have t3 : 0 ≤ t * (1 - t) := mul_nonneg ht (by linarith)
    have q : 4 * (t * (1 - t)) / S ≤ t * (1 - t) * S / ((mu + Pu) * (mv + Pv)) := by
      rw [div_le_div_iff₀ S0 Y0]
      have := mul_nonneg t3 (sq_nonneg ((mu + Pu) - (mv + Pv)))
      nlinarith
    have q6 := mul_nonneg (show 0 ≤ X - 2 * t by linarith) (show 0 ≤ 1 - a by linarith)
    suffices 0 ≤ (a * S ^ 2 - (2 * a - 2 * (1 - a) * t) * S + 4 * (t * (1 - t))) / S by
      have e2 : (a * S ^ 2 - (2 * a - 2 * (1 - a) * t) * S + 4 * (t * (1 - t))) / S = a * S - (2 * a - 2 * (1 - a) * t) + 4 * (t * (1 - t)) / S := by
        field_simp
      rw [e2] at this; linarith
    refine div_nonneg ?_ S0.le
    rcases le_total ((1 + a) * t) a with c | c
    · -- t ≤ a/(1+a)
      have w1 : 0 ≤ S - 2 * (1 - t) := by linarith
      have w0 := mul_nonneg (show 0 ≤ a by linarith) w1
      have w2 := mul_nonneg w1 (show 0 ≤ a * S - 2 * t by linarith)
      have w3 := mul_nonneg (mul_nonneg ht S0.le) (show 0 ≤ 1 - a by linarith)
      linarith
    · rcases le_total 1 ((1 + a) * t) with c' | c'
      · have w1 : 0 ≤ S - 2 * t := by linarith
        have w0 := mul_nonneg (show 0 ≤ a by linarith) w1
        have w2 := mul_nonneg w1 (show 0 ≤ a * S - 2 * (1 - t) by linarith)
        have w3 := mul_nonneg (show 0 ≤ 1 - a by linarith) S0.le
        linarith
      · have w : (a - (1 - a) * t) ^ 2 ≤ 4 * a * (t * (1 - t)) := by
          have e3 : (1 + a) * (4 * a * (t * (1 - t)) - (a - (1 - a) * t) ^ 2) = 4 * a ^ 2 * (1 - (1 + a) * t)
              + (a ^ 2 + 4 * a - 1) * ((1 + a) * t - a) + (1 + a) * (((1 + a) * t - a) * (1 - (1 + a) * t)) := by ring
          have w3 := mul_nonneg (show 0 ≤ 4 * a ^ 2 by positivity) (sub_nonneg.2 c')
          have w4 := mul_nonneg (show 0 ≤ a ^ 2 + 4 * a - 1 by nlinarith) (sub_nonneg.2 c)
          have w5 := mul_nonneg (show 0 ≤ 1 + a by linarith) (mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 c'))
          have := nonneg_of_mul_nonneg_right (a := 1 + a) (by rw [e3]; linarith) (by linarith)
          linarith
        have : 0 ≤ (a * S - (a - (1 - a) * t)) ^ 2 + (4 * a * (t * (1 - t)) - (a - (1 - a) * t) ^ 2) := by
          have := sq_nonneg (a * S - (a - (1 - a) * t)); linarith
        refine nonneg_of_mul_nonneg_right (a := a) ?_ (by linarith)
        linarith
end Bdg
