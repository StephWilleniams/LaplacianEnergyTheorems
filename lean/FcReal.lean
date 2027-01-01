/- Fractional-part theorem with a general constant `a = Ac/1000`: the edge inequality over the reals. This is a copy of Edge2Real.lean with `a` in place of 4/5. -/
import FcSound

open Finset
open Kron

namespace EdgeC


section Quantities
variable (a b : ℝ) (C : Cell) (φ m : ℝ)

/-- For a vertex with p = k - φ (k = 0: p < 0; k ≥ 1: p > 0) and m = min(μ, ν). -/
noncomputable def pR : ℝ := C.k - φ
noncomputable def muR : ℝ := if C.k = 0 then m else m + (C.k - φ)
noncomputable def nuR : ℝ := if C.k = 0 then m + φ else m
noncomputable def apR : ℝ := if C.k = 0 then φ else C.k - φ
noncomputable def GR : ℝ := m + (if C.k = 0 then b * φ else (1 - b) * (C.k - φ))
noncomputable def lin (f : ℤ × ℤ) : ℝ := ((f.1 : ℝ) + f.2 * m) / 1024
/-- `K_{uv} = ∑_g w_g(u) w_g(v)` -/
noncomputable def KR (C C' : Cell) (m m' : ℝ) : ℝ :=
  ((dotW C.w C'.w Prod.fst Prod.fst : ℤ) + (dotW C.w C'.w Prod.snd Prod.fst : ℤ) * m
    + (dotW C.w C'.w Prod.fst Prod.snd : ℤ) * m' + (dotW C.w C'.w Prod.snd Prod.snd : ℤ) * (m * m')) / 1048576
/-- the multipliers r_l vanish unless k = 0 -/
noncomputable def rR (f : ℤ × ℤ) : ℝ := if C.k = 0 then lin m f else 0

/-- `e(u;v)` of the proof, `x = 1/d_u` -/
noncomputable def eR (x νv pv t : ℝ) : ℝ :=
  let D := m + apR C φ
  GR b C φ m * (1 + x) - a + lin m (C.ka0, C.ka1) * (t * (1 - t) / D - m * x)
    - lin m (C.la0, C.la1) * (νv + pv * x - t ^ 2 / D)
    - (rR C m C.r1 * (m * (νv + pv * x) - m * t ^ 2 / D - apR C φ / D * (2 * 0 * t - 0 ^ 2))
      + rR C m C.r2 * (m * (νv + pv * x) - m * t ^ 2 / D - apR C φ / D * (2 * (3 / 20) * t - (3 / 20) ^ 2))
      + rR C m C.r3 * (m * (νv + pv * x) - m * t ^ 2 / D - apR C φ / D * (2 * (3 / 10) * t - (3 / 10) ^ 2))
      + rR C m C.r4 * (m * (νv + pv * x) - m * t ^ 2 / D - apR C φ / D * (2 * (1 / 2) * t - (1 / 2) ^ 2)))
    - KR C C m m * (x * (muR C φ m * pR C φ * (muR C φ m + nuR C φ m)) + nuR C φ m * (t * (1 - t)))
end Quantities

/-- `D e(u;v)` without the terms that contain the state of `v` -/
noncomputable def alR (a b : ℝ) (C : Cell) (φ m x t : ℝ) : ℝ :=
  let D := m + apR C φ
  D * (GR b C φ m * (1 + x) - a - lin m (C.ka0, C.ka1) * (m * x)) + lin m (C.ka0, C.ka1) * (t * (1 - t))
    + lin m (C.la0, C.la1) * t ^ 2
    + (rR C m C.r1 * (m * t ^ 2 + apR C φ * (2 * 0 * t - 0 ^ 2))
      + rR C m C.r2 * (m * t ^ 2 + apR C φ * (2 * (3 / 20) * t - (3 / 20) ^ 2))
      + rR C m C.r3 * (m * t ^ 2 + apR C φ * (2 * (3 / 10) * t - (3 / 10) ^ 2))
      + rR C m C.r4 * (m * t ^ 2 + apR C φ * (2 * (1 / 2) * t - (1 / 2) ^ 2)))
    - KR C C m m * D * (x * (muR C φ m * pR C φ * (muR C φ m + nuR C φ m)) + nuR C φ m * (t * (1 - t)))
noncomputable def beR (C : Cell) (φ m : ℝ) : ℝ :=
  (lin m (C.la0, C.la1) + (rR C m C.r1 + rR C m C.r2 + rR C m C.r3 + rR C m C.r4) * m) * (m + apR C φ)

lemma eR_mul (a b : ℝ) (C : Cell) (φ m x νv pv t : ℝ) (h : m + apR C φ ≠ 0) :
    (m + apR C φ) * eR a b C φ m x νv pv t = alR a b C φ m x t - beR C φ m * (νv + pv * x) := by
  unfold eR alR beR
  generalize apR C φ = a1 at *
  generalize KR C C m m = K
  generalize GR b C φ m = G
  generalize lin m (C.ka0, C.ka1) = ka
  generalize lin m (C.la0, C.la1) = la
  generalize rR C m C.r1 = r1
  generalize rR C m C.r2 = r2
  generalize rR C m C.r3 = r3
  generalize rR C m C.r4 = r4
  simp only
  field_simp
  ring

lemma dotW_comm (f g : ℤ × ℤ → ℤ) : ∀ l l' : List (ℤ × ℤ), dotW l l' f g = dotW l' l g f
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: l, b :: l' => by simp only [dotW]; rw [dotW_comm f g l l', mul_comm]

lemma beq0 (C : Cell) : Nat.beq C.k 0 = decide (C.k = 0) := rfl

set_option maxHeartbeats 1000000 in
lemma side_eq (C : Cell) (B Ac X : ℤ) (φ m t : ℝ) :
    let s := side rops C B Ac X φ 1 m 1 t 1
    s.al = 6291456000 * alR (Ac / 1000) (B / 1000) C φ m (X / 6) t ∧ s.be = 1024 * beR C φ m ∧ s.D = m + apR C φ ∧
    s.nx = (m + apR C φ) * nuR C φ m ∧ s.px = (m + apR C φ) * pR C φ ∧ s.mu = muR C φ m ∧ s.nu = nuR C φ m ∧
    s.G = 1000 * GR (B / 1000) C φ m := by
  unfold side
  rw [beq0]
  have hc := dotW_comm Prod.snd Prod.fst C.w C.w
  by_cases h : C.k = 0
  · simp only [alR, beR, KR, hc, rR, lin, GR, apR, muR, nuR, pR, h, if_true, decide_true, Bool.cond_true, tR, rops]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring
  · simp only [alR, beR, KR, hc, rR, lin, GR, apR, muR, nuR, pR, h, if_false, decide_false, Bool.cond_false, tR, rops]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring

lemma F1_eq (Cu Cv : Cell) (B Ac Xu Xv : ℤ) (φ mu mv t y1 y2 y3 y4 : ℝ) (hu : mu + apR Cu φ ≠ 0) (hv : mv + apR Cv φ ≠ 0) :
    F1 Cu Cv B Ac Xu Xv φ mu mv t y1 y2 y3 y4 = 6291456000 * ((mu + apR Cu φ) * (mv + apR Cv φ) *
      (eR (Ac / 1000) (B / 1000) Cu φ mu (Xu / 6) (nuR Cv φ mv) (pR Cv φ) t + eR (Ac / 1000) (B / 1000) Cv φ mv (Xv / 6) (nuR Cu φ mu) (pR Cu φ) t
        + 2 * KR Cu Cv mu mv * t ^ 3)
      - y1 / 1024 * (muR Cu φ mu * muR Cv φ mv - t ^ 2) - y2 / 1024 * (nuR Cu φ mu * nuR Cv φ mv - (1 - t) ^ 2)
      - y3 / 1024 * (Ac / 1000 - GR (B / 1000) Cu φ mu) - y4 / 1024 * (Ac / 1000 - GR (B / 1000) Cv φ mv)) := by
  have e1 := eR_mul (Ac / 1000) (B / 1000) Cu φ mu (Xu / 6) (nuR Cv φ mv) (pR Cv φ) t hu
  have e2 := eR_mul (Ac / 1000) (B / 1000) Cv φ mv (Xv / 6) (nuR Cu φ mu) (pR Cu φ) t hv
  have e : (mu + apR Cu φ) * (mv + apR Cv φ) *
      (eR (Ac / 1000) (B / 1000) Cu φ mu (Xu / 6) (nuR Cv φ mv) (pR Cv φ) t + eR (Ac / 1000) (B / 1000) Cv φ mv (Xv / 6) (nuR Cu φ mu) (pR Cu φ) t
        + 2 * KR Cu Cv mu mv * t ^ 3)
      = (mv + apR Cv φ) * ((mu + apR Cu φ) * eR (Ac / 1000) (B / 1000) Cu φ mu (Xu / 6) (nuR Cv φ mv) (pR Cv φ) t)
        + (mu + apR Cu φ) * ((mv + apR Cv φ) * eR (Ac / 1000) (B / 1000) Cv φ mv (Xv / 6) (nuR Cu φ mu) (pR Cu φ) t)
        + (mu + apR Cu φ) * (mv + apR Cv φ) * (2 * KR Cu Cv mu mv * t ^ 3) := by ring
  rw [e, e1, e2]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := side_eq Cu B Ac Xu φ mu t
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := side_eq Cv B Ac Xv φ mv t
  unfold F1 Fall F
  simp only [a1, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5, b6, b7, b8]
  simp only [KR, rops]
  push_cast
  ring
end EdgeC
