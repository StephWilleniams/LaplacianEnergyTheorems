/- Triangle-free graphs: the edge expression in mathematical form, its relation to the polynomial, and the sum at a vertex. -/
import TfVertex
import TfSound

open Finset Matrix
open Kron LapEnergy

universe u

namespace Tf

/-- the multipliers at a state -/
structure Mul where (k l q r s L M Y Z w : ℝ)
noncomputable def Cell.mul (R : Par) (C : Cell) (p m : ℝ) : Mul :=
  ⟨(C.k0 + C.k1 * p) / R.Q, (C.l0 + C.l1 * p + C.l2 * m) / R.Q, (C.q0 + C.q1 * p + C.q2 * m) / R.Q, (C.r0 + C.r1 * p) / R.Q, C.s / R.Q, C.L / R.Q, C.M / R.Q, C.Y / R.Q, C.Z / R.Q, C.w / R.Q⟩

section Q
variable (pos : Bool) (p m : ℝ)
noncomputable def muT : ℝ := if pos then m + p else m
noncomputable def nuT : ℝ := if pos then m else m - p
noncomputable def DT : ℝ := if pos then m + p else m - p
end Q

/-- `e(u;v)`: `x = 1/d_u`; the state of `u` is `(p, m)`; `μv, νv, pv, Gv` belong to `v`; `h1..h4` stand for the positive parts and suprema of the written proof -/
noncomputable def eT (a b PM PN : ℝ) (pos : Bool) (g : Mul) (x p m μv νv pv Gv t h1 h2 h3 h4 : ℝ) : ℝ :=
  let D := DT pos p m
  g.w * ((muT pos p m - b * p) * x + Gv - a) + g.k * (t * (1 - t) / D - m * x) - g.l * (νv + pv * x - t ^ 2 / D) - g.q * (μv - pv * x - (1 - t) ^ 2 / D)
    - g.r * (if pos then m * (μv - pv * x) - m * (1 - t) ^ 2 / D - p / D * (2 * g.s * (1 - t) - g.s ^ 2) else m * (νv + pv * x) - m * t ^ 2 / D - -p / D * (2 * g.s * t - g.s ^ 2))
    + g.L * (h1 - PM * x) + g.M * (h2 - PN * x) + g.Y * (h3 - nuT pos p m * x) + g.Z * (h4 - muT pos p m * x)

noncomputable def Par.ar (R : Par) : ℝ := R.a / R.Q
noncomputable def Par.br (R : Par) : ℝ := R.b / R.Q
noncomputable def Par.PMr (R : Par) : ℝ := R.PM / R.Q
noncomputable def Par.PNr (R : Par) : ℝ := R.PN / R.Q

lemma side_eq (R : Par) (C : Cell) (p m : ℝ) (hQ : (R.Q : ℝ) ≠ 0) :
    let s := side rops R C p 1 m 1
    let g := C.mul R p m
    s.mu = muT C.pos p m ∧ s.nu = nuT C.pos p m ∧ s.D = DT C.pos p m ∧ s.G = R.Q * (muT C.pos p m - R.br * p) ∧ s.P = p ∧ s.PJ = p ∧ s.M = m ∧ s.H = 1 ∧ s.J = 1 ∧ s.hu = 1 ∧
      s.k = R.Q * g.k ∧ s.l = R.Q * g.l ∧ s.q = R.Q * g.q ∧ s.r = R.Q * g.r := by
  unfold side Cell.mul Par.br muT nuT DT
  cases C.pos <;> simp only [Bool.cond_true, Bool.cond_false, rops, if_true, if_false, Bool.false_eq_true, Int.ofNat_eq_natCast, Int.cast_natCast] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring1 | (field_simp; done) | (field_simp; ring)

set_option maxHeartbeats 4000000 in
lemma half_eq (R : Par) (C : Cell) (xn xd dm : ℤ) (th1 th2 th3 th4 : ℕ) (y z : ℤ) (p m : ℝ) (v : Sd ℝ) (μv νv pv Gv Dv t : ℝ) (hQ : (R.Q : ℝ) ≠ 0) (hx : (xd : ℝ) ≠ 0)
    (hD : DT C.pos p m ≠ 0) (hv : v.mu = μv ∧ v.nu = νv ∧ v.D = Dv ∧ v.G = R.Q * Gv ∧ v.PJ = pv ∧ v.hu = 1) :
    half rops R C xn xd dm th1 th2 th3 th4 y z (side rops R C p 1 m 1) v t 1 = 268435456 * R.Q ^ 3 * xd * (DT C.pos p m * Dv * eT R.ar R.br R.PMr R.PNr C.pos (C.mul R p m) (xn / xd) p m μv νv pv Gv t
      (th1 / 4096 * (t ^ 2 / DT C.pos p m - νv)) (th2 / 4096 * ((1 - t) ^ 2 / DT C.pos p m - μv))
      (th3 / 4096 * (2 * (y / 256) * (1 - t) - (y / 256) ^ 2 * (νv + dm * μv))) (th4 / 4096 * (2 * (z / 256) * t - (z / 256) ^ 2 * (μv + dm * νv)))) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := side_eq R C p m hQ
  obtain ⟨b1, b2, b3, b4, b6, b10⟩ := hv
  have g1 : (C.w : ℝ) = R.Q * (C.mul R p m).w := by simp only [Cell.mul]; field_simp
  have g2 : (C.L : ℝ) = R.Q * (C.mul R p m).L := by simp only [Cell.mul]; field_simp
  have g3 : (C.M : ℝ) = R.Q * (C.mul R p m).M := by simp only [Cell.mul]; field_simp
  have g4 : (C.Y : ℝ) = R.Q * (C.mul R p m).Y := by simp only [Cell.mul]; field_simp
  have g5 : (C.Z : ℝ) = R.Q * (C.mul R p m).Z := by simp only [Cell.mul]; field_simp
  have g6 : (C.s : ℝ) = R.Q * (C.mul R p m).s := by simp only [Cell.mul]; field_simp
  have c1 : (R.a : ℝ) = R.Q * R.ar := by unfold Par.ar; field_simp
  have c2 : (R.PM : ℝ) = R.Q * R.PMr := by unfold Par.PMr; field_simp
  have c3 : (R.PN : ℝ) = R.Q * R.PNr := by unfold Par.PNr; field_simp
  unfold half eT
  simp only [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, b1, b2, b3, b4, b6, b10]
  generalize C.mul R p m = g at *
  generalize muT C.pos p m = μ at *
  generalize nuT C.pos p m = ν at *
  generalize DT C.pos p m = D at *
  generalize R.br = b at *
  cases C.pos <;> simp only [Bool.cond_true, Bool.cond_false, rops, if_true, if_false, Bool.false_eq_true, Int.ofNat_eq_natCast] <;> push_cast <;> rw [g1, g2, g3, g4, g5, g6, c1, c2, c3] <;> field_simp <;> ring

lemma xd_pos (d : ℕ) : (0 : ℝ) < xd d := by cases d with
  | zero => simp [xd]
  | succ d => simp only [xd, Int.ofNat_eq_natCast]; push_cast; positivity
lemma x_eq {d : ℕ} : ((xn d : ℤ) : ℝ) / xd d = 1 / d := by cases d with
  | zero => simp [xn, xd]
  | succ d => simp [xn, xd]

/-- a value that the supremum `sup_y (2 y c - y² e)`, or 0, dominates -/
def Att (c e h : ℝ) : Prop := ∃ θ y : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ h ≤ θ * (2 * y * c - y ^ 2 * e)
/-- the conditions on `h1..h4` in `e(u;v)` -/
structure Hs (pos : Bool) (p m μv νv dm t h1 h2 h3 h4 : ℝ) : Prop where
  h1 : h1 ≤ max 0 (t ^ 2 / DT pos p m - νv)
  h2 : h2 ≤ max 0 ((1 - t) ^ 2 / DT pos p m - μv)
  h3 : Att (1 - t) (νv + dm * μv) h3
  h4 : Att t (μv + dm * νv) h4

/-- the conditions on an edge -/
structure Edg (R : Par) (x y : Bool) (p m p' m' t : ℝ) : Prop where
  Du : 0 < DT x p m
  Dv : 0 < DT y p' m'
  h1 : t ^ 2 ≤ muT x p m * muT y p' m'
  h2 : (1 - t) ^ 2 ≤ nuT x p m * nuT y p' m'
  g : muT x p m - R.br * p ≤ R.ar
  g' : muT y p' m' - R.br * p' ≤ R.ar

lemma th_mem {n : ℕ} (h : n ≤ 4096) : (0 : ℝ) ≤ n / 4096 ∧ (n / 4096 : ℝ) ≤ 1 :=
  ⟨by positivity, by rw [div_le_one (by norm_num)]; exact_mod_cast h⟩

set_option maxHeartbeats 2000000 in
/-- what an accepted leaf says -/
lemma F1_sound (R : Par) (Cu Cv : Cell) (d e : ℕ) (y : Lf) {p m p' m' t : ℝ} (hQ : 0 < R.Q) (he : Edg R Cu.pos Cv.pos p m p' m' t) (hy : thOK y = true)
    (hF : 0 ≤ F1 R Cu Cv d e y p m p' m' t) : ∃ h1 h2 h3 h4 h1' h2' h3' h4' : ℝ, Hs Cu.pos p m (muT Cv.pos p' m') (nuT Cv.pos p' m') ((d - 1 : ℕ) : ℝ) t h1 h2 h3 h4 ∧
      Hs Cv.pos p' m' (muT Cu.pos p m) (nuT Cu.pos p m) ((e - 1 : ℕ) : ℝ) t h1' h2' h3' h4' ∧
      0 ≤ eT R.ar R.br R.PMr R.PNr Cu.pos (Cu.mul R p m) (1 / d) p m (muT Cv.pos p' m') (nuT Cv.pos p' m') p' (muT Cv.pos p' m' - R.br * p') t h1 h2 h3 h4
        + eT R.ar R.br R.PMr R.PNr Cv.pos (Cv.mul R p' m') (1 / e) p' m' (muT Cu.pos p m) (nuT Cu.pos p m) p (muT Cu.pos p m - R.br * p) t h1' h2' h3' h4' := by
  have hQr : (0 : ℝ) < R.Q := by exact_mod_cast hQ
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, -, -, -, -⟩ := side_eq R Cu p m hQr.ne'
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, -, -, -, -⟩ := side_eq R Cv p' m' hQr.ne'
  unfold F1 Fall at hF
  simp only at hF
  rw [half_eq R Cu _ _ _ _ _ _ _ _ _ p m _ _ _ _ _ _ t hQr.ne' (xd_pos d).ne' he.Du.ne' ⟨b1, b2, b3, b4, b6, b10⟩,
    half_eq R Cv _ _ _ _ _ _ _ _ _ p' m' _ _ _ _ _ _ t hQr.ne' (xd_pos e).ne' he.Dv.ne' ⟨a1, a2, a3, a4, a6, a10⟩, x_eq, x_eq] at hF
  simp only [thOK, Bool.and_eq_true] at hy
  obtain ⟨⟨t1, t2, t3, t4⟩, s1, s2, s3, s4⟩ := hy
  have T := fun {n : ℕ} (h : Nat.ble n 4096 = true) => th_mem (Nat.le_of_ble_eq_true h)
  have pm : ∀ {θ c : ℝ}, 0 ≤ θ ∧ θ ≤ 1 → θ * c ≤ max 0 c := fun {θ c} h => by
    rcases le_total 0 c with hc | hc
    · rw [max_eq_right hc]; nlinarith [h.2]
    · rw [max_eq_left hc]; exact mul_nonpos_of_nonneg_of_nonpos h.1 hc
  refine ⟨_, _, _, _, _, _, _, _, ⟨pm (T t1), pm (T t2), ⟨_, (y.ay : ℝ) / 256, (T t3).1, (T t3).2, le_rfl⟩, ⟨_, (y.az : ℝ) / 256, (T t4).1, (T t4).2, le_rfl⟩⟩,
    ⟨pm (T s1), pm (T s2), ⟨_, (y.by' : ℝ) / 256, (T s3).1, (T s3).2, le_rfl⟩, ⟨_, (y.bz : ℝ) / 256, (T s4).1, (T s4).2, le_rfl⟩⟩, ?_⟩
  simp only [a1, a2, a3, a4, a10, b1, b2, b3, b4, b10] at hF
  have ca : (R.a : ℝ) = R.Q * R.ar := by unfold Par.ar; field_simp
  simp only [rops, Int.ofNat_eq_natCast] at hF
  push_cast at hF
  rw [ca] at hF
  have X := xd_pos d; have X' := xd_pos e
  have DD := mul_pos he.Du he.Dv
  have z1 := mul_nonneg (show 0 ≤ (y.y1 : ℝ) + y.y5 * (DT Cu.pos p m * DT Cv.pos p' m') by positivity) (sub_nonneg.2 he.h1)
  have z2 := mul_nonneg (show 0 ≤ (y.y2 : ℝ) + y.y6 * (DT Cu.pos p m * DT Cv.pos p' m') by positivity) (sub_nonneg.2 he.h2)
  have z3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) y.y3) (sub_nonneg.2 he.g)
  have z4 := mul_nonneg (Nat.cast_nonneg (α := ℝ) y.y4) (sub_nonneg.2 he.g')
  refine nonneg_of_mul_nonneg_right (a := 268435456 * R.Q ^ 3 * (xd d * xd e) * (DT Cu.pos p m * DT Cv.pos p' m')) ?_ (by positivity)
  have pos : 0 ≤ 65536 * R.Q ^ 3 * ((xd d : ℝ) * xd e) * ((((y.y1 : ℝ) + y.y5 * (DT Cu.pos p m * DT Cv.pos p' m')) * (muT Cu.pos p m * muT Cv.pos p' m' - t ^ 2))
      + ((y.y2 : ℝ) + y.y6 * (DT Cu.pos p m * DT Cv.pos p' m')) * (nuT Cu.pos p m * nuT Cv.pos p' m' - (1 - t) ^ 2) + y.y3 * (R.ar - (muT Cu.pos p m - R.br * p)) + y.y4 * (R.ar - (muT Cv.pos p' m' - R.br * p'))) :=
    mul_nonneg (by positivity) (by linarith)
  refine (add_nonneg hF pos).trans (le_of_eq ?_)
  ring
end Tf
