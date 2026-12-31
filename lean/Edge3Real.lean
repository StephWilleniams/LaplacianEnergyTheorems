/- The polynomial of the 28/19 certificate in mathematical form. -/
import Sound3b

open Finset
open Kron

namespace Edge3

noncomputable section
variable (C : Cell) (y p m : ℝ)

/-- the state of a vertex: `p = μ - ν`, `m = min μ ν`; `C.pos` says `p ≥ 0`. -/
def muR : ℝ := if C.pos then m + p else m
def nuR : ℝ := if C.pos then m else m - p
def DR : ℝ := if C.pos then m + p else m - p
/-- B on the cell -/
def BR : ℝ := ((C.b0 : ℝ) + C.b1 * p) / 200
def zeR : ℝ := ((C.z0 : ℝ) + C.z1 * p + C.z2 * m) / 200
def kaR : ℝ := (C.k : ℝ) / 200
def wR : ℝ := (C.w : ℝ) / 200
/-- `G = μ - b p`, `b = a (1 - y)`, `a = 14/19` -/
def GR : ℝ := muR C p m - 14 / 19 * (1 - y) * p
/-- `g` at a vertex with `d y = θ`; `s = 1 - 7y` -/
def gR (θ : ℝ) : ℝ := GR C y p m + (1 - 7 * y) * (1 + p * y - θ) * BR C p

/-- `e(u;v)` for a vertex with `1/d = x`, `d y = θ`. -/
def eR (x θ t z νv pv Bv : ℝ) : ℝ :=
  (1 + x) * gR C y p m θ - 14 / 19 - (1 - 7 * y) * (θ - y) * Bv + kaR C * (t * (1 - t) / DR C p m - m * x)
    + zeR C p m * (2 * z * t - z ^ 2 * (νv + pv * x) - muR C p m)
    - wR C ^ 2 * (muR C p m * p * (muR C p m + nuR C p m) * x + nuR C p m * (t * (1 - t)))

/-- `d y` at the upper end of the degree class -/
def thU : ℝ := if C.cl = 2 then 1 + p * y else if C.cl = 1 then 6 * y else y
def peelR : ℝ := 14 / 19 + (1 - 7 * y) * thU C y p * (7 / 50) - gR C y p m (thU C y p)
def lowR : ℝ := 1 + p * y - (if C.cl = 2 then 7 else if C.cl = 1 then 2 else 1) * y

/-- factor `E` (times the finite degree), and `E/d` (times the finite degree) -/
def ehR (f : Bool) (d : ℕ) : ℝ := if f then 1 + p * y else d
def XR (f : Bool) : ℝ := if f then y else 1
def thR (f : Bool) (d : ℕ) : ℝ := if f then 1 + p * y else d * y
end

lemma beq_dec (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.beq_eq]

set_option maxHeartbeats 4000000 in
lemma side_eq (C : Cell) (f : Bool) (d : ℕ) (hd : 1 ≤ d) (y p m : ℝ) :
    let s := side rops C f d p 1 m 1 y 1
    let D := DR C p m
    let E := ehR y p f d
    let X := XR y f
    (s.A0 = 760000 * (D * ((E + X) * gR C y p m (thR y p f d) - E * (14 / 19 + zeR C p m * muR C p m)
        - X * (kaR C * m + wR C ^ 2 * (muR C p m * p * (muR C p m + nuR C p m))))) ∧
      s.At = 760000 * (E * (kaR C - wR C ^ 2 * nuR C p m * D)) ∧ s.ZE = 760000 * (D * zeR C p m * E) ∧
      s.ZX = 760000 * (D * zeR C p m * X) ∧ s.cost = (1 - 7 * y) * (thR y p f d - y) * E * D) ∧
    (s.De = D * E ∧ s.pDe = p * D * E ∧ s.nDe = nuR C p m * D * E) ∧
    (s.one = 1 ∧ s.mu = muR C p m ∧ s.nu = nuR C p m ∧ s.D = D ∧ s.Dmu = D * muR C p m ∧ s.Dnu = D * nuR C p m) ∧
    (s.peel = 3800 * peelR C y p m ∧ s.low = lowR C y p ∧ s.lf = 3800 * (D * (14 / 19 + m - gR C y p m (thU C y p))) ∧
      s.lv = 3800 * ((1 - 7 * y) * (thU C y p - y) * (7 / 50) - gR C y p m (thU C y p))) := by
  have hd' : ((d - 1 : ℕ) : ℝ) = d - 1 := by rw [Nat.cast_sub hd]; simp
  unfold side
  simp only [beq_dec]
  unfold DR ehR XR thR gR GR peelR lowR thU gR GR muR nuR BR zeR kaR wR
  cases C.pos <;> cases f <;> by_cases h2 : C.cl = 2 <;> by_cases h1 : C.cl = 1 <;>
    simp only [h1, h2, if_true, if_false, decide_true, decide_false, Bool.cond_true, Bool.cond_false, rops, Bool.false_eq_true,
      Int.cast_natCast, hd', OfNat.ofNat_ne_one, OfNat.one_ne_ofNat] <;>
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> push_cast <;> ring

lemma eR_mul (C : Cell) (y p m x θ t z νv pv Bv E X : ℝ) (hD : DR C p m ≠ 0) (hX : X = E * x) :
    DR C p m * E * eR C y p m x θ t z νv pv Bv
      = DR C p m * ((E + X) * gR C y p m θ - E * (14 / 19 + zeR C p m * muR C p m)
          - X * (kaR C * m + wR C ^ 2 * (muR C p m * p * (muR C p m + nuR C p m))))
        - (1 - 7 * y) * (θ - y) * E * DR C p m * Bv + E * (kaR C - wR C ^ 2 * nuR C p m * DR C p m) * (t * (1 - t))
        + DR C p m * zeR C p m * (2 * z * t * E - z ^ 2 * (νv * E + pv * X)) := by
  subst hX
  unfold eR
  generalize DR C p m = D at *
  generalize gR C y p m θ = g
  generalize zeR C p m = ze
  generalize muR C p m = mu
  generalize nuR C p m = nu
  field_simp; ring

/-- the constraints with their multipliers -/
noncomputable def Con (Cu Cv : Cell) (y t mu p mv q : ℝ) (Y : ℕ → ℝ) : ℝ :=
  (Y 0 + Y 2 * (DR Cu p mu * DR Cv q mv)) * (muR Cu p mu * muR Cv q mv - t ^ 2)
  + (Y 1 + Y 3 * (DR Cu p mu * DR Cv q mv)) * (nuR Cu p mu * nuR Cv q mv - (1 - t) ^ 2)
  + Y 4 * peelR Cu y p mu + Y 5 * peelR Cv y q mv + Y 6 * lowR Cu y p + Y 7 * lowR Cv y q
  + (if Cu.cl = 0 then Y 8 * (t * (1 - t) - muR Cu p mu * nuR Cu p mu)
      + Y 9 * (DR Cu p mu * (14 / 19 + mu - gR Cu y p mu (thU Cu y p))
        + DR Cu p mu * ((1 - 7 * y) * (thU Cv y q - y) * (7 / 50) - gR Cv y q mv (thU Cv y q)) - t * (1 - t)) else 0)

set_option maxHeartbeats 2000000 in
lemma F1_eq (Cu Cv : Cell) (fu : Bool) (du : ℕ) (fv : Bool) (dv : ℕ) (hdu : 1 ≤ du) (hdv : 1 ≤ dv)
    (y t mu p mv q zu zv xu xv : ℝ) (Y : ℕ → ℝ) (hDu : DR Cu p mu ≠ 0) (hDv : DR Cv q mv ≠ 0)
    (hxu : XR y fu = ehR y p fu du * xu) (hxv : XR y fv = ehR y q fv dv * xv) :
    F1 Cu Cv fu du fv dv y t mu p mv q zu zv Y
      = 3112960000 * ((DR Cu p mu * ehR y p fu du) * (DR Cv q mv * ehR y q fv dv)
          * (eR Cu y p mu xu (thR y p fu du) t (zu / 64) (nuR Cv q mv) q (BR Cv q)
            + eR Cv y q mv xv (thR y q fv dv) t (zv / 64) (nuR Cu p mu) p (BR Cu p) + 2 * wR Cu * wR Cv * t ^ 3))
        - 760000 * (du * dv) * Con Cu Cv y t mu p mv q Y := by
  have e1 := eR_mul Cu y p mu xu (thR y p fu du) t (zu / 64) (nuR Cv q mv) q (BR Cv q) (ehR y p fu du) (XR y fu) hDu hxu
  have e2 := eR_mul Cv y q mv xv (thR y q fv dv) t (zv / 64) (nuR Cu p mu) p (BR Cu p) (ehR y q fv dv) (XR y fv) hDv hxv
  have e : (DR Cu p mu * ehR y p fu du) * (DR Cv q mv * ehR y q fv dv)
          * (eR Cu y p mu xu (thR y p fu du) t (zu / 64) (nuR Cv q mv) q (BR Cv q)
            + eR Cv y q mv xv (thR y q fv dv) t (zv / 64) (nuR Cu p mu) p (BR Cu p) + 2 * wR Cu * wR Cv * t ^ 3)
      = (DR Cv q mv * ehR y q fv dv) * (DR Cu p mu * ehR y p fu du * eR Cu y p mu xu (thR y p fu du) t (zu / 64) (nuR Cv q mv) q (BR Cv q))
        + (DR Cu p mu * ehR y p fu du) * (DR Cv q mv * ehR y q fv dv * eR Cv y q mv xv (thR y q fv dv) t (zv / 64) (nuR Cu p mu) p (BR Cu p))
        + (DR Cu p mu * ehR y p fu du) * (DR Cv q mv * ehR y q fv dv) * (2 * wR Cu * wR Cv * t ^ 3) := by ring
  rw [e, e1, e2]
  clear e e1 e2
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨a6, a7, a8⟩, ⟨a9, a10, a11, a12, a13, a14⟩, a15, a16, a17, a18⟩ := side_eq Cu fu du hdu y p mu
  obtain ⟨⟨b1, b2, b3, b4, b5⟩, ⟨b6, b7, b8⟩, ⟨b9, b10, b11, b12, b13, b14⟩, b15, b16, b17, b18⟩ := side_eq Cv fv dv hdv y q mv
  have f1 : ∀ f, fac rops f (1 : ℝ) = 1 := by intro f; cases f <;> simp [fac, rops]
  have hmn : (bif Cu.pos then DR Cu p mu * nuR Cu p mu else DR Cu p mu * muR Cu p mu) = muR Cu p mu * nuR Cu p mu := by
    unfold DR muR nuR; cases Cu.pos <;> simp; ring
  have hbu : (Cu.b0 : ℝ) + Cu.b1 * p = 200 * BR Cu p := by unfold BR; ring
  have hbv : (Cv.b0 : ℝ) + Cv.b1 * q = 200 * BR Cv q := by unfold BR; ring
  have hbu' : (Cu.b0 : ℝ) = 200 * BR Cu p - Cu.b1 * p := by linarith
  have hbv' : (Cv.b0 : ℝ) = 200 * BR Cv q - Cv.b1 * q := by linarith
  have hwu : (Cu.w : ℝ) = 200 * wR Cu := by unfold wR; ring
  have hwv : (Cv.w : ℝ) = 200 * wR Cv := by unfold wR; ring
  have hdd : ((Int.ofNat (Nat.mul du dv) : ℤ) : ℝ) = du * dv := by
    show (((du * dv : ℕ) : ℤ) : ℝ) = _; push_cast; ring
  unfold F1 Fall
  rw [f1, f1]
  unfold F half
  rw [beq_dec]
  simp only [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, b1, b2, b3, b4, b5, b6, b7, b8, b9,
    b10, b11, b12, b13, b14, b15, b16, b18]
  rw [hmn]
  unfold Con
  by_cases h0 : Cu.cl = 0
  · simp only [h0, if_true, decide_true, Bool.cond_true, rops]
    push_cast
    rw [hbu', hbv', hwu, hwv]
    have hdd' : ((Nat.mul du dv : ℕ) : ℝ) = du * dv := by show ((du * dv : ℕ) : ℝ) = _; push_cast; ring
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast, hdd']
    ring
  · simp only [h0, if_false, decide_false, Bool.cond_false, rops]
    push_cast
    rw [hbu', hbv', hwu, hwv]
    have hdd' : ((Nat.mul du dv : ℕ) : ℝ) = du * dv := by show ((du * dv : ℕ) : ℝ) = _; push_cast; ring
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast, hdd']
    ring
end Edge3
