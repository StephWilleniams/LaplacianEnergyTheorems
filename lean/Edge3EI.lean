/- The edge inequality (EI) of the 28/19 theorem for actual degrees, from an accepted root box. -/
import Edge3Real

open Finset
open Kron

namespace Edge3

/-- `α/d + β - γ d ≥ 0` on an interval, if it holds at the end points and `γ ≥ 0`. -/
lemma between {A B γ d0 d1 d : ℝ} (h0 : 0 < d0) (hγ : 0 ≤ γ) (h1 : d0 ≤ d) (h2 : d ≤ d1)
    (e0 : 0 ≤ A / d0 + B - γ * d0) (e1 : 0 ≤ A / d1 + B - γ * d1) : 0 ≤ A / d + B - γ * d := by
  have d0' : 0 < d := lt_of_lt_of_le h0 h1
  have d1' : 0 < d1 := lt_of_lt_of_le d0' h2
  have key : ∀ x : ℝ, 0 < x → A / x + B - γ * x = (A + B * x - γ * x ^ 2) / x := fun x hx => by field_simp
  rw [key _ h0] at e0; rw [key _ d1'] at e1; rw [key _ d0']
  have e0 := (by have := mul_nonneg e0 h0.le; rwa [div_mul_cancel₀ _ h0.ne'] at this : 0 ≤ A + B * d0 - γ * d0 ^ 2)
  have e1 := (by have := mul_nonneg e1 d1'.le; rwa [div_mul_cancel₀ _ d1'.ne'] at this : 0 ≤ A + B * d1 - γ * d1 ^ 2)
  refine div_nonneg ?_ d0'.le
  rcases eq_or_lt_of_le (h1.trans h2) with h | h
  · have : d = d0 := le_antisymm (h ▸ h2) h1
    rw [this]; exact e0
  · have hc : (d1 - d0) * (A + B * d - γ * d ^ 2)
        = (d1 - d) * (A + B * d0 - γ * d0 ^ 2) + (d - d0) * (A + B * d1 - γ * d1 ^ 2) + γ * ((d1 - d0) * (d1 - d) * (d - d0)) := by ring
    have : 0 ≤ (d1 - d0) * (A + B * d - γ * d ^ 2) := by
      rw [hc]
      have q1 := mul_nonneg (sub_nonneg.2 h2) e0
      have q2 := mul_nonneg (sub_nonneg.2 h1) e1
      have q3 := mul_nonneg hγ (mul_nonneg (mul_nonneg (sub_nonneg.2 h.le) (sub_nonneg.2 h2)) (sub_nonneg.2 h1))
      linarith
    exact nonneg_of_mul_nonneg_right this (sub_pos.2 h)

lemma eR_form (C : Cell) (y p m t z νv pv Bv : ℝ) : ∃ A B : ℝ, ∀ d : ℝ, 0 < d →
    eR C y p m (1 / d) (d * y) t z νv pv Bv = A / d + B - (1 - 7 * y) * y * (BR C p + Bv) * d := by
  refine ⟨GR C y p m + (1 - 7 * y) * (1 + p * y) * BR C p - kaR C * m - zeR C p m * z ^ 2 * pv
      - wR C ^ 2 * (muR C p m * p * (muR C p m + nuR C p m)),
    GR C y p m + (1 - 7 * y) * (1 + p * y - y) * BR C p - 14 / 19 + (1 - 7 * y) * y * Bv + kaR C * (t * (1 - t) / DR C p m)
      + zeR C p m * (2 * z * t - z ^ 2 * νv - muR C p m) - wR C ^ 2 * (nuR C p m * (t * (1 - t))), fun d hd => ?_⟩
  unfold eR gR
  field_simp; ring

/-- the end points of a degree class as real numbers -/
noncomputable def dEnd (y p : ℝ) (o : Bool × ℕ) : ℝ := if o.1 then (1 + p * y) / y else o.2

/-- real degrees in a class -/
def InCl (cl : ℕ) (y p d : ℝ) : Prop :=
  d * y ≤ 1 + p * y ∧ ((cl = 0 ∧ d = 1) ∨ (cl = 1 ∧ 2 ≤ d ∧ d ≤ 6) ∨ (cl = 2 ∧ 7 ≤ d))

/-- 5.1: it is enough to look at the end points of the degree class. -/
lemma ends {cl : ℕ} {y p d : ℝ} (hy : 0 < y) (hd : InCl cl y p d) {A B γ : ℝ} (hγ : 0 ≤ γ)
    (h : ∀ o ∈ opts cl, 0 ≤ A / dEnd y p o + B - γ * dEnd y p o) : 0 ≤ A / d + B - γ * d := by
  obtain ⟨h1, ⟨rfl, rfl⟩ | ⟨rfl, h2, h3⟩ | ⟨rfl, h2⟩⟩ := hd
  · have := h (false, 1) (by simp [opts]); simpa [dEnd] using this
  · have a := h (false, 2) (by simp [opts])
    have b := h (false, 6) (by simp [opts])
    simp only [dEnd, Bool.false_eq_true, if_false] at a b
    exact between (by norm_num) hγ (by push_cast; exact h2) (by push_cast; exact h3) a b
  · have a := h (false, 7) (by simp [opts])
    have b := h (true, 1) (by simp [opts])
    simp only [dEnd, Bool.false_eq_true, if_false, if_true] at a b
    exact between (by norm_num) hγ (by push_cast; exact h2) (by rw [le_div_iff₀ hy]; exact h1) a b

lemma opts_prop {cl : ℕ} {y p d : ℝ} (hy : 0 < y) (hd : InCl cl y p d) {o : Bool × ℕ} (ho : o ∈ opts cl) :
    1 ≤ o.2 ∧ 0 < ehR y p o.1 o.2 ∧ 0 < dEnd y p o ∧ XR y o.1 = ehR y p o.1 o.2 * (1 / dEnd y p o) ∧
      thR y p o.1 o.2 = dEnd y p o * y := by
  obtain ⟨h1, h⟩ := hd
  have hd0 : 0 < d := by rcases h with ⟨-, rfl⟩ | ⟨-, h2, -⟩ | ⟨-, h2⟩ <;> linarith
  have hE : 0 < 1 + p * y := lt_of_lt_of_le (mul_pos hd0 hy) h1
  have fin : ∀ n : ℕ, 1 ≤ n → 1 ≤ n ∧ 0 < ehR y p false n ∧ 0 < dEnd y p (false, n) ∧
      XR y false = ehR y p false n * (1 / dEnd y p (false, n)) ∧ thR y p false n = dEnd y p (false, n) * y := by
    intro n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨hn, ?_, ?_, ?_, ?_⟩ <;> simp only [ehR, dEnd, XR, thR, Bool.false_eq_true, if_false]
    · exact this
    · exact this
    · field_simp
  have full : (1 : ℕ) ≤ 1 ∧ 0 < ehR y p true 1 ∧ 0 < dEnd y p (true, 1) ∧
      XR y true = ehR y p true 1 * (1 / dEnd y p (true, 1)) ∧ thR y p true 1 = dEnd y p (true, 1) * y := by
    refine ⟨le_refl _, ?_, ?_, ?_, ?_⟩ <;> simp only [ehR, dEnd, XR, thR, if_true]
    · exact hE
    · exact div_pos hE hy
    · rw [one_div_div, ← mul_div_assoc, mul_comm, mul_div_assoc, div_self hE.ne', mul_one]
    · field_simp
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp only [opts, List.mem_cons, List.not_mem_nil, or_false] at ho
  · subst ho; exact fin 1 (le_refl _)
  · rcases ho with rfl | rfl
    · exact fin 2 (by norm_num)
    · exact fin 6 (by norm_num)
  · rcases ho with rfl | rfl
    · exact fin 7 (by norm_num)
    · exact full

lemma thU_ge {C : Cell} {y p d : ℝ} (hy : 0 < y) (hd : InCl C.cl y p d) : d * y ≤ thU C y p := by
  obtain ⟨h1, ⟨h, rfl⟩ | ⟨h, h2, h3⟩ | ⟨h, h2⟩⟩ := hd <;> unfold thU <;> rw [h] <;> norm_num
  · exact mul_le_mul_of_nonneg_right h3 hy.le
  · exact h1

lemma gR_anti {C : Cell} {y p m θ θ' : ℝ} (hs : 0 ≤ 1 - 7 * y) (hB : 0 ≤ BR C p) (h : θ ≤ θ') :
    gR C y p m θ' ≤ gR C y p m θ := by
  unfold gR
  have := mul_nonneg (mul_nonneg hs hB) (sub_nonneg.2 h)
  linarith

/-- **(EI)** for actual degrees. `u` is the end that is a leaf, if there is one. -/
lemma EI_acc {Cu Cv : Cell} (hacc : ∀ {y t mu p mv q : ℝ}, InB y t mu p mv q (rootBx Cu Cv) → Conc Cu Cv y t mu p mv q)
    {y t mu p mv q d d' : ℝ} (hy : 0 < y) (hy' : y ≤ 1 / 7) (hB : InB y t mu p mv q (rootBx Cu Cv))
    (hu : InCl Cu.cl y p d) (hv : InCl Cv.cl y q d')
    (Du : 0 < DR Cu p mu) (Dv : 0 < DR Cv q mv) (Bu : 0 ≤ BR Cu p) (Bv : 0 ≤ BR Cv q)
    (c1 : t ^ 2 ≤ muR Cu p mu * muR Cv q mv) (c2 : (1 - t) ^ 2 ≤ nuR Cu p mu * nuR Cv q mv)
    (pu : gR Cu y p mu (d * y) ≤ 14 / 19 + (1 - 7 * y) * (d * y) * (7 / 50))
    (pv : gR Cv y q mv (d' * y) ≤ 14 / 19 + (1 - 7 * y) * (d' * y) * (7 / 50))
    (leaf1 : Cu.cl = 0 → muR Cu p mu * nuR Cu p mu ≤ t * (1 - t))
    (leaf2 : Cu.cl = 0 → gR Cu y p mu (d * y) + gR Cv y q mv (d' * y) + t * (1 - t) / DR Cu p mu - mu
      ≤ 14 / 19 + (1 - 7 * y) * (d' * y - y) * (7 / 50)) :
    ∃ zu zv : ℝ, 0 ≤ zu ∧ 0 ≤ zv ∧
      0 ≤ eR Cu y p mu (1 / d) (d * y) t zu (nuR Cv q mv) q (BR Cv q)
        + eR Cv y q mv (1 / d') (d' * y) t zv (nuR Cu p mu) p (BR Cu p) + 2 * wR Cu * wR Cv * t ^ 3 := by
  have hs : 0 ≤ 1 - 7 * y := by linarith
  obtain ⟨zu, zv, zu0, zv0, H⟩ := hacc hB
  refine ⟨zu / 64, zv / 64, by positivity, by positivity, ?_⟩
  -- all constraints hold
  have tu := thU_ge hy hu
  have tv := thU_ge hy hv
  have gu := gR_anti (m := mu) hs Bu tu
  have gv := gR_anti (m := mv) hs Bv tv
  have mu1 := mul_nonneg hs (sub_nonneg.2 tu)
  have mv1 := mul_nonneg hs (sub_nonneg.2 tv)
  have Pu : 0 ≤ peelR Cu y p mu := by unfold peelR; linarith
  have Pv : 0 ≤ peelR Cv y q mv := by unfold peelR; linarith
  have low : ∀ {C : Cell} {p d : ℝ}, InCl C.cl y p d → 0 ≤ lowR C y p := by
    intro C p d h
    obtain ⟨h1, ⟨h, rfl⟩ | ⟨h, h2, h3⟩ | ⟨h, h2⟩⟩ := h <;> unfold lowR <;> rw [h] <;> norm_num
    · linarith
    · nlinarith
    · nlinarith
  have Lu := low hu
  have Lv := low hv
  have con : ∀ Y : ℕ → ℝ, (∀ i, 0 ≤ Y i) → 0 ≤ Con Cu Cv y t mu p mv q Y := by
    intro Y hY
    have DD := mul_nonneg Du.le Dv.le
    have k1 := mul_nonneg (add_nonneg (hY 0) (mul_nonneg (hY 2) DD)) (sub_nonneg.2 c1)
    have k2 := mul_nonneg (add_nonneg (hY 1) (mul_nonneg (hY 3) DD)) (sub_nonneg.2 c2)
    have k3 := mul_nonneg (hY 4) Pu
    have k4 := mul_nonneg (hY 5) Pv
    have k5 := mul_nonneg (hY 6) Lu
    have k6 := mul_nonneg (hY 7) Lv
    have k7 : 0 ≤ (if Cu.cl = 0 then Y 8 * (t * (1 - t) - muR Cu p mu * nuR Cu p mu)
      + Y 9 * (DR Cu p mu * (14 / 19 + mu - gR Cu y p mu (thU Cu y p))
        + DR Cu p mu * ((1 - 7 * y) * (thU Cv y q - y) * (7 / 50) - gR Cv y q mv (thU Cv y q)) - t * (1 - t)) else 0) := by
      split_ifs with h0
      · refine add_nonneg (mul_nonneg (hY 8) (sub_nonneg.2 (leaf1 h0))) (mul_nonneg (hY 9) ?_)
        have l2 := leaf2 h0
        have hh : t * (1 - t) = DR Cu p mu * (t * (1 - t) / DR Cu p mu) := by field_simp
        rw [hh, ← mul_add, ← mul_sub]
        refine mul_nonneg Du.le ?_
        linarith
      · exact le_refl _
    unfold Con; linarith
  -- the inequality at the end points
  have E : ∀ ou ∈ opts Cu.cl, ∀ ov ∈ opts Cv.cl,
      0 ≤ eR Cu y p mu (1 / dEnd y p ou) (dEnd y p ou * y) t (zu / 64) (nuR Cv q mv) q (BR Cv q)
        + eR Cv y q mv (1 / dEnd y q ov) (dEnd y q ov * y) t (zv / 64) (nuR Cu p mu) p (BR Cu p) + 2 * wR Cu * wR Cv * t ^ 3 := by
    intro ou ho ov ho'
    obtain ⟨Y, hY, hF⟩ := H ou ho ov ho'
    obtain ⟨a1, a2, a3, a4, a5⟩ := opts_prop hy hu ho
    obtain ⟨b1, b2, b3, b4, b5⟩ := opts_prop hy hv ho'
    rw [F1_eq Cu Cv ou.1 ou.2 ov.1 ov.2 a1 b1 y t mu p mv q zu zv _ _ Y Du.ne' Dv.ne' a4 b4, a5, b5] at hF
    have k := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) ou.2) (Nat.cast_nonneg (α := ℝ) ov.2)) (con Y hY)
    refine nonneg_of_mul_nonneg_right (a := (DR Cu p mu * ehR y p ou.1 ou.2) * (DR Cv q mv * ehR y q ov.1 ov.2)) ?_ (by positivity)
    linarith
  obtain ⟨A, B, hA⟩ := eR_form Cu y p mu t (zu / 64) (nuR Cv q mv) q (BR Cv q)
  obtain ⟨A', B', hA'⟩ := eR_form Cv y q mv t (zv / 64) (nuR Cu p mu) p (BR Cu p)
  have pos : ∀ {cl : ℕ} {p d : ℝ}, InCl cl y p d → 0 < d := by
    intro cl p d h
    obtain ⟨-, ⟨-, rfl⟩ | ⟨-, h2, -⟩ | ⟨-, h2⟩⟩ := h <;> linarith
  have γ0 : 0 ≤ (1 - 7 * y) * y * (BR Cu p + BR Cv q) := mul_nonneg (mul_nonneg hs hy.le) (add_nonneg Bu Bv)
  have γ1 : 0 ≤ (1 - 7 * y) * y * (BR Cv q + BR Cu p) := by rw [add_comm]; exact γ0
  -- first the degree of u, then the degree of v
  have s1 : ∀ ov ∈ opts Cv.cl, 0 ≤ eR Cu y p mu (1 / d) (d * y) t (zu / 64) (nuR Cv q mv) q (BR Cv q)
        + eR Cv y q mv (1 / dEnd y q ov) (dEnd y q ov * y) t (zv / 64) (nuR Cu p mu) p (BR Cu p) + 2 * wR Cu * wR Cv * t ^ 3 := by
    intro ov ho'
    have := ends hy hu (A := A) (B := B + eR Cv y q mv (1 / dEnd y q ov) (dEnd y q ov * y) t (zv / 64) (nuR Cu p mu) p (BR Cu p)
      + 2 * wR Cu * wR Cv * t ^ 3) γ0 (fun ou ho => by
        have := E ou ho ov ho'
        rw [hA _ (opts_prop hy hu ho).2.2.1] at this; linarith)
    rw [hA _ (pos hu)]; linarith
  have := ends hy hv (A := A') (B := B' + eR Cu y p mu (1 / d) (d * y) t (zu / 64) (nuR Cv q mv) q (BR Cv q)
      + 2 * wR Cu * wR Cv * t ^ 3) γ1 (fun ov ho' => by
        have := s1 ov ho'
        rw [hA' _ (opts_prop hy hv ho').2.2.1] at this; linarith)
  rw [hA' _ (pos hv)]; linarith
end Edge3
#print axioms Edge3.EI_acc
