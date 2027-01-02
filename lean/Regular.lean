/- The cubic inequality for regular graphs: `k (1-s)(1-2s) ≤ δ (δ+s)(δ+2s)`. -/
import MatrixFacts
import KumarPragada

open Matrix Finset

universe u

namespace LapEnergy

section
variable {δ s : ℝ}

/-- one variable: `r` is the common value of the two diagonal entries -/
lemma cubic_one (hδ : 0 < δ) (hs : 0 ≤ s) (hs1 : s ≤ 1 / 2) {r f : ℝ} (hf : 0 ≤ f) (hfr : f ≤ r) (hf1 : f ≤ 1) :
    (1 - s) * (1 - 2 * s) - (3 - 4 * s + (1 - s) * (1 - 2 * s) / (δ + s)) * (r - s)
      ≤ (δ + s) / (δ + r) * ((1 - f) ^ 3 - r * (f * (1 - f))) := by
  have hr : 0 ≤ r := hf.trans hfr
  have D0 : 0 < δ + s := by linarith
  have R0 : 0 < δ + r := by linarith
  set h := (1 - s) * (1 - 2 * s) with hh
  have h0 : 0 ≤ h := mul_nonneg (by linarith) (by linarith)
  set B := 3 - 4 * s + h / (δ + s) with hB
  have hBD : B * (δ + s) = (3 - 4 * s) * (δ + s) + h := by rw [hB]; field_simp
  have B0 : 0 ≤ h / (δ + s) := div_nonneg h0 D0.le
  rcases le_total r (69 / 100) with hr1 | hr1
  · have q : (1 - r) * (1 - 2 * r) ≤ (1 - f) ^ 3 - r * (f * (1 - f)) := by
      have e : (1 - f) ^ 3 - r * (f * (1 - f)) - (1 - r) * (1 - 2 * r)
          = (r - f) * ((1 - f) ^ 2 + (1 - f) * (1 - r) + (1 - r) ^ 2 + r * (1 - f - r)) := by ring
      have : 0 ≤ (1 - f) ^ 2 + (1 - f) * (1 - r) + (1 - r) ^ 2 + r * (1 - f - r) := by
        nlinarith [mul_nonneg (sub_nonneg.2 hfr) (show 0 ≤ 1 - f by linarith), mul_nonneg (sub_nonneg.2 hfr) (show 0 ≤ 1 - r by linarith),
          mul_nonneg (show 0 ≤ 69 / 100 - r by linarith) (show 0 ≤ 1 - r by linarith)]
      have := mul_nonneg (sub_nonneg.2 hfr) this
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left q (div_nonneg D0.le R0.le))
    rw [div_mul_eq_mul_div, le_div_iff₀ R0]
    have e : (δ + s) * ((1 - r) * (1 - 2 * r)) - (h - B * (r - s)) * (δ + r) = (2 * (δ + s) + B) * (r - s) ^ 2 := by
      rw [hh]; rw [hh] at hBD; linear_combination (r - s) * hBD
    have : 0 ≤ (2 * (δ + s) + B) * (r - s) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  · have a1 : (δ + s) / (δ + r) ≤ 1 := by rw [div_le_one R0]; linarith
    have a0 : 0 ≤ (δ + s) / (δ + r) := div_nonneg D0.le R0.le
    have b1 : -(r / 4) ≤ (1 - f) ^ 3 - r * (f * (1 - f)) := by
      have c1 : 0 ≤ (1 - f) ^ 3 := pow_nonneg (by linarith) 3
      have c2 : f * (1 - f) ≤ 1 / 4 := by nlinarith [sq_nonneg (f - 1 / 2)]
      have := mul_le_mul_of_nonneg_left c2 hr
      linarith
    have b2 := mul_le_mul_of_nonneg_left b1 a0
    have b3 : (δ + s) / (δ + r) * (r / 4) ≤ r / 4 := mul_le_of_le_one_left (by linarith) a1
    have b4 : 0 ≤ h / (δ + s) * (r - s) := mul_nonneg B0 (by linarith)
    have b5 : B * (r - s) = (3 - 4 * s) * (r - s) + h / (δ + s) * (r - s) := by rw [hB]; ring
    rw [b5]
    have b6 : r / 4 ≤ (3 - 4 * s) * (r - s) - h := by
      rw [hh]
      nlinarith [mul_nonneg (show 0 ≤ r - 69 / 100 by linarith) (show 0 ≤ 1 / 2 - s by linarith), mul_nonneg hs (show 0 ≤ 1 / 2 - s by linarith)]
    linarith

/-- the inequality for one edge; `P = √((δ+p)(δ+q))` -/
lemma cubic_edge (hδ : 0 < δ) (hs : 0 ≤ s) (hs1 : s ≤ 1 / 2) {p q f P : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hf : f ^ 2 ≤ p * q) (hP : 0 < P)
    (hP2 : P ^ 2 = (δ + p) * (δ + q)) :
    (1 - s) * (1 - 2 * s) - (3 - 4 * s + (1 - s) * (1 - 2 * s) / (δ + s)) * ((p + q) / 2 - s)
      ≤ (δ + s) / P * (1 - f) ^ 3 - (δ + s) / 2 * (p / (δ + p) + q / (δ + q)) * (f * (1 - f)) := by
  have D0 : 0 < δ + s := by linarith
  have p0 : 0 < δ + p := by linarith
  have q0 : 0 < δ + q := by linarith
  set c2 := p / (δ + p) + q / (δ + q) with hc2
  have c20 : 0 ≤ c2 := add_nonneg (div_nonneg hp p0.le) (div_nonneg hq q0.le)
  have ec : c2 * P ^ 2 = 2 * P ^ 2 - δ * (2 * δ + p + q) := by rw [hP2, hc2]; field_simp; ring
  set h := (1 - s) * (1 - 2 * s) with hh
  have h0 : 0 ≤ h := mul_nonneg (by linarith) (by linarith)
  set B := 3 - 4 * s + h / (δ + s) with hB
  have B1 : 3 - 4 * s ≤ B := by rw [hB]; linarith [div_nonneg h0 D0.le]
  -- `r = P - δ`
  have S1 : P ≤ δ + (p + q) / 2 := le_of_sq_le_sq (by rw [hP2]; nlinarith [sq_nonneg (p - q)]) (by linarith)
  have fr : |f| ≤ P - δ := by
    have hPδ : δ ≤ P := le_of_sq_le_sq (by rw [hP2]; nlinarith [mul_nonneg hp hq, mul_nonneg hδ.le hp, mul_nonneg hδ.le hq]) hP.le
    have a1 : 2 * |f| ≤ p + q := by
      refine le_of_sq_le_sq ?_ (by linarith)
      rw [mul_pow, sq_abs]; nlinarith [sq_nonneg (p - q)]
    have : δ + |f| ≤ P := le_of_sq_le_sq (by
      rw [hP2, add_sq, sq_abs]; nlinarith [mul_le_mul_of_nonneg_left a1 hδ.le]) hP.le
    linarith
  -- `c2 ≤ 2 r / P`
  have c2le : c2 ≤ 2 * (P - δ) / P := by
    rw [le_div_iff₀ hP]
    refine le_of_mul_le_mul_right (a := P) ?_ hP
    have : c2 * P * P = c2 * P ^ 2 := by ring
    rw [this, ec]
    nlinarith [mul_le_mul_of_nonneg_left S1 hδ.le]
  have mono : h - B * ((p + q) / 2 - s) ≤ h - B * ((P - δ) - s) := by
    have := mul_le_mul_of_nonneg_left (show P - δ ≤ (p + q) / 2 by linarith) (show 0 ≤ B by linarith)
    linarith
  have W0 : 0 < (δ + s) / P := div_pos D0 hP
  rcases le_total f 0 with hf0 | hf0
  · -- f ≤ 0
    have k := cubic_one hδ hs hs1 (r := P - δ) (f := 0) le_rfl ((abs_nonneg f).trans fr) zero_le_one
    rw [add_sub_cancel] at k
    refine mono.trans (k.trans ?_)
    have a1 : 1 ≤ (1 - f) ^ 3 := one_le_pow₀ (by linarith)
    have a2 : 0 ≤ -((δ + s) / 2 * c2 * (f * (1 - f))) := by
      have : 0 ≤ (δ + s) / 2 * c2 * (-f * (1 - f)) := mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
      linarith
    have := mul_le_mul_of_nonneg_left a1 W0.le
    norm_num
    linarith
  rw [abs_of_nonneg hf0] at fr
  rcases le_total f 1 with hf1 | hf1
  · have k := cubic_one hδ hs hs1 hf0 fr hf1
    rw [add_sub_cancel] at k
    refine mono.trans (k.trans ?_)
    have a1 := mul_le_mul_of_nonneg_left c2le (show 0 ≤ (δ + s) / 2 * (f * (1 - f)) from mul_nonneg (by linarith) (mul_nonneg hf0 (by linarith)))
    have e : (δ + s) / 2 * (f * (1 - f)) * (2 * (P - δ) / P) = (δ + s) / P * ((P - δ) * (f * (1 - f))) := by ring
    rw [e] at a1
    rw [mul_sub]; linarith
  · -- f ≥ 1
    have rhs : h - B * ((P - δ) - s) ≤ 0 := by
      have a1 := mul_le_mul_of_nonneg_right B1 (show 0 ≤ (P - δ) - s by linarith)
      have a2 := mul_le_mul_of_nonneg_left (show 1 - s ≤ (P - δ) - s by linarith) (show 0 ≤ 3 - 4 * s by linarith)
      have : h ≤ (3 - 4 * s) * (1 - s) := by rw [hh]; nlinarith
      linarith
    refine mono.trans (rhs.trans ?_)
    -- c2 / 2 ≥ f / P
    have a1 : 2 * f / P ≤ c2 := by
      refine le_of_sq_le_sq ?_ c20
      rw [div_pow, hP2]
      have : 4 * (p / (δ + p) * (q / (δ + q))) ≤ c2 ^ 2 := by rw [hc2]; nlinarith [sq_nonneg (p / (δ + p) - q / (δ + q))]
      refine le_trans ?_ this
      have e : 4 * (p / (δ + p) * (q / (δ + q))) = 4 * (p * q) / ((δ + p) * (δ + q)) := by field_simp
      rw [e]
      refine div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have a2 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ (δ + s) / 2 * (f * (f - 1)) from mul_nonneg (by linarith) (mul_nonneg hf0 (by linarith)))
    have e : (δ + s) / 2 * (f * (f - 1)) * (2 * f / P) = (δ + s) / P * (f * (f * (f - 1))) := by ring
    rw [e] at a2
    have a3 : 0 ≤ (δ + s) / P * (f * (f * (f - 1)) - (f - 1) ^ 3) := mul_nonneg W0.le (by
      have : f * (f * (f - 1)) - (f - 1) ^ 3 = (f - 1) * (2 * f - 1) := by ring
      rw [this]; exact mul_nonneg (by linarith) (by linarith))
    linarith
end

section
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- the case `δ > 0` -/
lemma cubic_pos [Nonempty V] {k : ℕ} (hreg : G.IsRegularOfDegree k) {δ s : ℝ} (hδ : 0 < δ)
    (hs : s * Fintype.card V = ∑ i, max ((adj_herm G).eigenvalues i - δ) 0) (hs1 : s ≤ 1 / 2) :
    k * (1 - s) * (1 - 2 * s) ≤ δ * (δ + s) * (δ + 2 * s) := by
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have s0 : 0 ≤ s := by
    refine nonneg_of_mul_nonneg_left (b := (Fintype.card V : ℝ)) ?_ n0
    rw [hs]; exact Finset.sum_nonneg fun _ _ => le_max_right _ _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · push_cast; rw [zero_mul, zero_mul]; positivity
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨N, M, hN, hM, hNM, hX, tN, -, -⟩ := parts (adj_herm G) δ
  have h : Pair G (fun _ => δ) M N := by
    refine ⟨hM, hN, ?_, ?_⟩
    · have := congrArg conjTranspose hNM
      rwa [conjTranspose_mul, hM.isHermitian.eq, hN.isHermitian.eq, conjTranspose_zero] at this
    · rw [← neg_sub, hX]; ext a b; by_cases hab : a = b <;> simp [hab]
  have Mu : ∀ u, M u u = δ + N u u := fun u => by have := h.diag u; linarith
  have Mp : ∀ u, 0 < M u u := fun u => by rw [Mu]; linarith [h.N0 u]
  have D0 : 0 < δ + s := by linarith
  let w : V → ℝ := fun u => √((δ + s) / M u u)
  have w2 : ∀ u, w u * w u = (δ + s) / M u u := fun u => Real.mul_self_sqrt (div_nonneg D0.le (Mp u).le)
  have hK : (Matrix.of fun u v => w u * w v : Matrix V V ℝ).PosSemidef := by
    have := posSemidef_gram (V := V) (fun _ : Fin 1 => 1) (fun _ => zero_le_one) (fun _ u => w u)
    convert this using 1
    ext a b; simp
  have hdeg : ∀ u, G.degree u = k := hreg
  have S := h.schur (fun u => by rw [hdeg]; exact hk) hK
  simp only [Matrix.of_apply, w2, hdeg] at S
  set hh := (1 - s) * (1 - 2 * s) with hhh
  set B := 3 - 4 * s + hh / (δ + s) with hB
  -- edge by edge
  let E : V → V → ℝ := fun u v => (δ + s) * δ * (δ + 2 * N u u) / k + B * (N u u - s) - hh
  have key : ∀ u, ∀ v ∈ G.neighborFinset u,
      ((δ + s) / M u u * M u u * δ * (M u u + N u u) / k + (δ + s) / M u u * N u u * (-M u v * (1 + M u v)) - w u * w v * (-M u v) ^ 3)
      + ((δ + s) / M v v * M v v * δ * (M v v + N v v) / k + (δ + s) / M v v * N v v * (-M v u * (1 + M v u)) - w v * w u * (-M v u) ^ 3)
      ≤ E u v + E v u := by
    intro u v huv
    have huv : G.Adj u v := by simpa using huv
    have mn := minor h.hN u v
    have hP : w u * w v = (δ + s) / √((δ + N u u) * (δ + N v v)) := by
      simp only [w]
      rw [← Real.sqrt_mul (div_nonneg D0.le (Mp u).le), Mu, Mu]
      have : (δ + s) / (δ + N u u) * ((δ + s) / (δ + N v v)) = (δ + s) ^ 2 / ((δ + N u u) * (δ + N v v)) := by
        rw [div_mul_div_comm, sq]
      rw [this, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq D0.le]
    have pp : 0 < (δ + N u u) * (δ + N v v) := mul_pos (by linarith [h.N0 u]) (by linarith [h.N0 v])
    have ce := cubic_edge hδ s0 hs1 (h.N0 u) (h.N0 v) (f := N u v) mn (Real.sqrt_pos.2 pp) (Real.sq_sqrt pp.le)
    rw [← hP, ← hhh, ← hB] at ce
    have e1 : M u v = N u v - 1 := by linarith [h.adj huv]
    have e2 : ∀ x, (δ + s) / M x x * M x x = δ + s := fun x => div_mul_cancel₀ _ (Mp x).ne'
    rw [h.Mc v u, e2, e2, e1, Mu, Mu]
    simp only [E]
    have e3 : ∀ x : ℝ, (δ + s) / (δ + x) * x = (δ + s) * (x / (δ + x)) := fun x => by ring
    rw [e3, e3]
    have e4 : ∀ x : ℝ, (δ + s) * δ * (δ + x + x) / k = (δ + s) * δ * (δ + 2 * x) / k := fun x => by ring
    rw [e4, e4]
    linarith
  have h1 := Finset.sum_le_sum fun u (_ : u ∈ (univ : Finset V)) => Finset.sum_le_sum (key u)
  simp only [Finset.sum_add_distrib (s := G.neighborFinset _), Finset.sum_add_distrib (s := (univ : Finset V))] at h1
  rw [← sum_adj_comm G (fun u v => ((δ + s) / M u u * M u u * δ * (M u u + N u u) / k + (δ + s) / M u u * N u u * (-M u v * (1 + M u v)) - w u * w v * (-M u v) ^ 3)),
    ← sum_adj_comm G E] at h1
  have h2 : 0 ≤ ∑ u, ∑ v ∈ G.neighborFinset u, E u v := by linarith
  -- the sum of `E`
  have hsum : ∑ u, N u u = s * Fintype.card V := by rw [hs]; exact tN
  have h3 : ∑ u, ∑ v ∈ G.neighborFinset u, E u v = Fintype.card V * (δ * (δ + s) * (δ + 2 * s) - k * hh) := by
    simp only [E, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, hdeg, nsmul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp; ring
  rw [h3] at h2
  have := nonneg_of_mul_nonneg_right h2 n0
  rw [hhh] at this; linarith

/-- **The cubic inequality for regular graphs.** Let `G` be a `k`-regular graph on `N ≥ 1` vertices with adjacency eigenvalues `λ_i`,
let `δ ≥ 0` and `s = (1/N) ∑ max(λ_i - δ, 0)`. If `s ≤ 1/2`, then `k (1 - s)(1 - 2s) ≤ δ (δ + s)(δ + 2s)`. -/
theorem regular_cubic [Nonempty V] {k : ℕ} (hreg : G.IsRegularOfDegree k) {δ s : ℝ} (hδ : 0 ≤ δ)
    (hs : s = 1 / Fintype.card V * ∑ i, max ((adj_herm G).eigenvalues i - δ) 0) (hs1 : s ≤ 1 / 2) :
    k * (1 - s) * (1 - 2 * s) ≤ δ * (δ + s) * (δ + 2 * s) := by
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  let σ : ℝ → ℝ := fun d => 1 / Fintype.card V * ∑ i, max ((adj_herm G).eigenvalues i - d) 0
  have hσ : ∀ d, 0 < d → σ d ≤ 1 / 2 → k * (1 - σ d) * (1 - 2 * σ d) ≤ d * (d + σ d) * (d + 2 * σ d) := fun d hd h =>
    cubic_pos hreg hd (by simp only [σ]; field_simp) h
  rcases hδ.eq_or_lt with rfl | hpos
  · -- limit δ → 0
    have mono : ∀ d, 0 < d → σ d ≤ s := fun d hd => by
      rw [hs]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => max_le_max (by linarith) le_rfl) (by positivity)
    have cont : Continuous σ := by simp only [σ]; fun_prop
    have c1 : Continuous fun d => k * (1 - σ d) * (1 - 2 * σ d) := by fun_prop
    have c2 : Continuous fun d => d * (d + σ d) * (d + 2 * σ d) := by fun_prop
    have t1 := (c1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have t2 := (c2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have e : σ 0 = s := hs.symm
    have := le_of_tendsto_of_tendsto t1 t2 (by
      filter_upwards [self_mem_nhdsWithin] with d hd
      exact hσ d hd ((mono d hd).trans hs1))
    simp only [e] at this; exact this
  · have e : σ δ = s := hs.symm
    have := hσ δ hpos (by rw [e]; exact hs1)
    rw [e] at this; exact this
end
end LapEnergy
#print axioms LapEnergy.regular_cubic
