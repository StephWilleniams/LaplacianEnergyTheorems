/-
Copyright (c) 2026 Stephen Williams. Released under the Apache 2.0 license; see LICENSE.

For every finite simple graph `G` with adjacency matrix `A` and every real diagonal matrix `W`,
  `‖A - W‖_* ≥ (4/3) (|V| - α(G)) + (1/3) tr W`      (`LapEnergy.traceNorm_ge`),
and hence the Laplacian and signless Laplacian energies are at least `(4/3) τ(G)`
(`LapEnergy.lapEnergy_ge`, `LapEnergy.signlessEnergy_ge`), where `τ(G) = |V| - α(G)`.

The statements and proofs in this file were written by Claude (Anthropic).
-/
import Mathlib

open Matrix Finset

universe u

set_option linter.unusedSectionVars false

namespace LapEnergy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Quadratic form as a double sum. -/
lemma quad_nonneg {Z : Matrix V V ℝ} (hZ : Z.PosSemidef) (x : V → ℝ) :
    0 ≤ ∑ u, ∑ w, x u * Z u w * x w := by
  have h := hZ.dotProduct_mulVec_nonneg x
  simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum] at h
  simpa [mul_assoc] using h

lemma symm_apply {Z : Matrix V V ℝ} (hZ : Z.PosSemidef) (u w : V) : Z u w = Z w u := by
  have := hZ.isHermitian.apply w u
  simpa using this

lemma diag_nn {Z : Matrix V V ℝ} (hZ : Z.PosSemidef) (u : V) : 0 ≤ Z u u := by
  have h := quad_nonneg hZ (Pi.single u 1)
  simpa [Pi.single_apply] using h

/-- Cauchy–Schwarz for a PSD form. -/
lemma cs {Z : Matrix V V ℝ} (hZ : Z.PosSemidef) (v : V) {D : ℝ} (hD : 0 < D)
    (hv : Z v v ≤ D) (x : V → ℝ) :
    (∑ u, Z u v * x u) ^ 2 / D ≤ ∑ u, ∑ w, x u * Z u w * x w := by
  set z := ∑ u, Z u v * x u with hz
  set q := ∑ u, ∑ w, x u * Z u w * x w with hq
  have h := quad_nonneg hZ (fun u => x u - z / D * (if u = v then 1 else 0))
  have e : ∑ u, ∑ w, (x u - z / D * (if u = v then 1 else 0)) * Z u w *
      (x w - z / D * (if w = v then 1 else 0)) = q - 2 * (z / D) * z + (z / D) ^ 2 * Z v v := by
    have h1 : ∀ u w, (x u - z / D * (if u = v then 1 else 0)) * Z u w *
      (x w - z / D * (if w = v then 1 else 0)) =
        x u * Z u w * x w - z / D * (if w = v then x u * Z u w else 0)
        - z / D * (if u = v then Z u w * x w else 0)
        + (z / D) ^ 2 * (if u = v then (if w = v then Z u w else 0) else 0) := by
      intro u w; split_ifs <;> ring
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have a1 : ∑ u, ∑ w, (if w = v then x u * Z u w else 0) = z := by
      simp [hz, mul_comm]
    have a2 : ∑ u, ∑ w, (if u = v then Z u w * x w else 0) = z := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, hz]
      exact Finset.sum_congr rfl fun w _ => by rw [symm_apply hZ]
    have a3 : ∑ u, ∑ w, (if u = v then (if w = v then Z u w else 0) else 0) = Z v v := by
      rw [Finset.sum_comm]; simp
    rw [a1, a2, a3]; ring
  rw [e] at h
  have h2 : (z / D) ^ 2 * Z v v ≤ (z / D) ^ 2 * D := mul_le_mul_of_nonneg_left hv (sq_nonneg _)
  have h3 : (z / D) ^ 2 * D = z ^ 2 / D := by field_simp
  have h4 : 2 * (z / D) * z = 2 * (z ^ 2 / D) := by ring
  linarith

/-- Subtracting the normalised `v`-column square keeps a matrix PSD. -/
lemma psd_sub {Z : Matrix V V ℝ} (hZ : Z.PosSemidef) (v : V) {D : ℝ} (hD : 0 < D)
    (hv : Z v v ≤ D) : (Z - Matrix.of fun u w => Z u v * Z w v / D).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext u w
    simp [Matrix.conjTranspose_apply, symm_apply hZ w u, mul_comm]
  · intro x
    have h := cs hZ v hD hv x
    have e : star x ⬝ᵥ (Z - Matrix.of fun u w => Z u v * Z w v / D) *ᵥ x
        = ∑ u, ∑ w, x u * Z u w * x w - (∑ u, Z u v * x u) ^ 2 / D := by
      rw [sq, Finset.sum_mul_sum, Finset.sum_div]
      simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum, Finset.sum_div,
        ← Finset.sum_sub_distrib, Matrix.sub_apply, Matrix.of_apply]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by ring
    rw [e]; linarith

/-- Positive and negative parts of `H - c`, with their traces and the minimality of the positive part. -/
lemma parts {H : Matrix V V ℝ} (hH : H.IsHermitian) (c : ℝ) :
    ∃ M N : Matrix V V ℝ, M.PosSemidef ∧ N.PosSemidef ∧ M * N = 0 ∧ M - N = H - c • (1 : Matrix V V ℝ) ∧
      M.trace = ∑ i, max (hH.eigenvalues i - c) 0 ∧ N.trace = ∑ i, max (c - hH.eigenvalues i) 0 ∧
      ∀ R R' : Matrix V V ℝ, R.PosSemidef → R'.PosSemidef → R - R' = H - c • (1 : Matrix V V ℝ) →
        M.trace ≤ R.trace := by
  set U : Matrix V V ℝ := (hH.eigenvectorUnitary : Matrix V V ℝ) with hU
  have hUU : Uᴴ * U = 1 := by
    have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [star_eq_conjTranspose] using this
  have hUU' : U * Uᴴ = 1 := by
    have := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [star_eq_conjTranspose] using this
  have hs : H = U * diagonal hH.eigenvalues * Uᴴ := by
    have := hH.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using this
  set f : V → ℝ := fun i => max (hH.eigenvalues i - c) 0
  set g : V → ℝ := fun i => max (c - hH.eigenvalues i) 0
  have htr : ∀ d : V → ℝ, (U * diagonal d * Uᴴ).trace = ∑ i, d i := by
    intro d
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, Matrix.trace_diagonal]
  have hpsd : ∀ d : V → ℝ, (∀ i, 0 ≤ d i) → (U * diagonal d * Uᴴ).PosSemidef := fun d hd =>
    (PosSemidef.diagonal hd).mul_mul_conjTranspose_same U
  have hd : H - c • (1 : Matrix V V ℝ) = U * diagonal (fun i => hH.eigenvalues i - c) * Uᴴ := by
    have : diagonal (fun i => hH.eigenvalues i - c) = diagonal hH.eigenvalues - c • (1 : Matrix V V ℝ) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [this, Matrix.mul_sub, Matrix.sub_mul, ← hs, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hUU']
  refine ⟨U * diagonal f * Uᴴ, U * diagonal g * Uᴴ, hpsd f fun i => le_max_right _ _,
    hpsd g fun i => le_max_right _ _, ?_, ?_, htr f, htr g, ?_⟩
  · have : U * diagonal f * Uᴴ * (U * diagonal g * Uᴴ)
        = U * (diagonal f * (Uᴴ * U) * diagonal g) * Uᴴ := by simp only [Matrix.mul_assoc]
    rw [this, hUU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    have : (fun i => f i * g i) = 0 := by
      funext i; simp only [f, g, Pi.zero_apply]
      rcases le_total (hH.eigenvalues i) c with h | h
      · rw [max_eq_right (by linarith : hH.eigenvalues i - c ≤ 0), zero_mul]
      · rw [max_eq_right (by linarith : c - hH.eigenvalues i ≤ 0), mul_zero]
    rw [this]; simp
  · rw [hd, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    congr 3; funext i; simp only [f, g]
    rcases le_total (hH.eigenvalues i) c with h | h
    · rw [max_eq_right (by linarith : hH.eigenvalues i - c ≤ 0), max_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith : c - hH.eigenvalues i ≤ 0), max_eq_left (by linarith)]; ring
  · intro R R' hR hR' hRR
    rw [htr f]
    have hr : (Uᴴ * R * U).trace = R.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
    rw [← hr]
    have h1 : (Uᴴ * R * U).PosSemidef := hR.conjTranspose_mul_mul_same U
    have h2 : (Uᴴ * R' * U).PosSemidef := hR'.conjTranspose_mul_mul_same U
    have h3 : Uᴴ * R * U - Uᴴ * R' * U = diagonal (fun i => hH.eigenvalues i - c) := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, hRR, hd]
      have : Uᴴ * (U * diagonal (fun i => hH.eigenvalues i - c) * Uᴴ) * U
        = (Uᴴ * U) * diagonal (fun i => hH.eigenvalues i - c) * (Uᴴ * U) := by
        simp only [Matrix.mul_assoc]
      rw [this, hUU]; simp
    refine Finset.sum_le_sum fun i _ => max_le ?_ (diag_nn h1 i)
    have h4 := congrFun (congrFun h3 i) i
    simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq] at h4
    have := diag_nn h2 i
    simp only [Matrix.diag_apply]; linarith

/-- `1ᵀ W 1 ≤ |B| · tr W[B]` for a PSD matrix. -/
lemma sum_le_card_trace {W : Matrix V V ℝ} (hW : W.PosSemidef) (B : Finset V) :
    ∑ u ∈ B, ∑ w ∈ B, W u w ≤ B.card * ∑ u ∈ B, W u u := by
  have h : ∀ u w, 0 ≤ W u u + W w w - 2 * W u w := by
    intro u w
    have h := quad_nonneg hW (fun i => (if i = u then 1 else 0) - (if i = w then 1 else 0))
    have e : ∑ a, ∑ b, ((if a = u then (1:ℝ) else 0) - (if a = w then 1 else 0)) * W a b *
        ((if b = u then 1 else 0) - (if b = w then 1 else 0)) = W u u - W u w - W w u + W w w := by
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
      simp
      ring
    rw [e, symm_apply hW w u] at h
    linarith
  have h2 : 0 ≤ ∑ u ∈ B, ∑ w ∈ B, (W u u + W w w - 2 * W u w) :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ => h u w
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum] at h2
  linarith

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Vertices other than `v` that are not adjacent to `v`. -/
def far (v : V) : Finset V := univ.filter fun u => u ≠ v ∧ ¬ G.Adj v u

lemma split_sum (v : V) (f : V → ℝ) :
    ∑ u, f u = f v + ∑ u ∈ G.neighborFinset v, f u + ∑ u ∈ far G v, f u := by
  have h : (univ : Finset V) = insert v (G.neighborFinset v ∪ far G v) := by
    ext u; by_cases h1 : u = v <;> by_cases h2 : G.Adj v u <;> simp [far, h1, h2]
  have hv : v ∉ G.neighborFinset v ∪ far G v := by simp [far]
  have hd : Disjoint (G.neighborFinset v) (far G v) := by
    rw [Finset.disjoint_left]; intro u hu; simp only [SimpleGraph.mem_neighborFinset] at hu
    simp [far, hu]
  rw [h, Finset.sum_insert hv, Finset.sum_union hd, add_assoc]

/-- The local inequality at a vertex minimising `max (M u u) (N u u)` among its neighbours. -/
lemma local_ineq (p : V → ℝ) {M N : Matrix V V ℝ} (hM : M.PosSemidef) (hN : N.PosSemidef)
    (hMN : M * N = 0) (hX : M - N = diagonal p - G.adjMatrix ℝ) (v : V) {D : ℝ}
    (hDdef : D = max (M v v) (N v v)) (hD : 0 < D)
    (hmin : ∀ u, G.Adj v u → D ≤ max (M u u) (N u u)) :
    0 ≤ M v v - 2 / 3 * p v + ∑ u ∈ G.neighborFinset v, (M u u - 2 / 3 * p u - 2 / 3)
      + ∑ u ∈ far G v, M u v ^ 2 / D := by
  have hMD : M v v ≤ D := hDdef ▸ le_max_left _ _
  have hND : N v v ≤ D := hDdef ▸ le_max_right _ _
  have hent : ∀ u w, M u w - N u w = (if u = w then p u else 0) - (if G.Adj u w then 1 else 0) := by
    intro u w
    have := congrFun (congrFun hX u) w
    simpa [Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply] using this
  have hdiag : ∀ u, M u u - N u u = p u := by intro u; simpa using hent u u
  have hadj : ∀ u, G.Adj v u → N u v = 1 + M u v := by
    intro u hu; have := hent u v; rw [ite_eq_right hu.ne', ite_eq_left hu.symm] at this; linarith
  have hfar : ∀ u ∈ far G v, N u v = M u v := by
    intro u hu; simp only [far, mem_filter, mem_univ, true_and] at hu
    have := hent u v; rw [ite_eq_right hu.1, ite_eq_right (fun h => hu.2 h.symm)] at this; linarith
  set y := D⁻¹ with hy
  have hy0 : 0 < y := inv_pos.mpr hD
  have hDy : D * y = 1 := mul_inv_cancel₀ hD.ne'
  set t : V → ℝ := fun u => - M u v with ht
  -- the identity coming from `(M N) v v = 0`
  have hs : ∑ u ∈ G.neighborFinset v, t u * (1 - t u)
      = M v v * N v v + ∑ u ∈ far G v, M u v ^ 2 := by
    have h0 := congrFun (congrFun hMN v) v
    rw [Matrix.mul_apply, split_sum G v] at h0
    have h1 : ∑ u ∈ G.neighborFinset v, M v u * N u v = - ∑ u ∈ G.neighborFinset v, t u * (1 - t u) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [hadj u (by simpa using hu), symm_apply hM v u]; simp only [ht]; ring
    have h2 : ∑ u ∈ far G v, M v u * N u v = ∑ u ∈ far G v, M u v ^ 2 :=
      Finset.sum_congr rfl fun u hu => by rw [hfar u hu, symm_apply hM v u]; ring
    rw [h1, h2] at h0; simp only [Matrix.zero_apply] at h0; linarith
  have single : ∀ {Z : Matrix V V ℝ}, Z.PosSemidef → Z v v ≤ D → ∀ u, Z u v ^ 2 * y ≤ Z u u := by
    intro Z hZ hZD u
    have h := cs hZ v hD hZD (Pi.single u 1)
    simpa [Pi.single_apply, div_eq_mul_inv] using h
  set b : V → ℝ := fun u => M u u - 2 / 3 * (1 + p u) + 2 / 3 * (t u * (1 - t u)) * y with hb
  -- step 1
  have step1 : D / 3 + ∑ u ∈ G.neighborFinset v, b u ≤
      M v v - 2 / 3 * p v + ∑ u ∈ G.neighborFinset v, (M u u - 2 / 3 * p u - 2 / 3)
      + ∑ u ∈ far G v, M u v ^ 2 / D := by
    have e1 : ∑ u ∈ G.neighborFinset v, b u = ∑ u ∈ G.neighborFinset v, (M u u - 2 / 3 * p u - 2 / 3)
        + 2 / 3 * (∑ u ∈ G.neighborFinset v, t u * (1 - t u)) * y := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by simp only [hb]; ring
    have e2 : ∑ u ∈ far G v, M u v ^ 2 / D = (∑ u ∈ far G v, M u v ^ 2) * y := by
      rw [Finset.sum_mul]; rfl
    have hF : 0 ≤ (∑ u ∈ far G v, M u v ^ 2) * y :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hy0.le
    rw [e1, e2, hs]
    have hpv := hdiag v
    have hm := diag_nn hM v
    have hn := diag_nn hN v
    rcases le_total (M v v) (N v v) with h | h
    · have hDe : D = N v v := by rw [hDdef, max_eq_right h]
      have : M v v * N v v * y = M v v := by rw [← hDe, mul_assoc, hDy, mul_one]
      nlinarith
    · have hDe : D = M v v := by rw [hDdef, max_eq_left h]
      have : M v v * N v v * y = N v v := by
        rw [← hDe, mul_comm D, mul_assoc, hDy, mul_one]
      nlinarith
  refine le_trans ?_ step1
  have hsqD : 0 ≤ D - 2 + y := by
    have : D - 2 + y = (D - 1) ^ 2 * y := by linear_combination (2 - D) * hDy
    rw [this]; positivity
  -- step 3: neighbours with negative weight
  have hneg : ∀ u ∈ (G.neighborFinset v).filter (fun u => ¬ 0 ≤ p u), 0 ≤ b u := by
    intro u hu
    simp only [mem_filter, SimpleGraph.mem_neighborFinset, not_le] at hu
    have h1 := single hM hMD u
    have h2 := single hN hND u
    rw [hadj u hu.1] at h2
    have h3 := hmin u hu.1
    have h4 := hdiag u
    rw [max_eq_right (by linarith)] at h3
    simp only [hb, ht]
    nlinarith
  rw [← Finset.sum_filter_add_sum_filter_not (G.neighborFinset v) (fun u => 0 ≤ p u)]
  have hnegs := Finset.sum_nonneg hneg
  suffices h : 0 ≤ D / 3 + ∑ u ∈ (G.neighborFinset v).filter (fun u => 0 ≤ p u), b u by linarith
  -- step 4: neighbours with nonnegative weight
  set B := (G.neighborFinset v).filter (fun u => 0 ≤ p u) with hB
  have hBadj : ∀ u ∈ B, G.Adj v u := by intro u hu; simp [hB] at hu; exact hu.1
  rcases B.eq_empty_or_nonempty with h0 | hne
  · rw [h0]; simp; positivity
  have hn1 : (1:ℝ) ≤ B.card := by exact_mod_cast hne.card_pos
  set n : ℝ := ((B.card : ℕ) : ℝ) with hn
  set T := ∑ u ∈ B, t u with hT
  set Q := ∑ u ∈ B, t u ^ 2 with hQ
  set σ := ∑ u ∈ B, M u u with hσ
  set P := ∑ u ∈ B, p u with hP
  have hbs : ∑ u ∈ B, b u = σ - 2 / 3 * (n + P) + 2 / 3 * (T - Q) * y := by
    simp only [hb, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, nsmul_eq_mul, mul_one, hσ, hP, hT, hQ, hn, mul_sub, ← sq]
  have hsq1 : ∑ u ∈ B, (1 - t u) ^ 2 = n - 2 * T + Q := by
    simp only [sub_sq, one_pow, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hT, hQ, hn]
  have hNt : ∀ u ∈ B, N u v = 1 - t u := by
    intro u hu; rw [hadj u (hBadj u hu)]; simp [ht]
  have i1 : n * D ≤ σ := by
    rw [hn, ← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun u hu => ?_
    have h3 := hmin u (hBadj u hu)
    have h4 := hdiag u
    have h5 : 0 ≤ p u := by simp [hB] at hu; exact hu.2
    rwa [max_eq_left (by linarith)] at h3
  have hσN : σ = P + ∑ u ∈ B, N u u := by
    rw [hP, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by linarith [hdiag u]
  have i2 : P + (n - 2 * T + Q) * y ≤ σ := by
    rw [hσN, ← hsq1, Finset.sum_mul]
    gcongr with u hu
    rw [← hNt u hu]; exact single hN hND u
  have i3 : T ^ 2 * y + (n - 1) * P + (n * (n - 2 * T + Q) - (n - T) ^ 2) * y ≤ n * σ := by
    -- all-ones vector on `B` for `M`
    have a1 : T ^ 2 * y ≤ ∑ u ∈ B, ∑ w ∈ B, M u w := by
      have h := cs hM v hD hMD (fun u => if u ∈ B then 1 else 0)
      have e : ∑ u, M u v * (if u ∈ B then (1:ℝ) else 0) = - T := by
        simp [hT, ht]
      have e' : ∑ u, ∑ w, (if u ∈ B then (1:ℝ) else 0) * M u w * (if w ∈ B then 1 else 0)
          = ∑ u ∈ B, ∑ w ∈ B, M u w := by simp
      rw [e, e', neg_sq] at h
      simpa [div_eq_mul_inv] using h
    have a2 : ∑ u ∈ B, ∑ w ∈ B, M u w ≤ P + ∑ u ∈ B, ∑ w ∈ B, N u w := by
      rw [hP, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u hu => ?_
      have : ∑ w ∈ B, M u w ≤ ∑ w ∈ B, ((if u = w then p u else 0) + N u w) := by
        refine Finset.sum_le_sum fun w _ => ?_
        have := hent u w
        split_ifs at this ⊢ <;> linarith
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hu] at this
      exact this
    have a3 := sum_le_card_trace (psd_sub hN v hD hND) B
    simp only [Matrix.sub_apply, Matrix.of_apply, Finset.sum_sub_distrib] at a3
    have e1 : ∑ u ∈ B, ∑ w ∈ B, N u v * N w v / D = (n - T) ^ 2 * y := by
      have : ∑ u ∈ B, N u v = n - T := by
        rw [Finset.sum_congr rfl hNt]; simp [hn, hT]
      rw [← this, sq, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul]; rfl
    have e2 : ∑ u ∈ B, N u v * N u v / D = (n - 2 * T + Q) * y := by
      rw [← hsq1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [hNt u hu, sq]; rfl
    rw [e1, e2, ← hn] at a3
    rw [hσN] 
    nlinarith
  rw [hbs]
  have hQ0 : 0 ≤ (n - 2 * T + Q) * y := by
    rw [← hsq1]; exact mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hy0.le
  have k1 := mul_le_mul_of_nonneg_left i1 (by linarith : 0 ≤ n - 1)
  have k2 := mul_le_mul_of_nonneg_left i2 (by linarith : 0 ≤ n + 1)
  have k3 := mul_nonneg (sq_nonneg n) hsqD
  have key : 0 ≤ 3 * n * (D / 3 + (σ - 2 / 3 * (n + P) + 2 / 3 * (T - Q) * y)) := by
    nlinarith
  exact nonneg_of_mul_nonneg_right key (by linarith)

/-- Main induction. For any orthogonal PSD splitting `M - N` of `P - A` there is an independent
set `I` with `(2/3) (|V| - |I| + tr P) ≤ tr M`. -/
theorem core (k : ℕ) : ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : V → ℝ), Fintype.card V = k →
    ∀ M N : Matrix V V ℝ, M.PosSemidef → N.PosSemidef → M * N = 0 →
      M - N = diagonal p - G.adjMatrix ℝ →
      ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧
        2 / 3 * ((Fintype.card V : ℝ) - I.card + ∑ u, p u) ≤ M.trace := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro V _ _ G _ p hk M N hM hN hMN hX
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨∅, by simp, by simp [Matrix.trace]⟩
  obtain ⟨v, -, hv⟩ := Finset.exists_min_image (univ : Finset V) (fun u => max (M u u) (N u u))
    univ_nonempty
  set D := max (M v v) (N v v) with hD
  have hMD : M v v ≤ D := le_max_left _ _
  have hND : N v v ≤ D := le_max_right _ _
  have hD0 : 0 ≤ D := (diag_nn hM v).trans hMD
  have hent : ∀ u w, M u w - N u w = (if u = w then p u else 0) - (if G.Adj u w then 1 else 0) := by
    intro u w
    have := congrFun (congrFun hX u) w
    simpa [Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply] using this
  have hfar : ∀ u ∈ far G v, N u v = M u v := by
    intro u hu; simp only [far, mem_filter, mem_univ, true_and] at hu
    have := hent u v; rw [ite_eq_right hu.1, ite_eq_right (fun h => hu.2 h.symm)] at this; linarith
  -- the graph left after deleting the closed neighbourhood of `v`
  let S := {u // u ∈ far G v}
  let G' : SimpleGraph S := G.comap Subtype.val
  let p' : S → ℝ := fun u => p u
  have hXS : (M - N).submatrix (Subtype.val : S → V) Subtype.val = diagonal p' - G'.adjMatrix ℝ := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, hent, Matrix.diagonal_apply,
      SimpleGraph.adjMatrix_apply, p', G', SimpleGraph.comap_adj]
    by_cases h : a = b
    · simp [h]
    · simp [h, Subtype.coe_injective.ne h]
  have hH : (diagonal p' - G'.adjMatrix ℝ).IsHermitian := by
    rw [← hXS]; exact (hM.isHermitian.sub hN.isHermitian).submatrix _
  obtain ⟨M', N', hM', hN', hMN', hX', -, -, hopt⟩ := parts hH 0
  rw [zero_smul, sub_zero] at hX' hopt
  have hcard : (Fintype.card V : ℝ) = 1 + (G.neighborFinset v).card + (far G v).card := by
    have := split_sum G v (fun _ => (1:ℝ)); simpa using this
  have hcS : Fintype.card S = (far G v).card := by simp [S]
  have hlt : Fintype.card S < k := by
    have : (Fintype.card S : ℝ) < k := by
      rw [← hk, hcard, hcS]
      have : (0:ℝ) ≤ (G.neighborFinset v).card := by positivity
      linarith
    exact_mod_cast this
  obtain ⟨I', hI', hbound⟩ := ih _ hlt S G' p' rfl M' N' hM' hN' hMN' hX'
  -- trace of the positive part drops by at least the deleted part
  have hdel : M'.trace ≤ ∑ u ∈ far G v, (M u u - M u v ^ 2 / D) := by
    have hsub : ∀ f : V → ℝ, ∑ a : S, f a = ∑ u ∈ far G v, f u := fun f =>
      Finset.sum_coe_sort (far G v) f
    rcases hD0.eq_or_lt with h0 | hpos
    · have h := hopt (M.submatrix Subtype.val Subtype.val) (N.submatrix Subtype.val Subtype.val)
        (hM.submatrix _) (hN.submatrix _) (by rw [← hXS]; rfl)
      refine h.trans (le_of_eq ?_)
      rw [← h0]; simp only [div_zero, sub_zero]
      exact hsub fun u => M u u
    · have h := hopt ((M - Matrix.of fun u w => M u v * M w v / D).submatrix Subtype.val Subtype.val)
        ((N - Matrix.of fun u w => N u v * N w v / D).submatrix Subtype.val Subtype.val)
        ((psd_sub hM v hpos hMD).submatrix _) ((psd_sub hN v hpos hND).submatrix _) (by
          rw [← hXS]; ext a b
          simp [hfar a a.2, hfar b b.2])
      refine h.trans (le_of_eq ?_)
      rw [← hsub]
      exact Finset.sum_congr rfl fun a _ => by simp [Matrix.diag_apply, sq]
  -- local inequality (also valid in the degenerate case `D = 0`)
  have hloc : 0 ≤ M v v - 2 / 3 * p v + ∑ u ∈ G.neighborFinset v, (M u u - 2 / 3 * p u - 2 / 3)
      + ∑ u ∈ far G v, M u v ^ 2 / D := by
    rcases hD0.eq_or_lt with h0 | hpos
    · have m0 : M v v = 0 := le_antisymm (hMD.trans h0.ge) (diag_nn hM v)
      have n0 : N v v = 0 := le_antisymm (hND.trans h0.ge) (diag_nn hN v)
      have pv : p v = 0 := by have := hent v v; simp [m0, n0] at this; exact this.symm
      have col : ∀ {Z : Matrix V V ℝ}, Z.PosSemidef → Z v v = 0 → ∀ u, Z u v = 0 := by
        intro Z hZ hz u
        have h := fun c : ℝ => fun hc : 0 < c => cs hZ v hc (hz.le.trans hc.le) (Pi.single u 1)
        simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true, ite_mul, one_mul, zero_mul] at h
        by_contra hne
        have hpos : 0 < Z u v ^ 2 := by positivity
        have hu := diag_nn hZ u
        have := h (Z u v ^ 2 / (Z u u + 1)) (by positivity)
        rw [div_div_eq_mul_div, mul_div_assoc, mul_comm, div_mul_eq_mul_div, mul_div_assoc,
          div_self hpos.ne'] at this
        linarith
      have hnb : G.neighborFinset v = ∅ := by
        ext u; simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
        intro hu
        have := hent u v
        rw [ite_eq_right hu.ne', ite_eq_left hu.symm, col hM m0, col hN n0] at this; norm_num at this
      rw [hnb, m0, pv, ← h0]; simp
    · exact local_ineq G p hM hN hMN hX v hD hpos fun u _ => hv u (mem_univ u)
  -- assemble
  refine ⟨insert v (I'.map (Function.Embedding.subtype _)), ?_, ?_⟩
  · intro a ha b hb hab hadj
    simp only [Finset.coe_insert, Finset.coe_map, Set.mem_insert_iff, Set.mem_image,
      Finset.mem_coe, Function.Embedding.subtype_apply] at ha hb
    have hf : ∀ x : S, ¬ G.Adj v x := fun x => by have := x.2; simp [far] at this; exact this.2
    rcases ha with rfl | ⟨a', ha', rfl⟩ <;> rcases hb with rfl | ⟨b', hb', rfl⟩
    · exact hab rfl
    · exact hf _ hadj
    · exact hf _ hadj.symm
    · exact hI' (Finset.mem_coe.2 ha') (Finset.mem_coe.2 hb') (fun h => hab (by rw [h])) hadj
  · have hvI : v ∉ I'.map (Function.Embedding.subtype _) := by
      intro h
      obtain ⟨x, -, hx⟩ := Finset.mem_map.1 h
      have h2 := x.2
      simp only [far, mem_filter, mem_univ, true_and] at h2
      exact h2.1 hx
    rw [Finset.card_insert_of_notMem hvI, Finset.card_map]
    have htr : M.trace = M v v + ∑ u ∈ G.neighborFinset v, M u u + ∑ u ∈ far G v, M u u :=
      split_sum G v fun u => M u u
    have hp := split_sum G v p
    have hp' : ∑ u, p' u = ∑ u ∈ far G v, p u := Finset.sum_coe_sort (far G v) p
    rw [hp', hcS] at hbound
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hloc hdel
    rw [htr, hp, hcard]; push_cast
    linarith

/-- **Trace-norm theorem.** For every graph and every real diagonal `W`,
`‖A - W‖_* ≥ (4/3) (|V| - α(G)) + (1/3) tr W`; the trace norm is the sum of the absolute eigenvalues. -/
theorem traceNorm_ge {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hH : (G.adjMatrix ℝ - diagonal w).IsHermitian) :
    4 / 3 * ((Fintype.card V : ℝ) - G.indepNum) + 1 / 3 * ∑ u, w u ≤ ∑ i, |hH.eigenvalues i| := by
  obtain ⟨M, N, hM, hN, hMN, hX, tM, tN, -⟩ := parts hH 0
  rw [zero_smul, sub_zero] at hX
  have hNM : N * M = 0 := by
    have := congrArg conjTranspose hMN
    rwa [conjTranspose_mul, hM.isHermitian.eq, hN.isHermitian.eq, conjTranspose_zero] at this
  obtain ⟨I, hI, h⟩ := core _ V G w rfl N M hN hM hNM (by rw [← neg_sub M N, hX, neg_sub])
  have hα : (I.card : ℝ) ≤ G.indepNum := by exact_mod_cast hI.card_le_indepNum
  have htr : M.trace - N.trace = - ∑ u, w u := by
    rw [← Matrix.trace_sub, hX]; simp [Matrix.trace_sub, Matrix.trace_diagonal]
  have habs : ∑ i, |hH.eigenvalues i| = M.trace + N.trace := by
    rw [tM, tN, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [sub_zero, zero_sub]
    rcases le_total (hH.eigenvalues i) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
  rw [habs]; linarith

section Energies
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Laplacian energy `∑ |μ_i - 2m/n|`. -/
noncomputable def lapEnergy : ℝ :=
  ∑ i, |(G.isHermitian_lapMatrix ℝ).eigenvalues i - 2 * (G.edgeFinset.card : ℝ) / Fintype.card V|

/-- The signless Laplacian `D + A`. -/
def signlessLap : Matrix V V ℝ := G.degMatrix ℝ + G.adjMatrix ℝ

lemma signlessLap_herm : (signlessLap G).IsHermitian := by
  ext a b
  simp [signlessLap, SimpleGraph.degMatrix, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply, G.adj_comm a b, eq_comm]
  by_cases h : a = b
  · subst h; rfl
  · simp [h]

/-- Signless Laplacian energy `∑ |q_i - 2m/n|`. -/
noncomputable def signlessEnergy : ℝ :=
  ∑ i, |(signlessLap_herm G).eigenvalues i - 2 * (G.edgeFinset.card : ℝ) / Fintype.card V|

lemma sum_shift : ∑ u, ((G.degree u : ℝ) - 2 * (G.edgeFinset.card : ℝ) / Fintype.card V) = 0 := by
  have h : ∑ u, (G.degree u : ℝ) = 2 * G.edgeFinset.card := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [← h]; simp
  · have : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp; ring

lemma abs_split (x c : ℝ) : |x - c| = max (x - c) 0 + max (c - x) 0 := by
  rcases le_total x c with h | h
  · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]; ring

/-- **Main theorem.** `LE(G) ≥ (4/3) (n - α(G)) = (4/3) τ(G)` for every finite simple graph. -/
theorem lapEnergy_ge : 4 / 3 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  set c : ℝ := 2 * (G.edgeFinset.card : ℝ) / Fintype.card V with hc
  obtain ⟨M, N, hM, hN, hMN, hX, tM, tN, -⟩ := parts (G.isHermitian_lapMatrix ℝ) c
  have hX2 : M - N = diagonal (fun u => (G.degree u : ℝ) - c) - G.adjMatrix ℝ := by
    rw [hX]; ext a b
    by_cases h : a = b <;> simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, h]
  obtain ⟨I, hI, h⟩ := core _ V G _ rfl M N hM hN hMN hX2
  have hα : (I.card : ℝ) ≤ G.indepNum := by exact_mod_cast hI.card_le_indepNum
  have htr : M.trace - N.trace = 0 := by
    rw [← Matrix.trace_sub, hX2, Matrix.trace_sub, Matrix.trace_diagonal, sum_shift G]; simp
  rw [sum_shift G] at h
  have : lapEnergy G = M.trace + N.trace := by
    rw [tM, tN, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => abs_split _ _
  rw [this]; linarith

/-- The same bound for the signless Laplacian energy. -/
theorem signlessEnergy_ge : 4 / 3 * ((Fintype.card V : ℝ) - G.indepNum) ≤ signlessEnergy G := by
  set c : ℝ := 2 * (G.edgeFinset.card : ℝ) / Fintype.card V with hc
  obtain ⟨M, N, hM, hN, hMN, hX, tM, tN, -⟩ := parts (signlessLap_herm G) c
  have hNM : N * M = 0 := by
    have := congrArg conjTranspose hMN
    rwa [conjTranspose_mul, hM.isHermitian.eq, hN.isHermitian.eq, conjTranspose_zero] at this
  have hX2 : N - M = diagonal (fun u => c - (G.degree u : ℝ)) - G.adjMatrix ℝ := by
    rw [← neg_sub M N, hX]; ext a b
    by_cases h : a = b <;> simp [signlessLap, SimpleGraph.degMatrix, h]
  have h0 : ∑ u, (c - (G.degree u : ℝ)) = 0 := by
    have := sum_shift G
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib]; simpa [hc] using this
  obtain ⟨I, hI, h⟩ := core _ V G _ rfl N M hN hM hNM hX2
  have hα : (I.card : ℝ) ≤ G.indepNum := by exact_mod_cast hI.card_le_indepNum
  have htr : N.trace - M.trace = 0 := by
    rw [← Matrix.trace_sub, hX2, Matrix.trace_sub, Matrix.trace_diagonal, h0]; simp
  rw [h0] at h
  have : signlessEnergy G = M.trace + N.trace := by
    rw [tM, tN, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => abs_split _ _
  rw [this]; linarith

end Energies

end LapEnergy

#print axioms LapEnergy.traceNorm_ge
#print axioms LapEnergy.lapEnergy_ge
#print axioms LapEnergy.signlessEnergy_ge
