/- The trace-norm theorem for Hermitian matrices with entries of modulus 1 on the edges. -/
import EnergyTools
import MatrixFacts

open Matrix Finset ComplexConjugate
open scoped ComplexOrder

universe u

namespace LapEnergy
namespace Hm

section basics
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- the real quadratic form `x* Z x` -/
noncomputable def qf (Z : Matrix V V ℂ) (x : V → ℂ) : ℝ := (∑ u, ∑ w, conj (x u) * Z u w * x w).re

lemma qf_eq (Z : Matrix V V ℂ) (x : V → ℂ) : star x ⬝ᵥ (Z *ᵥ x) = ∑ u, ∑ w, conj (x u) * Z u w * x w := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, RCLike.star_def, mul_assoc]

lemma psd_of {Z : Matrix V V ℂ} (h : Z.IsHermitian) (hq : ∀ x, 0 ≤ qf Z x) : Z.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg h fun x => ?_
  rw [Complex.nonneg_iff]
  have im : (star x ⬝ᵥ (Z *ᵥ x)).im = 0 := by
    have := h.im_star_dotProduct_mulVec_self x
    simpa using this
  exact ⟨by rw [qf_eq]; exact hq x, im.symm⟩

/-- a positive semidefinite matrix is a Gram matrix -/
lemma gram {Z : Matrix V V ℂ} (hZ : Z.PosSemidef) : ∃ b : V → EuclideanSpace ℂ V, ∀ u w, Z u w = inner ℂ (b u) (b w) := by
  obtain ⟨B, hB⟩ : ∃ B : Matrix V V ℂ, Z = Bᴴ * B := by
    set U : Matrix V V ℂ := (hZ.isHermitian.eigenvectorUnitary : Matrix V V ℂ) with hU
    have hs : Z = U * diagonal (fun i => (hZ.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
      have := hZ.isHermitian.spectral_theorem
      simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using this
    refine ⟨diagonal (fun i => ((√(hZ.isHermitian.eigenvalues i) : ℝ) : ℂ)) * Uᴴ, ?_⟩
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _) (diagonal _),
      Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc]
    conv_lhs => rw [hs]
    congr 3; funext i
    simp only [Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hZ.eigenvalues_nonneg i)]
  subst hB
  refine ⟨fun u => WithLp.toLp 2 fun i => B i u, fun u w => ?_⟩
  simp [Matrix.mul_apply, PiLp.inner_apply, mul_comm]

lemma qf_gram {Z : Matrix V V ℂ} {b : V → EuclideanSpace ℂ V} (h : ∀ u w, Z u w = inner ℂ (b u) (b w)) (x : V → ℂ) :
    qf Z x = ‖∑ u, x u • b u‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, ← h, qf]
  congr 1
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by ring

lemma qf_nonneg {Z : Matrix V V ℂ} (hZ : Z.PosSemidef) (x : V → ℂ) : 0 ≤ qf Z x := by
  obtain ⟨b, hb⟩ := gram hZ; rw [qf_gram hb]; positivity
lemma dg_nonneg {Z : Matrix V V ℂ} (hZ : Z.PosSemidef) (u : V) : 0 ≤ (Z u u).re := (Complex.nonneg_iff.1 hZ.diag_nonneg).1
lemma dg_real {Z : Matrix V V ℂ} (hZ : Z.PosSemidef) (u : V) : Z u u = ((Z u u).re : ℂ) := by
  have := (Complex.nonneg_iff.1 (hZ.diag_nonneg (i := u))).2
  exact Complex.ext rfl (by simpa using this.symm)
lemma conj_apply {Z : Matrix V V ℂ} (hZ : Z.IsHermitian) (u w : V) : conj (Z u w) = Z w u := hZ.apply w u

/-- Cauchy–Schwarz -/
lemma csC {Z : Matrix V V ℂ} (hZ : Z.PosSemidef) (v : V) {D : ℝ} (hD : 0 < D) (hv : (Z v v).re ≤ D) (x : V → ℂ) :
    ‖∑ u, conj (x u) * Z u v‖ ^ 2 / D ≤ qf Z x := by
  obtain ⟨b, hb⟩ := gram hZ
  have e : ∑ u, conj (x u) * Z u v = inner ℂ (∑ u, x u • b u) (b v) := by
    rw [sum_inner]; exact Finset.sum_congr rfl fun u _ => by rw [inner_smul_left, hb]
  have e2 : (Z v v).re = ‖b v‖ ^ 2 := by rw [hb, ← inner_self_eq_norm_sq (𝕜 := ℂ)]; rfl
  rw [e, qf_gram hb, div_le_iff₀ hD]
  have h := norm_inner_le_norm (𝕜 := ℂ) (∑ u, x u • b u) (b v)
  calc _ ≤ (‖∑ u, x u • b u‖ * ‖b v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = ‖∑ u, x u • b u‖ ^ 2 * (Z v v).re := by rw [e2]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hv (sq_nonneg _)

lemma singleC {Z : Matrix V V ℂ} (hZ : Z.PosSemidef) (v : V) {D : ℝ} (hD : 0 < D) (hv : (Z v v).re ≤ D) (u : V) : ‖Z u v‖ ^ 2 / D ≤ (Z u u).re := by
  have h := csC hZ v hD hv (Pi.single u 1)
  have e : qf Z (Pi.single u 1) = (Z u u).re := by simp [qf, Pi.single_apply]
  rw [e] at h
  simpa [Pi.single_apply] using h

/-- the matrix `Z - z z*/D`, `z` the column `v` -/
noncomputable def sch (Z : Matrix V V ℂ) (v : V) (D : ℝ) : Matrix V V ℂ := Z - Matrix.of fun u w => Z u v * conj (Z w v) / D

lemma qf_sch (Z : Matrix V V ℂ) (v : V) (D : ℝ) (x : V → ℂ) : qf (sch Z v D) x = qf Z x - ‖∑ u, conj (x u) * Z u v‖ ^ 2 / D := by
  unfold qf sch
  have : ∀ u w, conj (x u) * (Z - Matrix.of fun u w => Z u v * conj (Z w v) / D : Matrix V V ℂ) u w * x w
      = conj (x u) * Z u w * x w - (conj (x u) * Z u v) * conj (conj (x w) * Z w v) / D := by
    intro u w; simp only [Matrix.sub_apply, Matrix.of_apply, map_mul, Complex.conj_conj]; ring
  simp only [this, Finset.sum_sub_distrib, Complex.sub_re]
  congr 1
  rw [← Complex.normSq_eq_norm_sq]
  have e : ∑ u, ∑ w, (conj (x u) * Z u v) * conj (conj (x w) * Z w v) / (D : ℂ) = ((Complex.normSq (∑ u, conj (x u) * Z u v) / D : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun u _ => by rw [Finset.sum_div]
  rw [e, Complex.ofReal_re]

lemma sch_psd {Z : Matrix V V ℂ} (hZ : Z.PosSemidef) (v : V) {D : ℝ} (hD : 0 < D) (hv : (Z v v).re ≤ D) : (sch Z v D).PosSemidef := by
  refine psd_of ?_ fun x => ?_
  · ext u w
    simp only [sch, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.of_apply, RCLike.star_def, map_sub, map_div₀, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    rw [conj_apply hZ.isHermitian w u]; ring
  · rw [qf_sch]; linarith [csC hZ v hD hv x]

/-- `x* W x ≤ |B| tr W[B]` if `x` is supported on `B` and has entries of modulus 1 there -/
lemma qf_le_card {W : Matrix V V ℂ} (hW : W.PosSemidef) (B : Finset V) (x : V → ℂ) (h0 : ∀ u ∉ B, x u = 0) (h1 : ∀ u ∈ B, ‖x u‖ = 1) :
    qf W x ≤ B.card * ∑ u ∈ B, (W u u).re := by
  obtain ⟨b, hb⟩ := gram hW
  have e2 : ∀ v, (W v v).re = ‖b v‖ ^ 2 := fun v => by rw [hb, ← inner_self_eq_norm_sq (𝕜 := ℂ)]; rfl
  rw [qf_gram hb]
  have e : ∑ u, x u • b u = ∑ u ∈ B, x u • b u := (Finset.sum_subset (Finset.subset_univ B) fun u _ hu => by rw [h0 u hu, zero_smul]).symm
  rw [e]
  have n : ‖∑ u ∈ B, x u • b u‖ ≤ ∑ u ∈ B, ‖b u‖ := (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun u hu => by rw [norm_smul, h1 u hu, one_mul]))
  refine (pow_le_pow_left₀ (norm_nonneg _) n 2).trans (sq_sum_le_card_mul_sum_sq.trans (le_of_eq ?_))
  congr 1; exact Finset.sum_congr rfl fun u _ => (e2 u).symm

/-- positive and negative parts -/
lemma partsC {H : Matrix V V ℂ} (hH : H.IsHermitian) :
    ∃ M N : Matrix V V ℂ, M.PosSemidef ∧ N.PosSemidef ∧ M * N = 0 ∧ M - N = H ∧
      ∑ u, (M u u).re = ∑ i, max (hH.eigenvalues i) 0 ∧ ∑ u, (N u u).re = ∑ i, max (-hH.eigenvalues i) 0 ∧
      ∀ R R' : Matrix V V ℂ, R.PosSemidef → R'.PosSemidef → R - R' = H → ∑ u, (M u u).re ≤ ∑ u, (R u u).re := by
  set U : Matrix V V ℂ := (hH.eigenvectorUnitary : Matrix V V ℂ) with hU
  have hUU : Uᴴ * U = 1 := by
    have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [star_eq_conjTranspose] using this
  have hUU' : U * Uᴴ = 1 := by
    have := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [star_eq_conjTranspose] using this
  let dc : (V → ℝ) → Matrix V V ℂ := fun d => diagonal fun i => (d i : ℂ)
  have hs : H = U * dc hH.eigenvalues * Uᴴ := by
    have := hH.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def, dc] using this
  set f : V → ℝ := fun i => max (hH.eigenvalues i) 0
  set g : V → ℝ := fun i => max (-hH.eigenvalues i) 0
  have re_tr : ∀ Z : Matrix V V ℂ, ∑ u, (Z u u).re = Z.trace.re := fun Z => by simp [Matrix.trace]
  have htr : ∀ d : V → ℝ, ∑ u, ((U * dc d * Uᴴ) u u).re = ∑ i, d i := by
    intro d
    rw [re_tr, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, Matrix.trace_diagonal]; simp
  have hpsd : ∀ d : V → ℝ, (∀ i, 0 ≤ d i) → (U * dc d * Uᴴ).PosSemidef := fun d hd =>
    (PosSemidef.diagonal fun i => by simpa using hd i).mul_mul_conjTranspose_same U
  have fg : ∀ i, f i - g i = hH.eigenvalues i := fun i => by
    simp only [f, g]; rcases le_total (hH.eigenvalues i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  refine ⟨U * dc f * Uᴴ, U * dc g * Uᴴ, hpsd f fun i => le_max_right _ _, hpsd g fun i => le_max_right _ _, ?_, ?_, htr f, htr g, ?_⟩
  · have : U * dc f * Uᴴ * (U * dc g * Uᴴ) = U * (dc f * (Uᴴ * U) * dc g) * Uᴴ := by simp only [Matrix.mul_assoc]
    rw [this, hUU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    have : (fun i => (f i : ℂ) * (g i : ℂ)) = 0 := by
      funext i; simp only [Pi.zero_apply]
      rw [← Complex.ofReal_mul]
      have : f i * g i = 0 := by
        simp only [f, g]; rcases le_total (hH.eigenvalues i) 0 with h | h
        · rw [max_eq_right h, zero_mul]
        · rw [max_eq_right (by linarith : -hH.eigenvalues i ≤ 0), mul_zero]
      rw [this]; simp
    rw [this]; simp
  · conv_rhs => rw [hs]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    congr 3; funext i; rw [← fg i]; push_cast; rfl
  · intro R R' hR hR' hRR
    rw [htr f]
    have hr : ∑ u, ((Uᴴ * R * U) u u).re = ∑ u, (R u u).re := by
      rw [re_tr, re_tr, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
    rw [← hr]
    have h1 : (Uᴴ * R * U).PosSemidef := hR.conjTranspose_mul_mul_same U
    have h2 : (Uᴴ * R' * U).PosSemidef := hR'.conjTranspose_mul_mul_same U
    have h3 : Uᴴ * R * U - Uᴴ * R' * U = dc hH.eigenvalues := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, hRR]
      conv_lhs => rw [hs]
      have : Uᴴ * (U * dc hH.eigenvalues * Uᴴ) * U = (Uᴴ * U) * dc hH.eigenvalues * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      rw [this, hUU]; simp
    refine Finset.sum_le_sum fun i _ => max_le ?_ (dg_nonneg h1 i)
    have h4 := congrArg Complex.re (congrFun (congrFun h3 i) i)
    simp only [Matrix.sub_apply, dc, Matrix.diagonal_apply_eq, Complex.sub_re, Complex.ofReal_re] at h4
    have := dg_nonneg h2 i
    linarith
end basics

/-! ### The scalar inequality at a vertex -/
/-- `r = Re t`, `q = |t|²`; `P = Σ p`, over the neighbours of the chosen vertex -/
lemma scalar {ι : Type*} [DecidableEq ι] (A : Finset ι) (μ ν p r q : ι → ℝ) {D y : ℝ} (hD : 0 < D) (hDy : D * y = 1)
    (hrq : ∀ u ∈ A, r u ^ 2 ≤ q u) (h1 : ∀ u ∈ A, q u * y ≤ μ u) (h2 : ∀ u ∈ A, (1 - 2 * r u + q u) * y ≤ ν u) (hp : ∀ u ∈ A, μ u - ν u = p u)
    (hm : ∀ u ∈ A, D ≤ max (μ u) (ν u))
    (h3 : ∀ B ⊆ A, (2 * B.card * ∑ u ∈ B, r u - (B.card : ℝ) ^ 2) * y + ((B.card : ℝ) - 1) * ∑ u ∈ B, p u + B.card * (∑ u ∈ B, (1 - 2 * r u + q u)) * y ≤ B.card * ∑ u ∈ B, μ u) :
    0 ≤ D / 3 + ∑ u ∈ A, (μ u - 2 / 3 * (1 + p u) + 2 / 3 * (r u - q u) * y) := by
  have hy0 : 0 < y := by by_contra h; push Not at h; nlinarith
  have hsqD : 0 ≤ D - 2 + y := by
    have : D - 2 + y = (D - 1) ^ 2 * y := by linear_combination (2 - D) * hDy
    rw [this]; positivity
  have hneg : ∀ u ∈ A.filter (fun u => ¬ 0 ≤ p u), 0 ≤ μ u - 2 / 3 * (1 + p u) + 2 / 3 * (r u - q u) * y := by
    intro u hu
    obtain ⟨hu, hpu⟩ := mem_filter.1 hu
    push Not at hpu
    have a1 := h1 u hu
    have a2 := h2 u hu
    have a3 := hm u hu
    have a4 := hp u hu
    rw [max_eq_right (by linarith)] at a3
    nlinarith
  rw [← Finset.sum_filter_add_sum_filter_not A (fun u => 0 ≤ p u)]
  have hnegs := Finset.sum_nonneg hneg
  set B := A.filter (fun u => 0 ≤ p u) with hB
  have BA : B ⊆ A := Finset.filter_subset _ _
  suffices h : 0 ≤ D / 3 + ∑ u ∈ B, (μ u - 2 / 3 * (1 + p u) + 2 / 3 * (r u - q u) * y) by linarith
  rcases B.eq_empty_or_nonempty with h0 | hne
  · rw [h0]; simp; positivity
  have hn1 : (1:ℝ) ≤ B.card := by exact_mod_cast hne.card_pos
  have i3 := h3 B BA
  set n : ℝ := ((B.card : ℕ) : ℝ) with hn
  set T := ∑ u ∈ B, r u with hT
  set Q := ∑ u ∈ B, q u with hQ
  set σ := ∑ u ∈ B, μ u with hσ
  set P := ∑ u ∈ B, p u with hP
  have hbs : ∑ u ∈ B, (μ u - 2 / 3 * (1 + p u) + 2 / 3 * (r u - q u) * y) = σ - 2 / 3 * (n + P) + 2 / 3 * (T - Q) * y := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, mul_one, hσ, hP, hT, hQ, hn]
  have hsq1 : ∑ u ∈ B, (1 - 2 * r u + q u) = n - 2 * T + Q := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one, hT, hQ, hn]
  rw [hsq1] at i3
  have i1 : n * D ≤ σ := by
    rw [hn, ← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun u hu => ?_
    have a3 := hm u (BA hu)
    have a4 := hp u (BA hu)
    have a5 : 0 ≤ p u := (mem_filter.1 hu).2
    rwa [max_eq_left (by linarith)] at a3
  have i2 : P + (n - 2 * T + Q) * y ≤ σ := by
    rw [← hsq1, Finset.sum_mul, hP, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun u hu => by linarith [h2 u (BA hu), hp u (BA hu)]
  rw [hbs]
  have hQ0 : 0 ≤ (n - 2 * T + Q) * y := by
    rw [← hsq1]; exact mul_nonneg (Finset.sum_nonneg fun u hu => by nlinarith [hrq u (BA hu), sq_nonneg (r u - 1)]) hy0.le
  have k1 := mul_nonneg (show 0 ≤ n - 1 by linarith) (sub_nonneg.2 i1)
  have k2 := mul_nonneg (show 0 ≤ n + 1 by linarith) (sub_nonneg.2 i2)
  have k3 := mul_nonneg (sq_nonneg n) hsqD
  have key : 3 * n * (D / 3 + (σ - 2 / 3 * (n + P) + 2 / 3 * (T - Q) * y)) = (n - 1) * (σ - n * D) + (n + 1) * (σ - (P + (n - 2 * T + Q) * y))
      + (n * σ - ((2 * n * T - n ^ 2) * y + (n - 1) * P + n * (n - 2 * T + Q) * y)) + n ^ 2 * (D - 2 + y) + (n - 2 * T + Q) * y := by ring
  have : 0 ≤ 3 * n * (D / 3 + (σ - 2 / 3 * (n + P) + 2 / 3 * (T - Q) * y)) := by rw [key]; linarith
  exact nonneg_of_mul_nonneg_right this (by linarith)

/-- the conditions on `H` relative to the graph -/
structure Phase {V : Type*} (G : SimpleGraph V) (H : Matrix V V ℂ) : Prop where
  herm : H.IsHermitian
  off : ∀ u v, ¬ G.Adj u v → H u v = 0
  one : ∀ u v, G.Adj u v → ‖H u v‖ = 1
  tri : ∀ u v w, G.Adj u v → G.Adj v w → G.Adj w u → 0 ≤ (H u v * H v w * H w u).re

section loc
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {H M N : Matrix V V ℂ} {p : V → ℝ}

lemma ent (hX : M - N = diagonal (fun u => (p u : ℂ)) - H) (u w : V) : M u w - N u w = (if u = w then (p u : ℂ) else 0) - H u w := by
  have := congrFun (congrFun hX u) w
  simpa [Matrix.diagonal_apply] using this

lemma local_ineqC (hP : Phase G H) (hM : M.PosSemidef) (hN : N.PosSemidef) (hMN : M * N = 0) (hX : M - N = diagonal (fun u => (p u : ℂ)) - H) (v : V) {D : ℝ}
    (hDdef : D = max (M v v).re (N v v).re) (hD : 0 < D) (hmin : ∀ u, G.Adj v u → D ≤ max (M u u).re (N u u).re) :
    0 ≤ (M v v).re - 2 / 3 * p v + ∑ u ∈ G.neighborFinset v, ((M u u).re - 2 / 3 * p u - 2 / 3) + ∑ u ∈ far G v, ‖M u v‖ ^ 2 / D := by
  have hMD : (M v v).re ≤ D := hDdef ▸ le_max_left _ _
  have hND : (N v v).re ≤ D := hDdef ▸ le_max_right _ _
  have hdiag : ∀ u, (M u u).re - (N u u).re = p u := fun u => by
    have := congrArg Complex.re (ent hX u u)
    rw [hP.off u u (G.irrefl)] at this; simpa using this
  have hNuv : ∀ u, G.Adj v u → N u v = M u v + H u v := fun u hu => by
    have := ent hX u v; rw [if_neg hu.ne'] at this; linear_combination -this
  have hfar : ∀ u ∈ far G v, N u v = M u v := fun u hu => by
    simp only [far, mem_filter, mem_univ, true_and] at hu
    have := ent hX u v; rw [if_neg hu.1, hP.off u v (fun h => hu.2 h.symm)] at this; linear_combination -this
  set y := D⁻¹ with hy
  have hy0 : 0 < y := inv_pos.mpr hD
  have hDy : D * y = 1 := mul_inv_cancel₀ hD.ne'
  -- phases removed: `t u = - M u v * conj (H u v)`
  let t : V → ℂ := fun u => -(conj (H u v) * M u v)
  have hh : ∀ u, G.Adj v u → conj (H u v) * H u v = 1 := fun u hu => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hP.one u v hu.symm]; norm_num
  have t1 : ∀ u, G.Adj v u → ‖t u‖ ^ 2 = ‖M u v‖ ^ 2 := fun u hu => by
    simp only [t]; rw [norm_neg, norm_mul, Complex.norm_conj, hP.one u v hu.symm, one_mul]
  have t2 : ∀ u, G.Adj v u → conj (H u v) * N u v = 1 - t u := fun u hu => by
    simp only [t]; rw [hNuv u hu, mul_add, hh u hu]; ring
  have nsq : ∀ z : ℂ, ‖1 - z‖ ^ 2 = 1 - 2 * z.re + ‖z‖ ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]; simp; ring
  have t3 : ∀ u, G.Adj v u → ‖N u v‖ ^ 2 = 1 - 2 * (t u).re + ‖t u‖ ^ 2 := fun u hu => by
    rw [← nsq, ← t2 u hu, norm_mul, Complex.norm_conj, hP.one u v hu.symm, one_mul]
  -- the entry `(M N) v v`
  have hs : ∑ u ∈ G.neighborFinset v, ((t u).re - ‖t u‖ ^ 2) = (M v v).re * (N v v).re + ∑ u ∈ far G v, ‖M u v‖ ^ 2 := by
    have h0 := congrArg Complex.re (congrFun (congrFun hMN v) v)
    rw [Matrix.mul_apply, Complex.re_sum, split_sum G v] at h0
    have a0 : (M v v * N v v).re = (M v v).re * (N v v).re := by
      rw [dg_real hM v, dg_real hN v, ← Complex.ofReal_mul]; simp
    have a1 : ∀ u ∈ G.neighborFinset v, (M v u * N u v).re = -((t u).re - ‖t u‖ ^ 2) := by
      intro u hu
      have hu : G.Adj v u := by simpa using hu
      rw [← conj_apply hM.isHermitian u v, hNuv u hu, mul_add, Complex.add_re, t1 u hu]
      have : (conj (M u v) * M u v).re = ‖M u v‖ ^ 2 := by rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [this]
      have : (conj (M u v) * H u v).re = -(t u).re := by
        simp only [t]; rw [← Complex.conj_re, map_mul, Complex.conj_conj, Complex.neg_re, neg_neg, mul_comm]
      rw [this]; ring
    have a2 : ∀ u ∈ far G v, (M v u * N u v).re = ‖M u v‖ ^ 2 := by
      intro u hu
      rw [← conj_apply hM.isHermitian u v, hfar u hu, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [a0, Finset.sum_congr rfl a1, Finset.sum_congr rfl a2, Finset.sum_neg_distrib] at h0
    simp only [Matrix.zero_apply, Complex.zero_re] at h0; linarith
  -- the scalar inequality
  have main := scalar (G.neighborFinset v) (fun u => (M u u).re) (fun u => (N u u).re) p (fun u => (t u).re) (fun u => ‖t u‖ ^ 2) hD hDy
    (fun u _ => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith [mul_self_nonneg (t u).im])
    (fun u hu => by have := singleC hM v hD hMD u; rw [t1 u (by simpa using hu)]; exact this)
    (fun u hu => by have := singleC hN v hD hND u; rw [← t3 u (by simpa using hu)]; exact this)
    (fun u _ => hdiag u) (fun u hu => hmin u (by simpa using hu)) (by
      intro B hBA
      have hBadj : ∀ u ∈ B, G.Adj v u := fun u hu => by simpa using hBA hu
      set n : ℝ := ((B.card : ℕ) : ℝ) with hn
      let x : V → ℂ := fun u => if u ∈ B then H u v else 0
      have x0 : ∀ u ∉ B, x u = 0 := fun u hu => by simp only [x]; rw [if_neg hu]
      have x1 : ∀ u ∈ B, x u = H u v := fun u hu => by simp only [x]; rw [if_pos hu]
      have x2 : ∀ u ∈ B, ‖x u‖ = 1 := fun u hu => by rw [x1 u hu]; exact hP.one u v (hBadj u hu).symm
      have sB : ∀ f : V → ℂ, ∑ u, conj (x u) * f u = ∑ u ∈ B, conj (H u v) * f u := fun f =>
        (Finset.sum_subset (Finset.subset_univ B) fun u _ hu => by rw [x0 u hu]; simp).symm.trans (Finset.sum_congr rfl fun u hu => by rw [x1 u hu])
      set S : ℂ := ∑ u ∈ B, t u with hS
      have b1 := csC hM v hD hMD x
      have e1 : ∑ u, conj (x u) * M u v = -S := by
        rw [sB, hS, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun u _ => by simp only [t]; ring
      rw [e1, norm_neg] at b1
      have b3 := qf_le_card (sch_psd hN v hD hND) B x x0 x2
      rw [qf_sch] at b3
      have e3 : ∑ u, conj (x u) * N u v = n - S := by
        rw [sB, Finset.sum_congr rfl fun u hu => t2 u (hBadj u hu), Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]; simp [hn, hS]
      have e4 : ∑ u ∈ B, (sch N v D u u).re = ∑ u ∈ B, (N u u).re - (∑ u ∈ B, (1 - 2 * (t u).re + ‖t u‖ ^ 2)) * y := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u hu => ?_
        simp only [sch, Matrix.sub_apply, Matrix.of_apply, Complex.sub_re]
        rw [Complex.mul_conj, ← Complex.ofReal_div, Complex.ofReal_re, Complex.normSq_eq_norm_sq, t3 u (hBadj u hu)]; rfl
      rw [e3, e4] at b3
      -- `x* X x ≤ Σ p`
      have b2 : qf M x ≤ qf N x + ∑ u ∈ B, p u := by
        have : qf M x - qf N x = (∑ u, ∑ w, conj (x u) * ((if u = w then (p u : ℂ) else 0) - H u w) * x w).re := by
          unfold qf
          rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun w _ => by rw [← ent hX u w]; ring
        have le : (∑ u, ∑ w, conj (x u) * ((if u = w then (p u : ℂ) else 0) - H u w) * x w).re ≤ ∑ u ∈ B, p u := by
          rw [Complex.re_sum]
          have : ∀ u, (∑ w, conj (x u) * ((if u = w then (p u : ℂ) else 0) - H u w) * x w).re ≤ if u ∈ B then p u else 0 := by
            intro u
            by_cases hu : u ∈ B
            · rw [if_pos hu, Complex.re_sum]
              have term : ∀ w, (conj (x u) * ((if u = w then (p u : ℂ) else 0) - H u w) * x w).re ≤ if u = w then p u else 0 := by
                intro w
                by_cases huw : u = w
                · subst huw
                  rw [if_pos rfl, if_pos rfl, hP.off u u G.irrefl, sub_zero, x1 u hu]
                  have : conj (H u v) * (p u : ℂ) * H u v = p u := by linear_combination (p u : ℂ) * hh u (hBadj u hu)
                  rw [this, Complex.ofReal_re]
                · rw [if_neg huw, if_neg huw]
                  by_cases hw : w ∈ B
                  · by_cases hadj : G.Adj u w
                    · rw [x1 u hu, x1 w hw, conj_apply hP.herm u v]
                      have := hP.tri v u w (hBadj u hu) hadj (hBadj w hw).symm
                      have e : (H v u * (0 - H u w) * H w v).re = -(H v u * H u w * H w v).re := by
                        rw [← Complex.neg_re]; congr 1; ring
                      rw [e]; linarith
                    · rw [hP.off u w hadj]; simp
                  · rw [x0 w hw]; simp
              refine (Finset.sum_le_sum fun w _ => term w).trans (by simp)
            · rw [if_neg hu, x0 u hu]; simp
          refine (Finset.sum_le_sum fun u _ => this u).trans (by simp)
        linarith
      have e5 : ∑ u ∈ B, (N u u).re = ∑ u ∈ B, (M u u).re - ∑ u ∈ B, p u := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun u _ => by linarith [hdiag u]
      rw [e5] at b3
      have e6 : ‖S‖ ^ 2 / D - ‖(n : ℂ) - S‖ ^ 2 / D = (2 * n * ∑ u ∈ B, (t u).re - n ^ 2) * y := by
        have : ‖(n : ℂ) - S‖ ^ 2 = n ^ 2 - 2 * n * S.re + ‖S‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]; simp; ring
        rw [this, hS, Complex.re_sum, div_eq_mul_inv, div_eq_mul_inv]; ring
      linarith)
  -- step 1
  refine main.trans ?_
  have e1 : ∑ u ∈ G.neighborFinset v, ((M u u).re - 2 / 3 * (1 + p u) + 2 / 3 * ((t u).re - ‖t u‖ ^ 2) * y)
      = ∑ u ∈ G.neighborFinset v, ((M u u).re - 2 / 3 * p u - 2 / 3) + 2 / 3 * (∑ u ∈ G.neighborFinset v, ((t u).re - ‖t u‖ ^ 2)) * y := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  have e2 : ∑ u ∈ far G v, ‖M u v‖ ^ 2 / D = (∑ u ∈ far G v, ‖M u v‖ ^ 2) * y := by rw [Finset.sum_mul]; rfl
  have hF : 0 ≤ (∑ u ∈ far G v, ‖M u v‖ ^ 2) * y := mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hy0.le
  rw [e1, e2, hs]
  have hpv := hdiag v
  have hm := dg_nonneg hM v
  have hn := dg_nonneg hN v
  rcases le_total (M v v).re (N v v).re with h | h
  · have hDe : D = (N v v).re := by rw [hDdef, max_eq_right h]
    have : (M v v).re * (N v v).re * y = (M v v).re := by rw [← hDe, mul_assoc, hDy, mul_one]
    nlinarith
  · have hDe : D = (M v v).re := by rw [hDdef, max_eq_left h]
    have : (M v v).re * (N v v).re * y = (N v v).re := by rw [← hDe, mul_comm D, mul_assoc, hDy, mul_one]
    nlinarith
end loc

theorem coreC (k : ℕ) : ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (H : Matrix V V ℂ) (p : V → ℝ),
    Fintype.card V = k → Phase G H → ∀ M N : Matrix V V ℂ, M.PosSemidef → N.PosSemidef → M * N = 0 →
      M - N = diagonal (fun u => (p u : ℂ)) - H →
      ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ 2 / 3 * ((Fintype.card V : ℝ) - I.card + ∑ u, p u) ≤ ∑ u, (M u u).re := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro V _ _ G _ H p hk hP M N hM hN hMN hX
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨∅, by simp, by simp⟩
  obtain ⟨v, -, hv⟩ := Finset.exists_min_image (univ : Finset V) (fun u => max (M u u).re (N u u).re) univ_nonempty
  set D := max (M v v).re (N v v).re with hD
  have hMD : (M v v).re ≤ D := le_max_left _ _
  have hND : (N v v).re ≤ D := le_max_right _ _
  have hD0 : 0 ≤ D := (dg_nonneg hM v).trans hMD
  have hfar : ∀ u ∈ far G v, N u v = M u v := fun u hu => by
    simp only [far, mem_filter, mem_univ, true_and] at hu
    have := ent hX u v; rw [if_neg hu.1, hP.off u v (fun h => hu.2 h.symm)] at this; linear_combination -this
  let S := {u // u ∈ far G v}
  let G' : SimpleGraph S := G.comap Subtype.val
  let H' : Matrix S S ℂ := H.submatrix Subtype.val Subtype.val
  have hP' : Phase G' H' := ⟨hP.herm.submatrix _, fun a b h => hP.off a b h, fun a b h => hP.one a b h, fun a b c h1 h2 h3 => hP.tri a b c h1 h2 h3⟩
  have hXS : (M - N).submatrix (Subtype.val : S → V) Subtype.val = diagonal (fun u : S => (p u : ℂ)) - H' := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, ent hX, Matrix.diagonal_apply, H']
    by_cases h : a = b
    · simp [h]
    · simp [h, Subtype.coe_injective.ne h]
  have hH : (diagonal (fun u : S => (p u : ℂ)) - H').IsHermitian := by
    rw [← hXS]; exact (hM.isHermitian.sub hN.isHermitian).submatrix _
  obtain ⟨M', N', hM', hN', hMN', hX', -, -, hopt⟩ := partsC hH
  have hcard : (Fintype.card V : ℝ) = 1 + (G.neighborFinset v).card + (far G v).card := by
    have := split_sum G v (fun _ => (1:ℝ)); simpa using this
  have hcS : Fintype.card S = (far G v).card := by simp [S]
  have hlt : Fintype.card S < k := by
    rw [← hk, hcS]; exact Finset.card_lt_univ_of_notMem (x := v) (by simp [far])
  obtain ⟨I', hI', hbound⟩ := ih _ hlt S G' H' (fun u => p u) rfl hP' M' N' hM' hN' hMN' hX'
  have hsub : ∀ f : V → ℝ, ∑ a : S, f a = ∑ u ∈ far G v, f u := fun f => Finset.sum_coe_sort (far G v) f
  have hdel : ∑ a, (M' a a).re ≤ ∑ u ∈ far G v, ((M u u).re - ‖M u v‖ ^ 2 / D) := by
    rcases hD0.eq_or_lt with h0 | hpos
    · have h := hopt (M.submatrix Subtype.val Subtype.val) (N.submatrix Subtype.val Subtype.val) (hM.submatrix _) (hN.submatrix _) (by rw [← hXS]; rfl)
      refine h.trans (le_of_eq ?_)
      rw [← h0]; simp only [div_zero, sub_zero]
      exact hsub fun u => (M u u).re
    · have h := hopt ((sch M v D).submatrix Subtype.val Subtype.val) ((sch N v D).submatrix Subtype.val Subtype.val)
        ((sch_psd hM v hpos hMD).submatrix _) ((sch_psd hN v hpos hND).submatrix _) (by
          rw [← hXS]; ext a b
          simp [sch, hfar a a.2, hfar b b.2])
      refine h.trans (le_of_eq ?_)
      rw [← hsub]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [sch, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.of_apply, Complex.sub_re]
      rw [Complex.mul_conj, ← Complex.ofReal_div, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hloc : 0 ≤ (M v v).re - 2 / 3 * p v + ∑ u ∈ G.neighborFinset v, ((M u u).re - 2 / 3 * p u - 2 / 3) + ∑ u ∈ far G v, ‖M u v‖ ^ 2 / D := by
    rcases hD0.eq_or_lt with h0 | hpos
    · have m0 : (M v v).re = 0 := le_antisymm (hMD.trans h0.ge) (dg_nonneg hM v)
      have n0 : (N v v).re = 0 := le_antisymm (hND.trans h0.ge) (dg_nonneg hN v)
      have pv : p v = 0 := by
        have := congrArg Complex.re (ent hX v v)
        rw [hP.off v v G.irrefl] at this; simp [m0, n0] at this; exact this.symm
      have col : ∀ {Z : Matrix V V ℂ}, Z.PosSemidef → (Z v v).re = 0 → ∀ u, Z u v = 0 := by
        intro Z hZ hz u
        by_contra hne
        have hpos : 0 < ‖Z u v‖ ^ 2 := by positivity
        have hu := dg_nonneg hZ u
        have := singleC hZ v (D := ‖Z u v‖ ^ 2 / ((Z u u).re + 1)) (by positivity) (by rw [hz]; positivity) u
        rw [div_div_eq_mul_div, mul_div_assoc, mul_comm, div_mul_eq_mul_div, mul_div_assoc, div_self hpos.ne'] at this
        linarith
      have hnb : G.neighborFinset v = ∅ := by
        ext u; simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
        intro hu
        have := ent hX u v
        rw [if_neg hu.ne', col hM m0, col hN n0] at this
        have h1 := hP.one u v hu.symm
        rw [show H u v = 0 by linear_combination this] at h1; norm_num at h1
      rw [hnb, m0, pv, ← h0]; simp
    · exact local_ineqC hP hM hN hMN hX v hD hpos fun u _ => hv u (mem_univ u)
  obtain ⟨I, hI, hc⟩ := lift_indep (far G v) {v} (by simp) (by simp [far]) (by
    intro a ha z hz hadj
    rw [Finset.mem_singleton.1 ha] at hadj
    simp only [far, mem_filter, mem_univ, true_and] at hz
    exact hz.2 hadj) hI'
  refine ⟨I, hI, ?_⟩
  rw [hc, Finset.card_singleton]
  have htr : ∑ u, (M u u).re = (M v v).re + ∑ u ∈ G.neighborFinset v, (M u u).re + ∑ u ∈ far G v, (M u u).re := split_sum G v _
  have hp := split_sum G v p
  rw [hsub p, hcS] at hbound
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hloc hdel
  rw [htr, hp, hcard]; push_cast
  linarith
end Hm

/-- **The trace-norm theorem for Hermitian matrices.** Let `H` be a Hermitian matrix with `|H u v| = 1` on the edges of `G` and `H u v = 0`
elsewhere (also on the diagonal), such that `Re (H u v * H v w * H w u) ≥ 0` for every triangle `u v w`. Then for every real diagonal `W`,
`‖H - W‖_* ≥ (4/3) (|V| - α(G)) + (1/3) tr W`. -/
theorem traceNorm_ge_hermitian {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (H : Matrix V V ℂ)
    (off : ∀ u v, ¬ G.Adj u v → H u v = 0) (one : ∀ u v, G.Adj u v → ‖H u v‖ = 1)
    (tri : ∀ u v w, G.Adj u v → G.Adj v w → G.Adj w u → 0 ≤ (H u v * H v w * H w u).re)
    (w : V → ℝ) (herm : H.IsHermitian) (hH : (H - diagonal fun u => (w u : ℂ)).IsHermitian) :
    4 / 3 * ((Fintype.card V : ℝ) - G.indepNum) + 1 / 3 * ∑ u, w u ≤ ∑ i, |hH.eigenvalues i| := by
  obtain ⟨M, N, hM, hN, hMN, hX, tM, tN, -⟩ := Hm.partsC hH
  have hNM : N * M = 0 := by
    have := congrArg conjTranspose hMN
    rwa [conjTranspose_mul, hM.isHermitian.eq, hN.isHermitian.eq, conjTranspose_zero] at this
  obtain ⟨I, hI, h⟩ := Hm.coreC _ V G H w rfl ⟨herm, off, one, tri⟩ N M hN hM hNM (by rw [← neg_sub M N, hX, neg_sub])
  have hα : (I.card : ℝ) ≤ G.indepNum := by exact_mod_cast hI.card_le_indepNum
  have htr : ∑ u, (M u u).re - ∑ u, (N u u).re = - ∑ u, w u := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have := congrArg Complex.re (congrFun (congrFun hX u) u)
    simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Complex.sub_re, Complex.ofReal_re, off u u G.irrefl, Complex.zero_re] at this
    linarith
  have habs : ∑ i, |hH.eigenvalues i| = ∑ u, (M u u).re + ∑ u, (N u u).re := by
    rw [tM, tN, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simpa using abs_split (hH.eigenvalues i) 0
  rw [habs]; linarith

/-- **Oriented graphs.** `r u v` says that the edge `uv` is directed from `u` to `v`; `S` is the skew-symmetric adjacency matrix (`1` if `u → v`,
`-1` if `v → u`), and `H = i S`. Then `‖i S - W‖_* ≥ (4/3) (|V| - α(G)) + (1/3) tr W` for every real diagonal `W`. -/
theorem traceNorm_ge_oriented {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Matrix V V ℝ)
    (skew : ∀ u v, S v u = -S u v) (off : ∀ u v, ¬ G.Adj u v → S u v = 0) (one : ∀ u v, G.Adj u v → S u v = 1 ∨ S u v = -1)
    (w : V → ℝ) (hH : ((Matrix.of fun u v => Complex.I * (S u v : ℂ) : Matrix V V ℂ) - diagonal fun u => (w u : ℂ)).IsHermitian) :
    4 / 3 * ((Fintype.card V : ℝ) - G.indepNum) + 1 / 3 * ∑ u, w u ≤ ∑ i, |hH.eigenvalues i| := by
  refine traceNorm_ge_hermitian G _ (fun u v h => by simp [off u v h]) (fun u v h => ?_) (fun u v x _ _ _ => ?_) w ?_ hH
  · rw [Matrix.of_apply, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    rcases one u v h with h | h <;> rw [h] <;> norm_num
  · simp only [Matrix.of_apply]
    have : Complex.I * (S u v : ℂ) * (Complex.I * (S v x : ℂ)) * (Complex.I * (S x u : ℂ)) = -Complex.I * ((S u v * S v x * S x u : ℝ) : ℂ) := by
      push_cast; linear_combination (Complex.I * (S u v : ℂ) * (S v x : ℂ) * (S x u : ℂ)) * Complex.I_mul_I
    rw [this]; simp
  · ext u v
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [skew u v]; push_cast; ring

/-- **The condition on triangles cannot be dropped:** for `G = K₄`, `H = -A(K₄)` (all signs negative) and `W = I`, the trace norm of
`H - W` is 4, but `(4/3) τ + (1/3) tr W = 16/3`. -/
theorem signed_K4 (hH : (-(⊤ : SimpleGraph (Fin 4)).adjMatrix ℝ - diagonal fun _ => (1 : ℝ)).IsHermitian) :
    ∑ i, |hH.eigenvalues i| = 4 ∧
    4 / 3 * ((Fintype.card (Fin 4) : ℝ) - (⊤ : SimpleGraph (Fin 4)).indepNum) + 1 / 3 * ∑ _u : Fin 4, (1 : ℝ) = 16 / 3 := by
  have J : (Matrix.of fun _ _ : Fin 4 => (1 : ℝ)).PosSemidef := by
    have := posSemidef_gram (V := Fin 4) (fun _ : Fin 1 => 1) (fun _ => zero_le_one) (fun _ _ => 1)
    convert this using 1; ext a b; simp
  have e : (0 : Matrix (Fin 4) (Fin 4) ℝ) - Matrix.of (fun _ _ : Fin 4 => (1 : ℝ)) = -(⊤ : SimpleGraph (Fin 4)).adjMatrix ℝ - diagonal fun _ => (1 : ℝ) := by
    ext a b; by_cases h : a = b <;> simp [h]
  have t : (Matrix.of fun _ _ : Fin 4 => (1 : ℝ)).trace = 4 := by simp [Matrix.trace]
  constructor
  · apply le_antisymm
    · have := sum_abs_le hH Matrix.PosSemidef.zero J e
      rwa [t, Matrix.trace_zero, zero_add] at this
    · have h1 : ∑ i, hH.eigenvalues i = -4 := by
        rw [sum_eigenvalues hH, ← e, Matrix.trace_sub, t]; simp
      have h2 : -∑ i, hH.eigenvalues i ≤ ∑ i, |hH.eigenvalues i| := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun i _ => neg_le_abs _
      linarith
  · have a : (⊤ : SimpleGraph (Fin 4)).indepNum = 1 := by
      apply le_antisymm
      · exact indepNum_le_of_cliqueCover ⊤ (fun _ => (0 : Fin 1)) fun u v h _ => h
      · have : (⊤ : SimpleGraph (Fin 4)).IsIndepSet (({0} : Finset (Fin 4)) : Set (Fin 4)) := by simp
        simpa using this.card_le_indepNum
    rw [a]; norm_num
end LapEnergy
#print axioms LapEnergy.traceNorm_ge_hermitian
#print axioms LapEnergy.traceNorm_ge_oriented
#print axioms LapEnergy.signed_K4
