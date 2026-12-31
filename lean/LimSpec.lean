/- Limit theorem: spectral parts of a symmetric matrix, and the trace norm on sparse sets. -/
import LimWeight
import BaseLemma2

open Matrix Finset

universe u

namespace LapEnergy

section
variable {V : Type u} [Fintype V] [DecidableEq V] {X : Matrix V V ℝ}

/-- `f(X) = U diag(f(λ)) Uᵀ` -/
noncomputable def fc (hX : X.IsHermitian) (f : ℝ → ℝ) : Matrix V V ℝ :=
  (hX.eigenvectorUnitary : Matrix V V ℝ) * diagonal (fun i => f (hX.eigenvalues i)) * (hX.eigenvectorUnitary : Matrix V V ℝ)ᴴ

/-- the weight of the eigenvector `i` at the vertex `u` -/
noncomputable def wt (hX : X.IsHermitian) (u i : V) : ℝ := (hX.eigenvectorUnitary : Matrix V V ℝ) u i ^ 2

variable (hX : X.IsHermitian)

lemma UU : (hX.eigenvectorUnitary : Matrix V V ℝ)ᴴ * (hX.eigenvectorUnitary : Matrix V V ℝ) = 1 := by
  have := Unitary.coe_star_mul_self hX.eigenvectorUnitary
  simpa [star_eq_conjTranspose] using this

lemma fc_apply (f : ℝ → ℝ) (u w : V) : fc hX f u w
    = ∑ i, (hX.eigenvectorUnitary : Matrix V V ℝ) u i * f (hX.eigenvalues i) * (hX.eigenvectorUnitary : Matrix V V ℝ) w i := by
  unfold fc; rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_diagonal, conjTranspose_apply, star_trivial]

lemma fc_diag (f : ℝ → ℝ) (u : V) : fc hX f u u = ∑ i, wt hX u i * f (hX.eigenvalues i) := by
  rw [fc_apply]; exact Finset.sum_congr rfl fun i _ => by unfold wt; ring

lemma wt_nonneg (u i : V) : 0 ≤ wt hX u i := sq_nonneg _

lemma fc_diag_mono {f g : ℝ → ℝ} (h : ∀ i, f (hX.eigenvalues i) ≤ g (hX.eigenvalues i)) (u : V) : fc hX f u u ≤ fc hX g u u := by
  rw [fc_diag, fc_diag]; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (wt_nonneg hX u i)

lemma fc_psd {f : ℝ → ℝ} (h : ∀ x, 0 ≤ f x) : (fc hX f).PosSemidef :=
  (PosSemidef.diagonal fun i => h (hX.eigenvalues i)).mul_mul_conjTranspose_same _

lemma fc_id : fc hX (fun x => x) = X := by
  have := hX.spectral_theorem
  unfold fc
  simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using this.symm

lemma fc_sub (f g : ℝ → ℝ) : fc hX (fun x => f x - g x) = fc hX f - fc hX g := by
  ext u w; rw [Matrix.sub_apply, fc_apply, fc_apply, fc_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma fc_mul (f g : ℝ → ℝ) : fc hX f * fc hX g = fc hX fun x => f x * g x := by
  unfold fc
  have : ∀ A B : Matrix V V ℝ, (hX.eigenvectorUnitary : Matrix V V ℝ) * A * (hX.eigenvectorUnitary : Matrix V V ℝ)ᴴ
      * ((hX.eigenvectorUnitary : Matrix V V ℝ) * B * (hX.eigenvectorUnitary : Matrix V V ℝ)ᴴ)
      = (hX.eigenvectorUnitary : Matrix V V ℝ) * (A * ((hX.eigenvectorUnitary : Matrix V V ℝ)ᴴ * (hX.eigenvectorUnitary : Matrix V V ℝ)) * B)
        * (hX.eigenvectorUnitary : Matrix V V ℝ)ᴴ := by intro A B; simp only [Matrix.mul_assoc]
  rw [this, UU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]

lemma fc_trace (f : ℝ → ℝ) : (fc hX f).trace = ∑ i, f (hX.eigenvalues i) := by
  unfold fc; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, UU, Matrix.one_mul, Matrix.trace_diagonal]

lemma fc_symm (f : ℝ → ℝ) (u w : V) : fc hX f u w = fc hX f w u := by
  rw [fc_apply, fc_apply]; exact Finset.sum_congr rfl fun i _ => by ring

lemma fc_row (f : ℝ → ℝ) (u : V) : ∑ w, fc hX f u w ^ 2 = fc hX (fun x => f x ^ 2) u u := by
  have := congrFun (congrFun (fc_mul hX f f) u) u
  rw [Matrix.mul_apply] at this
  simp only [sq]; rw [← this]
  exact Finset.sum_congr rfl fun w _ => by rw [fc_symm hX f w u]

lemma fc_rank (f : ℝ → ℝ) : (fc hX f).rank ≤ (univ.filter fun i => f (hX.eigenvalues i) ≠ 0).card := by
  unfold fc
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
  rw [Matrix.rank_diagonal, Fintype.card_subtype]

/-- rank times Frobenius norm: on a set `I` the parts of `H` have small trace -/
lemma sparse_trace {H : Matrix V V ℝ} (hs : ∀ u w, H u w = H w u) (I : Finset V) {r F : ℝ} (hr : (H.rank : ℝ) ≤ r)
    (hF : ∑ u ∈ I, ∑ w ∈ I, H u w ^ 2 ≤ F) :
    ∃ P Q : Matrix V V ℝ, P.PosSemidef ∧ Q.PosSemidef ∧ P - Q = msk I H ∧ P.trace + Q.trace ≤ √(r * F) := by
  have hh : (msk I H).IsHermitian := by
    ext u w; simp only [msk, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    rw [hs w u]; by_cases a : u ∈ I <;> by_cases b : w ∈ I <;> simp [a, b]
  obtain ⟨P, Q, hP, hQ, -, hPQ, tP, tQ, -⟩ := parts hh 0
  rw [zero_smul, sub_zero] at hPQ
  refine ⟨P, Q, hP, hQ, hPQ, ?_⟩
  have e : P.trace + Q.trace = ∑ i, |hh.eigenvalues i| := by
    rw [tP, tQ, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by have := abs_split (hh.eigenvalues i) 0; rw [sub_zero] at this; rw [this, sub_zero]
  have r1 : (msk I H).rank ≤ H.rank := by
    have : msk I H = diagonal (fun u => if u ∈ I then (1 : ℝ) else 0) * H * diagonal (fun u => if u ∈ I then (1 : ℝ) else 0) := by
      ext u w; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]; by_cases a : u ∈ I <;> by_cases b : w ∈ I <;> simp [msk, a, b]
    rw [this]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  set Z := univ.filter fun i => hh.eigenvalues i ≠ 0 with hZ
  have r2 : (Z.card : ℝ) ≤ r := by
    have := hh.rank_eq_card_non_zero_eigs
    rw [Fintype.card_subtype] at this
    refine le_trans ?_ hr
    rw [hZ, ← this]; exact_mod_cast r1
  have s2 : ∑ i, hh.eigenvalues i ^ 2 ≤ F := by
    rw [sum_sq_eigenvalues hh]
    refine le_trans (le_of_eq ?_) hF
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    have : ∀ u, ∑ w, msk I H u w * msk I H w u = if u ∈ I then ∑ w ∈ I, H u w ^ 2 else 0 := by
      intro u
      by_cases a : u ∈ I
      · rw [if_pos a, ← Finset.sum_subset (Finset.subset_univ I) (fun w _ hw => by simp [msk, hw])]
        exact Finset.sum_congr rfl fun w hw => by simp only [msk, Matrix.of_apply, a, hw, and_self, if_true]; rw [hs w u]; ring
      · rw [if_neg a]; exact Finset.sum_eq_zero fun w _ => by simp [msk, a]
    simp only [this, Finset.sum_ite_mem, Finset.univ_inter]
  rw [e]
  have s3 : ∑ i, |hh.eigenvalues i| = ∑ i ∈ Z, |hh.eigenvalues i| := by
    rw [hZ, Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ => by by_cases h : hh.eigenvalues i = 0 <;> simp [h]
  rw [s3]
  refine Real.le_sqrt_of_sq_le ?_
  have cs := sq_sum_le_card_mul_sum_sq (s := Z) (f := fun i => |hh.eigenvalues i|)
  simp only [sq_abs] at cs
  have s4 : ∑ i ∈ Z, hh.eigenvalues i ^ 2 ≤ F := (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans s2
  have s5 : 0 ≤ ∑ i ∈ Z, hh.eigenvalues i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact cs.trans (mul_le_mul r2 s4 s5 ((Nat.cast_nonneg _).trans r2))
end

/-- choice of the cut: a window `[ω K, K)` with little weight -/
lemma exists_cut {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) {K0 ω m : ℝ} (hK0 : 0 < K0) (hω : 0 < ω) (hω1 : ω < 1)
    (J : ℕ) (hJ : 2 / ω ≤ J) (hJ0 : 0 < J) (hm : ∑ i, a i ≤ 2 * m) :
    ∃ K, K0 ≤ K ∧ K ≤ K0 * (1 / ω) ^ J ∧ ∑ i ∈ univ.filter (fun i => ω * K ≤ a i ∧ a i < K), a i ≤ ω * m := by
  have h1 : 1 < 1 / ω := by rw [lt_div_iff₀ hω]; linarith
  let Kf : ℕ → ℝ := fun j => K0 * (1 / ω) ^ j
  have mono : ∀ i j, i ≤ j → Kf i ≤ Kf j := fun i j h => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le h) hK0.le
  have step : ∀ j, ω * Kf (j + 1) = Kf j := fun j => by simp only [Kf, pow_succ]; field_simp
  by_contra hcon
  push Not at hcon
  have h2 : ∀ j ∈ Finset.range J, ω * m < ∑ i, if Kf j ≤ a i ∧ a i < Kf (j + 1) then a i else 0 := by
    intro j hj
    have := hcon (Kf (j + 1)) (by have := mono 0 (j + 1) (Nat.zero_le _); simpa [Kf] using this) (mono _ _ (Finset.mem_range.1 hj))
    rw [step, Finset.sum_filter] at this; exact this
  have h3 := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hJ0.ne') h2
  rw [Finset.sum_comm, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
  have h4 : ∑ i, ∑ j ∈ Finset.range J, (if Kf j ≤ a i ∧ a i < Kf (j + 1) then a i else 0) ≤ ∑ i, a i := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : ∃ j ∈ Finset.range J, Kf j ≤ a i ∧ a i < Kf (j + 1)
    · obtain ⟨j, hj, hh⟩ := h
      rw [Finset.sum_eq_single_of_mem j hj, if_pos hh]
      intro j' _ hne
      rw [if_neg]; rintro ⟨g1, g2⟩
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · linarith [mono (j' + 1) j hlt, hh.1]
      · linarith [mono (j + 1) j' hlt, hh.2]
    · rw [Finset.sum_eq_zero]
      · exact ha i
      · intro j hj; rw [if_neg]; exact fun hh => h ⟨j, hj, hh⟩
  have m0 : 0 ≤ m := by have := Finset.sum_nonneg fun i (_ : i ∈ (univ : Finset ι)) => ha i; linarith
  have h5 : 2 ≤ J * ω := (div_le_iff₀ hω).1 hJ
  nlinarith [mul_le_mul_of_nonneg_right h5 m0]
end LapEnergy
