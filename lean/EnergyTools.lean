/- Small tools for computing the energies of explicit graphs. -/
import FourThirds

open Matrix Finset

namespace LapEnergy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `H - c = R - R'` with `R, R'` positive semidefinite, then `∑ |μ_i - c| ≤ tr R + tr R'`. -/
lemma sum_abs_sub_le {H : Matrix V V ℝ} (hH : H.IsHermitian) (c : ℝ) {R R' : Matrix V V ℝ}
    (hR : R.PosSemidef) (hR' : R'.PosSemidef) (h : R - R' = H - c • (1 : Matrix V V ℝ)) :
    ∑ i, |hH.eigenvalues i - c| ≤ R.trace + R'.trace := by
  obtain ⟨M, N, hM, hN, hMN, hX, tM, tN, hopt⟩ := parts hH c
  have h1 := hopt R R' hR hR' h
  have h2 : N.trace ≤ R'.trace := by
    have := congrArg trace (hX.trans h.symm)
    simp only [trace_sub] at this; linarith
  calc _ = M.trace + N.trace := by
        rw [tM, tN, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => abs_split _ _
    _ ≤ _ := add_le_add h1 h2

lemma sum_abs_le {H : Matrix V V ℝ} (hH : H.IsHermitian) {R R' : Matrix V V ℝ}
    (hR : R.PosSemidef) (hR' : R'.PosSemidef) (h : R - R' = H) :
    ∑ i, |hH.eigenvalues i| ≤ R.trace + R'.trace := by
  simpa using sum_abs_sub_le hH 0 hR hR' (by simpa using h)

/-- A cover of the vertices by `k` cliques gives `α(G) ≤ k`. -/
lemma indepNum_le_of_cliqueCover (G : SimpleGraph V) {k : ℕ} (f : V → Fin k)
    (h : ∀ u v, u ≠ v → f u = f v → G.Adj u v) : G.indepNum ≤ k := by
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  rw [← hI.card_eq]
  have := Finset.card_le_card_of_injOn (s := I) (t := (univ : Finset (Fin k))) f (by simp)
    (fun a ha b hb hab => by
      by_contra hne
      exact hI.isIndepSet ha hb hne (h a b hne hab))
  simpa using this

/-- `∑ d_i b_i b_iᵀ` is positive semidefinite for `d_i ≥ 0`. -/
lemma posSemidef_gram {k : ℕ} (d : Fin k → ℝ) (hd : ∀ i, 0 ≤ d i) (b : Fin k → V → ℝ) :
    (Matrix.of fun u v => ∑ i, d i * b i u * b i v).PosSemidef := by
  have h : (Matrix.of fun u v => ∑ i, d i * b i u * b i v)
      = (Matrix.of b)ᴴ * diagonal d * Matrix.of b := by
    ext u v
    rw [Matrix.of_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal, conjTranspose_apply]
    simp only [Matrix.of_apply, star_trivial]; ring
  rw [h]
  exact (PosSemidef.diagonal hd).conjTranspose_mul_mul_same _

end LapEnergy

namespace LapEnergy
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The sum of the squares of the eigenvalues is the trace of the square. -/
lemma sum_sq_eigenvalues {H : Matrix V V ℝ} (hH : H.IsHermitian) :
    ∑ i, hH.eigenvalues i ^ 2 = (H * H).trace := by
  set U : Matrix V V ℝ := (hH.eigenvectorUnitary : Matrix V V ℝ) with hU
  have hUU : Uᴴ * U = 1 := by
    have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [star_eq_conjTranspose] using this
  have hs : H = U * diagonal hH.eigenvalues * Uᴴ := by
    have := hH.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using this
  have h2 : H * H = U * (diagonal hH.eigenvalues * diagonal hH.eigenvalues) * Uᴴ := by
    conv_lhs => rw [hs]
    calc _ = U * diagonal hH.eigenvalues * (Uᴴ * U) * diagonal hH.eigenvalues * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [h2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  exact Finset.sum_congr rfl fun i _ => sq _

lemma sum_eigenvalues {H : Matrix V V ℝ} (hH : H.IsHermitian) :
    ∑ i, hH.eigenvalues i = H.trace := by
  have := hH.trace_eq_sum_eigenvalues; simpa using this.symm

/-- A Boolean search (first argument: fuel): `noBig r n k l = true` means that no more than `k` vertices that
are pairwise not related by `r` can be chosen from the list `l`. -/
def noBig {α : Type*} (r : α → α → Bool) : ℕ → ℕ → List α → Bool
  | _, _, [] => true
  | 0, _, _ :: _ => false
  | _ + 1, 0, _ :: _ => false
  | n + 1, k + 1, x :: l => noBig r n k (l.filter fun y => !r x y) && noBig r n (k + 1) l

lemma noBig_sound (G : SimpleGraph V) (r : V → V → Bool) (hr : ∀ u v, r u v = true → G.Adj u v) (n : ℕ) :
    ∀ k l, noBig r n k l = true → ∀ I : Finset V, G.IsIndepSet (I : Set V) → (∀ x ∈ I, x ∈ l) →
      I.card ≤ k := by
  induction n with
  | zero =>
    intro k l h I _ hl
    cases l with
    | nil => 
      have : I = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by simpa using hl x hx
      rw [this]; simp
    | cons x l => simp [noBig] at h
  | succ n ih =>
    intro k l h I hI hl
    cases l with
    | nil => 
      have : I = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by simpa using hl x hx
      rw [this]; simp
    | cons x l =>
      cases k with
      | zero => simp [noBig] at h
      | succ k =>
        simp only [noBig, Bool.and_eq_true] at h
        by_cases hx : x ∈ I
        · have := ih k _ h.1 (I.erase x) (fun a ha b hb => hI (Finset.mem_of_mem_erase ha)
            (Finset.mem_of_mem_erase hb)) (fun y hy => by
              have hy' := Finset.mem_erase.1 hy
              refine List.mem_filter.2 ⟨by simpa [hy'.1] using hl y hy'.2, ?_⟩
              by_contra hc
              exact hI hx hy'.2 (Ne.symm hy'.1) (hr x y (by simpa using hc)))
          rw [Finset.card_erase_of_mem hx] at this; omega
        · exact ih (k + 1) l h.2 I hI fun y hy => by
            have := hl y hy
            rcases List.mem_cons.1 this with rfl | h
            · exact absurd hy hx
            · exact h

lemma adj_sub_diag_herm (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) :
    (G.adjMatrix ℝ - diagonal w).IsHermitian :=
  Matrix.IsHermitian.sub (by ext a b; simp [Matrix.conjTranspose_apply, SimpleGraph.adjMatrix_apply, G.adj_comm])
    (by ext a b; by_cases h : a = b
        · subst h; simp
        · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply, h, Ne.symm h])

end LapEnergy
