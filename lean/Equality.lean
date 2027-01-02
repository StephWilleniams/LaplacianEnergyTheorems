/- The equality case of the trace-norm theorem, and strictness for the two energies.
The first half of `local_eq` repeats `local_ineq` of FourThirds.lean, whose intermediate inequalities are needed. -/
import MatrixFacts
import Limit

open Matrix Finset

universe u

namespace LapEnergy

section
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

set_option maxHeartbeats 1000000 in
/-- If the local inequality is an equality, then `v` has exactly one neighbour `u`, and the entries at `u`, `v` are those of `K₂` with `p = 1`. -/
lemma local_eq (p : V → ℝ) {M N : Matrix V V ℝ} (hM : M.PosSemidef) (hN : N.PosSemidef)
    (hMN : M * N = 0) (hX : M - N = diagonal p - G.adjMatrix ℝ) (v : V) {D : ℝ}
    (hDdef : D = max (M v v) (N v v)) (hD : 0 < D)
    (hmin : ∀ u, G.Adj v u → D ≤ max (M u u) (N u u))
    (heq : M v v - 2 / 3 * p v + ∑ u ∈ G.neighborFinset v, (M u u - 2 / 3 * p u - 2 / 3) + ∑ u ∈ far G v, M u v ^ 2 / D ≤ 0) :
    ∃ u, G.neighborFinset v = {u} ∧ p v = 1 ∧ p u = 1 ∧ M v v = 1 ∧ M u u = 1 ∧ M u v = -1 ∧ N u u = 0 ∧ ∀ x ∈ far G v, M x v = 0 := by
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
  have tot := step1.trans heq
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
  rw [← Finset.sum_filter_add_sum_filter_not (G.neighborFinset v) (fun u => 0 ≤ p u)] at tot
  have hnegs := Finset.sum_nonneg hneg
  set B := (G.neighborFinset v).filter (fun u => 0 ≤ p u) with hB
  have hBadj : ∀ u ∈ B, G.Adj v u := by intro u hu; simp [hB] at hu; exact hu.1
  rcases B.eq_empty_or_nonempty with h0 | hne
  · rw [h0, Finset.sum_empty] at tot; linarith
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
  have hQ0 : 0 ≤ (n - 2 * T + Q) * y := by
    rw [← hsq1]; exact mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hy0.le
  have k1 := mul_nonneg (show 0 ≤ n - 1 by linarith) (sub_nonneg.2 i1)
  have k2 := mul_nonneg (show 0 ≤ n + 1 by linarith) (sub_nonneg.2 i2)
  have k3 := mul_nonneg (sq_nonneg n) hsqD
  have key : 3 * n * (D / 3 + (σ - 2 / 3 * (n + P) + 2 / 3 * (T - Q) * y)) = (n - 1) * (σ - n * D) + (n + 1) * (σ - (P + (n - 2 * T + Q) * y))
      + (n * σ - (T ^ 2 * y + (n - 1) * P + (n * (n - 2 * T + Q) - (n - T) ^ 2) * y)) + n ^ 2 * (D - 2 + y) + (n - 2 * T + Q) * y := by ring
  rw [hbs] at tot
  have le0 : D / 3 + (σ - 2 / 3 * (n + P) + 2 / 3 * (T - Q) * y) ≤ 0 := by linarith
  have key0 : 3 * n * (D / 3 + (σ - 2 / 3 * (n + P) + 2 / 3 * (T - Q) * y)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) le0
  rw [key] at key0
  have z1 : (n - 1) * (σ - n * D) = 0 := by linarith
  have z2 : (n + 1) * (σ - (P + (n - 2 * T + Q) * y)) = 0 := by linarith
  have z3 : n * σ - (T ^ 2 * y + (n - 1) * P + (n * (n - 2 * T + Q) - (n - T) ^ 2) * y) = 0 := by linarith
  have z4 : n ^ 2 * (D - 2 + y) = 0 := by linarith
  have z5 : (n - 2 * T + Q) * y = 0 := by linarith
  have n0 : n ≠ 0 := by linarith
  have D1 : D = 1 := by
    have h1 : D - 2 + y = 0 := (mul_eq_zero.1 z4).resolve_left (pow_ne_zero 2 n0)
    have : (D - 1) ^ 2 = 0 := by linear_combination D * h1 - hDy
    have := pow_eq_zero_iff (two_ne_zero) |>.1 this
    linarith
  have y1 : y = 1 := by rw [hy, D1, inv_one]
  have q0 : n - 2 * T + Q = 0 := by rw [y1, mul_one] at z5; exact z5
  have tB : ∀ u ∈ B, t u = 1 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => sq_nonneg (1 - t u)).1 (hsq1.trans q0)
    intro u hu
    have := pow_eq_zero_iff (two_ne_zero) |>.1 (h u hu)
    linarith
  have Tn : T = n := by rw [hT, Finset.sum_congr rfl tB]; simp [hn]
  have sP : σ = P := by
    have := (mul_eq_zero.1 z2).resolve_left (by linarith)
    rw [q0, zero_mul] at this; linarith
  have Pn : P = n ^ 2 := by
    rw [Tn, y1, sP] at z3; rw [Tn] at q0; linear_combination z3 + n * q0
  have n1 : n = 1 := by
    by_contra h
    have h1 : σ - n * D = 0 := (mul_eq_zero.1 z1).resolve_left (sub_ne_zero.2 h)
    rw [sP, Pn, D1] at h1
    exact h (by have : n * (n - 1) = 0 := by linear_combination h1
                have := (mul_eq_zero.1 this).resolve_left n0; linarith)
  obtain ⟨u, hu⟩ := Finset.card_eq_one.1 (show B.card = 1 by rw [hn] at n1; exact_mod_cast n1)
  have huB : u ∈ B := by rw [hu]; simp
  have pu : p u = 1 := by rw [hP, hu, Finset.sum_singleton, n1] at Pn; linarith
  have Mu : M u u = 1 := by rw [hσ, hP, hu, Finset.sum_singleton, Finset.sum_singleton] at sP; linarith
  have Muv : M u v = -1 := by have := tB u huB; simp only [ht] at this; linarith
  -- the negative neighbours have t = 0
  have hneg0 : ∑ u ∈ (G.neighborFinset v).filter (fun u => ¬ 0 ≤ p u), b u = 0 := by
    have : 0 ≤ D / 3 + (σ - 2 / 3 * (n + P) + 2 / 3 * (T - Q) * y) := by
      refine nonneg_of_mul_nonneg_right (a := 3 * n) ?_ (by linarith)
      rw [key, z1, z2, z3, z4, z5]; norm_num
    linarith
  have tneg : ∀ w ∈ (G.neighborFinset v).filter (fun u => ¬ 0 ≤ p u), t w = 0 := by
    intro w hw
    have hb0 := (Finset.sum_eq_zero_iff_of_nonneg hneg).1 hneg0 w hw
    simp only [mem_filter, SimpleGraph.mem_neighborFinset, not_le] at hw
    have h1 := single hM hMD w
    have h2 := single hN hND w
    rw [hadj w hw.1] at h2
    have h3 := hmin w hw.1
    have h4 := hdiag w
    rw [max_eq_right (by linarith)] at h3
    simp only [hb, ht, y1, D1, mul_one] at hb0 h1 h2 h3 ⊢
    have e1 : M w w = M w v ^ 2 := by linarith
    have e2 : M w w = 1 + p w := by linarith
    have e3 : N w w = (1 + M w v) ^ 2 := by linarith
    have e4 : M w v * (M w v + 2) = 0 := by linear_combination e2 - e3 - h4
    rcases mul_eq_zero.1 e4 with h | h
    · rw [h]; ring
    · have : M w v = -2 := by linarith
      rw [this] at e1; linarith
  -- the vertex v
  have s0 : ∑ u ∈ G.neighborFinset v, t u * (1 - t u) = 0 := by
    refine Finset.sum_eq_zero fun w hw => ?_
    by_cases h : 0 ≤ p w
    · rw [tB w (by rw [hB]; exact mem_filter.2 ⟨hw, h⟩)]; ring
    · rw [tneg w (mem_filter.2 ⟨hw, h⟩)]; ring
  rw [s0] at hs
  have m0 := diag_nn hM v
  have n0' := diag_nn hN v
  have ξ0 : 0 ≤ ∑ u ∈ far G v, M u v ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have mn : M v v * N v v = 0 := by linarith [mul_nonneg m0 n0']
  have ξz : ∑ u ∈ far G v, M u v ^ 2 = 0 := by linarith
  have far0 : ∀ x ∈ far G v, M x v = 0 := fun x hx => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => sq_nonneg (M u v)).1 ξz x hx
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have hpv := hdiag v
  have Nv : N v v = 0 := by
    rcases mul_eq_zero.1 mn with h | h
    · exfalso
      have h1 : N v v = 1 := by rw [D1, h, max_eq_right n0'] at hDdef; exact hDdef.symm
      -- then the sum is at least 2/3
      have e1 : ∑ u ∈ far G v, M u v ^ 2 / D = 0 := by rw [← Finset.sum_div, ξz, zero_div]
      rw [e1, h] at heq
      have e2 : ∑ u ∈ G.neighborFinset v, b u = ∑ u ∈ G.neighborFinset v, (M u u - 2 / 3 * p u - 2 / 3) := by
        have : ∑ u ∈ G.neighborFinset v, b u = ∑ u ∈ G.neighborFinset v, (M u u - 2 / 3 * p u - 2 / 3)
            + 2 / 3 * (∑ u ∈ G.neighborFinset v, t u * (1 - t u)) * y := by
          rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ => by simp only [hb]; ring
        rw [this, s0]; ring
      have e3 : D / 3 + ∑ u ∈ G.neighborFinset v, b u = 0 := by
        rw [← Finset.sum_filter_add_sum_filter_not (G.neighborFinset v) (fun u => 0 ≤ p u), hneg0, ← hB, hbs, add_zero]
        refine le_antisymm le0 ?_
        refine nonneg_of_mul_nonneg_right (a := 3 * n) ?_ (by linarith)
        rw [key, z1, z2, z3, z4, z5]; norm_num
      rw [e2, D1] at e3
      linarith
    · exact h
  have Mv : M v v = 1 := by rw [D1, Nv, max_eq_left m0] at hDdef; exact hDdef.symm
  refine ⟨u, ?_, by linarith, pu, Mv, Mu, Muv, by linarith [hdiag u], far0⟩
  ext w
  simp only [Finset.mem_singleton]
  constructor
  · intro hw
    by_cases h : 0 ≤ p w
    · have : w ∈ B := by rw [hB]; exact mem_filter.2 ⟨hw, h⟩
      rw [hu] at this; simpa using this
    · exfalso
      have h1 := tneg w (mem_filter.2 ⟨hw, h⟩)
      have h2 := minor hN w v
      rw [Nv, mul_zero, hadj w (by simpa using hw)] at h2
      simp only [ht] at h1
      have : M w v = 0 := by linarith
      rw [this] at h2; norm_num at h2
  · rintro rfl; simpa using hBadj w huB
end

/-- Equality case, in terms of the positive part. -/
theorem eq_core (k : ℕ) : ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ),
    Fintype.card V = k → ∀ M N : Matrix V V ℝ, Pair G p M N →
      M.trace ≤ 2 / 3 * ((Fintype.card V : ℝ) - G.indepNum + ∑ u, p u) → ∀ u, G.degree u ≤ 1 ∧ p u = G.degree u := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro V _ _ G _ p hk M N h hle
  rcases isEmpty_or_nonempty V with hV | hV
  · exact fun u => hV.elim u
  obtain ⟨v, -, hv⟩ := Finset.exists_min_image (univ : Finset V) (fun u => max (M u u) (N u u)) univ_nonempty
  have hcard : (Fintype.card V : ℝ) = 1 + G.degree v + (far G v).card := by
    have := split_sum G v (fun _ => (1:ℝ)); simpa using this
  have hlt : (far G v).card < Fintype.card V := by
    have : ((far G v).card : ℝ) < Fintype.card V := by
      rw [hcard]; have : (0:ℝ) ≤ G.degree v := by positivity
      linarith
    exact_mod_cast this
  -- the general inequality on `far G v`, and `α(G) ≥ 1 + α(G[far v])`
  have step : ∀ M' N' : Matrix {u // u ∈ far G v} {u // u ∈ far G v} ℝ, Pair (G.comap (Subtype.val : {u // u ∈ far G v} → V)) (fun u => p u) M' N' →
      2 / 3 * (((far G v).card : ℝ) - (G.comap (Subtype.val : {u // u ∈ far G v} → V)).indepNum + ∑ u ∈ far G v, p u) ≤ M'.trace ∧
      ((G.comap (Subtype.val : {u // u ∈ far G v} → V)).indepNum : ℝ) + 1 ≤ G.indepNum := by
    intro M' N' h'
    constructor
    · obtain ⟨I, hI, hb⟩ := core _ _ _ _ rfl M' N' h'.hM h'.hN h'.hMN h'.hX
      have hα : (I.card : ℝ) ≤ (G.comap (Subtype.val : {u // u ∈ far G v} → V)).indepNum := by exact_mod_cast hI.card_le_indepNum
      have e : ∑ u : {u // u ∈ far G v}, p u = ∑ u ∈ far G v, p u := Finset.sum_coe_sort _ p
      rw [e, Fintype.card_coe] at hb
      linarith
    · obtain ⟨J, hJ⟩ := (G.comap (Subtype.val : {u // u ∈ far G v} → V)).exists_isNIndepSet_indepNum
      obtain ⟨I', h1, h2⟩ := lift_indep (far G v) {v} (by simp) (by simp [far]) (by
        intro a ha z hz hadj
        rw [Finset.mem_singleton.1 ha] at hadj
        simp only [far, mem_filter, mem_univ, true_and] at hz
        exact hz.2 hadj) hJ.isIndepSet
      have := h1.card_le_indepNum
      rw [h2, Finset.card_singleton, hJ.card_eq] at this
      have : ((1 + (G.comap (Subtype.val : {u // u ∈ far G v} → V)).indepNum : ℕ) : ℝ) ≤ G.indepNum := by exact_mod_cast this
      push_cast at this; linarith
  have IH : ∀ M' N' : Matrix {u // u ∈ far G v} {u // u ∈ far G v} ℝ, Pair (G.comap (Subtype.val : {u // u ∈ far G v} → V)) (fun u => p u) M' N' →
      M'.trace ≤ 2 / 3 * (((far G v).card : ℝ) - (G.comap (Subtype.val : {u // u ∈ far G v} → V)).indepNum + ∑ u ∈ far G v, p u) →
      ∀ x (hx : x ∈ far G v), (∀ z, G.Adj x z → z ∈ far G v) → G.degree x ≤ 1 ∧ p x = G.degree x := by
    intro M' N' h' hle' x hx hz
    have e : ∑ u : {u // u ∈ far G v}, p u = ∑ u ∈ far G v, p u := Finset.sum_coe_sort _ p
    have := ih _ (by rw [← hk]; exact hlt) _ _ _ (Fintype.card_coe _) M' N' h' (by rw [Fintype.card_coe, e]; exact hle') ⟨x, hx⟩
    have d : (G.comap (Subtype.val : {u // u ∈ far G v} → V)).degree ⟨x, hx⟩ = G.degree x := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun a _ => a.1) (fun a ha => by simpa using ha) (fun a _ b _ hab => Subtype.ext hab) (fun b hb => ?_)
      have hb : G.Adj x b := by simpa using hb
      exact ⟨⟨b, hz b hb⟩, by simpa using hb, rfl⟩
    rw [d] at this; exact this
  have e1 : M.trace = M v v + ∑ u ∈ G.neighborFinset v, M u u + ∑ u ∈ far G v, M u u := split_sum G v fun u => M u u
  rw [e1, split_sum G v p, hcard] at hle
  rcases (le_max_of_le_left (h.M0 v) : 0 ≤ max (M v v) (N v v)).eq_or_lt with h0 | hpos
  · -- `v` is isolated
    have hd0 : G.degree v = 0 := by
      by_contra hc
      obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).1 (Nat.pos_of_ne_zero hc)
      exact absurd (h.D_pos hw) (by rw [← h0]; exact lt_irrefl 0)
    have nb : G.neighborFinset v = ∅ := by rw [← Finset.card_eq_zero, SimpleGraph.card_neighborFinset_eq_degree, hd0]
    have m0 : M v v = 0 := le_antisymm ((le_max_left _ _).trans h0.ge) (h.M0 v)
    have n0 : N v v = 0 := le_antisymm ((le_max_right _ _).trans h0.ge) (h.N0 v)
    have pv : p v = 0 := by rw [← h.diag v, m0, n0, sub_zero]
    obtain ⟨M', N', h', ht⟩ := h.del (far G v)
    obtain ⟨s1, s2⟩ := step M' N' h'
    rw [nb, m0, pv, hd0] at hle
    simp only [Finset.sum_empty, Nat.cast_zero] at hle
    intro x
    by_cases hxv : x = v
    · subst hxv; rw [hd0, pv]; simp
    · have na : ∀ z, ¬ G.Adj v z := fun z hz => by
        have : z ∈ G.neighborFinset v := by simpa using hz
        rw [nb] at this; simp at this
      refine IH M' N' h' (by linarith) x (by simp [far, hxv, na x]) fun z hz => ?_
      have : z ≠ v := by rintro rfl; exact na x hz.symm
      simp [far, this, na z]
  · obtain ⟨M', N', h', ht⟩ := h.del_nbhd hpos
    obtain ⟨s1, s2⟩ := step M' N' h'
    have loc := local_ineq G p h.hM h.hN h.hMN h.hX v rfl hpos fun u _ => hv u (mem_univ u)
    have cs : ∑ u ∈ G.neighborFinset v, (M u u - 2 / 3 * p u - 2 / 3) = ∑ u ∈ G.neighborFinset v, M u u - 2 / 3 * ∑ u ∈ G.neighborFinset v, p u - 2 / 3 * G.degree v := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]; ring
    have xs : ∑ u ∈ far G v, M u v ^ 2 / max (M v v) (N v v) = (∑ w ∈ far G v, M v w ^ 2) / max (M v v) (N v v) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun u _ => by rw [h.Mc u v]
    rw [cs, xs] at loc
    obtain ⟨u, nb, pv, pu, Mv, Mu, Muv, Nu, far0⟩ := local_eq G p h.hM h.hN h.hMN h.hX v rfl hpos (fun u _ => hv u (mem_univ u)) (by
      rw [cs, xs]; linarith)
    have hvu : G.Adj v u := by
      have : u ∈ G.neighborFinset v := by rw [nb]; simp
      simpa using this
    have nv : ∀ z, G.Adj v z → z = u := fun z hz => by
      have : z ∈ G.neighborFinset v := by simpa using hz
      rw [nb] at this; simpa using this
    -- `M (e_u + e_v) = 0`
    have ker : ∀ x, M x u + M x v = 0 := by
      intro x
      have q : star (Pi.single u 1 + Pi.single v 1 : V → ℝ) ⬝ᵥ (M *ᵥ (Pi.single u 1 + Pi.single v 1)) = 0 := by
        simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_single_one, dotProduct_add, add_dotProduct, single_dotProduct, one_mul, Matrix.col_apply]
        rw [h.Mc v u, Muv, Mu, Mv]; norm_num
      have := congrFun (h.hM.dotProduct_mulVec_zero_iff.1 q) x
      simpa [Matrix.mulVec_add, Matrix.mulVec_single_one] using this
    have nu : ∀ z, G.Adj u z → z = v := fun z hz => by
      by_contra hzv
      have hzu : z ≠ u := hz.ne'
      have zf : z ∈ far G v := by simp only [far, mem_filter, mem_univ, true_and]; exact ⟨hzv, fun hh => hzu (nv z hh)⟩
      have a1 : M z u = 0 := by have := ker z; rw [far0 z zf] at this; linarith
      have a2 := minor h.hN u z
      rw [Nu, zero_mul, h.adj hz, h.Mc u z, a1] at a2
      norm_num at a2
    have dv : G.degree v = 1 := by rw [← SimpleGraph.card_neighborFinset_eq_degree, nb]; simp
    have du : G.degree u = 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_one]
      exact ⟨v, by ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]; exact ⟨nu z, fun hz => hz ▸ hvu.symm⟩⟩
    intro x
    by_cases hxv : x = v
    · subst hxv; rw [dv, pv]; simp
    by_cases hxu : x = u
    · subst hxu; rw [du, pu]; simp
    refine IH M' N' h' (by linarith) x (by simp only [far, mem_filter, mem_univ, true_and]; exact ⟨hxv, fun hh => hxu (nv x hh)⟩) fun z hz => ?_
    simp only [far, mem_filter, mem_univ, true_and]
    refine ⟨?_, fun hh => ?_⟩
    · rintro rfl; exact hxu (nv x hz.symm)
    · rw [nv z hh] at hz; exact hxv (nu x hz.symm)

section
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **The equality case of the trace-norm theorem (`traceNorm_ge`).** Equality
`‖A - W‖_* = (4/3) (|V| - α(G)) + (1/3) tr W` holds if and only if every vertex has degree 0 or 1 (that is, `G` is a disjoint union of
edges and isolated vertices) and `W` is 1 on the edges and 0 on the isolated vertices (that is, `w u` is the degree of `u`). -/
theorem traceNorm_eq_iff (w : V → ℝ) (hH : (G.adjMatrix ℝ - diagonal w).IsHermitian) :
    ∑ i, |hH.eigenvalues i| = 4 / 3 * ((Fintype.card V : ℝ) - G.indepNum) + 1 / 3 * ∑ u, w u
      ↔ ∀ u, G.degree u ≤ 1 ∧ w u = G.degree u := by
  constructor
  · intro heq
    obtain ⟨M, N, hM, hN, hMN, hX, tM, tN, -⟩ := parts hH 0
    rw [zero_smul, sub_zero] at hX
    have hNM : N * M = 0 := by
      have := congrArg conjTranspose hMN
      rwa [conjTranspose_mul, hM.isHermitian.eq, hN.isHermitian.eq, conjTranspose_zero] at this
    refine eq_core _ V G w rfl N M ⟨hN, hM, hNM, by rw [← neg_sub M N, hX, neg_sub]⟩ ?_
    have htr : M.trace - N.trace = - ∑ u, w u := by
      rw [← Matrix.trace_sub, hX]; simp [Matrix.trace_sub, Matrix.trace_diagonal]
    have habs : ∑ i, |hH.eigenvalues i| = M.trace + N.trace := by
      rw [tM, tN, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simpa using abs_split (hH.eigenvalues i) 0
    rw [habs] at heq; linarith
  · intro h
    refine le_antisymm ?_ (traceNorm_ge G w hH)
    have e : (0 : Matrix V V ℝ) - G.lapMatrix ℝ = G.adjMatrix ℝ - diagonal w := by
      have : w = fun u => (G.degree u : ℝ) := funext fun u => (h u).2
      rw [this]; simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
    have b := sum_abs_le hH Matrix.PosSemidef.zero (G.posSemidef_lapMatrix ℝ) e
    have t : (G.lapMatrix ℝ).trace = ∑ u, w u := by
      simp only [Matrix.trace, Matrix.diag_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply, Matrix.diagonal_apply_eq,
        SimpleGraph.adjMatrix_apply, G.irrefl, if_false, sub_zero]
      exact Finset.sum_congr rfl fun u _ => (h u).2.symm
    rw [Matrix.trace_zero, t, zero_add] at b
    obtain ⟨J, hJ⟩ := G.exists_isNIndepSet_indepNum
    have i1 := indep_deg G hJ.isIndepSet
    have i2 := Finset.sum_add_sum_compl J fun u => (G.degree u : ℝ)
    have i3 : ∑ u ∈ Jᶜ, (G.degree u : ℝ) ≤ (Jᶜ).card := by
      have := Finset.sum_le_sum fun u (_ : u ∈ Jᶜ) => show (G.degree u : ℝ) ≤ 1 by exact_mod_cast (h u).1
      simpa using this
    have i4 : ((Jᶜ).card : ℝ) = Fintype.card V - G.indepNum := by
      rw [Finset.card_compl, Nat.cast_sub J.card_le_univ, hJ.card_eq]
    have i5 : ∑ u, w u = ∑ u, (G.degree u : ℝ) := Finset.sum_congr rfl fun u _ => (h u).2
    rw [i5] at b ⊢
    linarith

/-- **LE(G) > (4/3) τ(G) if `G` has an edge.** -/
theorem lapEnergy_gt (hG : G ≠ ⊥) : 4 / 3 * ((Fintype.card V : ℝ) - G.indepNum) < lapEnergy G := by
  by_contra hc
  push Not at hc
  set c : ℝ := 2 * (G.edgeFinset.card : ℝ) / Fintype.card V with hcdef
  obtain ⟨M, N, hM, hN, hMN, hX, tM, tN, -⟩ := parts (G.isHermitian_lapMatrix ℝ) c
  have hX2 : M - N = diagonal (fun u => (G.degree u : ℝ) - c) - G.adjMatrix ℝ := by
    rw [hX]; ext a b
    by_cases h : a = b <;> simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, h]
  have htr : M.trace - N.trace = 0 := by
    rw [← Matrix.trace_sub, hX2, Matrix.trace_sub, Matrix.trace_diagonal, sum_shift G]; simp
  have e : lapEnergy G = M.trace + N.trace := by
    rw [tM, tN, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => abs_split _ _
  have h := eq_core _ V G _ rfl M N ⟨hM, hN, hMN, hX2⟩ (by rw [sum_shift G]; linarith)
  have z : ∑ u, (G.degree u : ℝ) = 0 := (Finset.sum_congr rfl fun u _ => (h u).2.symm).trans (sum_shift G)
  refine hG (SimpleGraph.eq_bot_iff_forall_not_adj.2 fun a b hab => ?_)
  have d := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => Nat.cast_nonneg (G.degree u)).1 z a (mem_univ a)
  have : 0 < G.degree a := (G.degree_pos_iff_exists_adj a).2 ⟨b, hab⟩
  exact absurd (by exact_mod_cast d) this.ne'

/-- **QE(G) > (4/3) τ(G) if `G` has an edge.** -/
theorem signlessEnergy_gt (hG : G ≠ ⊥) : 4 / 3 * ((Fintype.card V : ℝ) - G.indepNum) < signlessEnergy G := by
  by_contra hc
  push Not at hc
  set c : ℝ := 2 * (G.edgeFinset.card : ℝ) / Fintype.card V with hcdef
  obtain ⟨M, N, hM, hN, hMN, hX, tM, tN, -⟩ := parts (signlessLap_herm G) c
  have hNM : N * M = 0 := by
    have := congrArg conjTranspose hMN
    rwa [conjTranspose_mul, hM.isHermitian.eq, hN.isHermitian.eq, conjTranspose_zero] at this
  have hX2 : N - M = diagonal (fun u => c - (G.degree u : ℝ)) - G.adjMatrix ℝ := by
    rw [← neg_sub M N, hX]; ext a b
    by_cases h : a = b <;> simp [signlessLap, SimpleGraph.degMatrix, h]
  have h0 : ∑ u, (c - (G.degree u : ℝ)) = 0 := by
    have := sum_shift G
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib]; simpa [hcdef] using this
  have htr : N.trace - M.trace = 0 := by
    rw [← Matrix.trace_sub, hX2, Matrix.trace_sub, Matrix.trace_diagonal, h0]; simp
  have e : signlessEnergy G = M.trace + N.trace := by
    rw [tM, tN, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => abs_split _ _
  have h := eq_core _ V G _ rfl N M ⟨hN, hM, hNM, hX2⟩ (by rw [h0]; linarith)
  have z : ∑ u, (G.degree u : ℝ) = 0 := (Finset.sum_congr rfl fun u _ => (h u).2.symm).trans h0
  refine hG (SimpleGraph.eq_bot_iff_forall_not_adj.2 fun a b hab => ?_)
  have d := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => Nat.cast_nonneg (G.degree u)).1 z a (mem_univ a)
  have : 0 < G.degree a := (G.degree_pos_iff_exists_adj a).2 ⟨b, hab⟩
  exact absurd (by exact_mod_cast d) this.ne'
end
end LapEnergy
#print axioms LapEnergy.traceNorm_eq_iff
#print axioms LapEnergy.lapEnergy_gt
#print axioms LapEnergy.signlessEnergy_gt
