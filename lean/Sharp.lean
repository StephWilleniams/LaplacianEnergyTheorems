/- The constants in the trace-norm theorem of FourThirds.lean cannot be improved. -/
import EnergyTools

open Matrix Finset

namespace LapEnergy

lemma indepNum_top_fin (n : ℕ) : (⊤ : SimpleGraph (Fin (n + 1))).indepNum = 1 := by
  apply le_antisymm
  · exact indepNum_le_of_cliqueCover _ (fun _ => (0 : Fin 1)) fun u v h _ => by simpa using h
  · have h : (⊤ : SimpleGraph (Fin (n + 1))).IsIndepSet (({0} : Finset (Fin (n + 1))) : Set _) := by simp
    simpa using h.card_le_indepNum

/-- **All valid pairs of constants.** For real `lam, kap`, the inequality
`‖A - W‖_* ≥ lam · (n - α(G)) + kap · tr W` holds for all graphs `G` and all real diagonal `W = diagonal w`
if and only if `|kap| ≤ 1`, `lam ≤ 1 + kap` and `lam ≤ 2 - 2 kap`. The largest possible `lam` is `4/3`,
at `kap = 1/3`. (The trace norm of a symmetric matrix is written as the sum of its absolute eigenvalues.) -/
theorem sharp_iff (lam kap : ℝ) :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Fin n → ℝ)
      (hH : (G.adjMatrix ℝ - diagonal w).IsHermitian),
      lam * ((n : ℝ) - G.indepNum) + kap * ∑ u, w u ≤ ∑ i, |hH.eigenvalues i|)
    ↔ |kap| ≤ 1 ∧ lam ≤ 1 + kap ∧ lam ≤ 2 - 2 * kap := by
  constructor
  · intro h
    have herm : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Fin n → ℝ),
        (G.adjMatrix ℝ - diagonal w).IsHermitian := fun G _ w =>
      adj_sub_diag_herm G w
    have k1 : kap ≤ 1 := by
      have h1 := h 1 ⊤ (fun _ => 1) (herm _ _)
      have h2 := sum_abs_le (herm (⊤ : SimpleGraph (Fin 1)) (fun _ => 1)) (R := 0) (R' := 1)
        PosSemidef.zero PosSemidef.one (by ext i j; fin_cases i; fin_cases j; simp)
      rw [indepNum_top_fin 0] at h1
      simp at h1 h2; linarith
    have k2 : -1 ≤ kap := by
      have h1 := h 1 ⊤ (fun _ => -1) (herm _ _)
      have h2 := sum_abs_le (herm (⊤ : SimpleGraph (Fin 1)) (fun _ => -1)) (R := 1) (R' := 0)
        PosSemidef.one PosSemidef.zero (by ext i j; fin_cases i; fin_cases j; simp)
      rw [indepNum_top_fin 0] at h1
      simp at h1 h2; linarith
    refine ⟨abs_le.2 ⟨k2, k1⟩, ?_, ?_⟩
    · by_contra hc
      push Not at hc
      obtain ⟨a, ha⟩ := exists_nat_gt (lam / (lam - 1 - kap))
      have hR := posSemidef_gram (V := Fin (a + 1)) (fun _ : Fin 1 => 1) (fun _ => zero_le_one) (fun _ _ => 1)
      have h1 := h (a + 1) ⊤ (fun _ => -1) (herm _ _)
      have h2 := sum_abs_le (herm (⊤ : SimpleGraph (Fin (a + 1))) (fun _ => -1)) (R' := 0) hR
        PosSemidef.zero (by
          ext i j
          by_cases hij : i = j <;> simp [hij, SimpleGraph.adjMatrix_apply])
      rw [indepNum_top_fin a] at h1
      have h3 := h1.trans h2
      simp [Matrix.trace] at h3
      rw [div_lt_iff₀ (by linarith)] at ha
      nlinarith
    · have hR' := posSemidef_gram (V := Fin 2) (fun _ : Fin 1 => 1) (fun _ => zero_le_one) (fun _ => ![1, -1])
      have h1 := h 2 ⊤ (fun _ => 1) (herm _ _)
      have h2 := sum_abs_le (herm (⊤ : SimpleGraph (Fin 2)) (fun _ => 1)) (R := 0) PosSemidef.zero hR' (by
          ext i j; fin_cases i <;> fin_cases j <;> simp [SimpleGraph.adjMatrix_apply])
      rw [indepNum_top_fin 1] at h1
      have h3 := h1.trans h2
      simp [Matrix.trace, Fin.sum_univ_two] at h3
      linarith
  · rintro ⟨hk, h1, h2⟩ n G _ w hH
    have ht : 0 ≤ (n : ℝ) - G.indepNum := by
      obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
      have : G.indepNum ≤ n := by
        rw [← hI.card_eq]; simpa using I.card_le_univ
      have : (G.indepNum : ℝ) ≤ n := by exact_mod_cast this
      linarith
    have hm := traceNorm_ge G w hH
    rw [Fintype.card_fin] at hm
    have htr : ∑ i, hH.eigenvalues i = - ∑ u, w u := by
      rw [sum_eigenvalues hH]; simp [Matrix.trace_sub, Matrix.trace_diagonal]
    have hab := Finset.abs_sum_le_sum_abs hH.eigenvalues univ
    rw [htr, abs_neg] at hab
    have hp := (le_abs_self _).trans hab
    have hn := (neg_le_abs _).trans hab
    obtain ⟨hk1, hk2⟩ := abs_le.1 hk
    rcases le_total kap (1 / 3) with h | h
    · nlinarith [mul_le_mul_of_nonneg_right h1 ht]
    · nlinarith [mul_le_mul_of_nonneg_right h2 ht]

section TraceZero

/-- `K_{2k}` together with `k` disjoint edges. -/
def cliqueEdges (k : ℕ) : SimpleGraph (Fin (2 * k) ⊕ (Fin k × Fin 2)) where
  Adj
    | .inl x, .inl y => x ≠ y
    | .inr p, .inr q => p.1 = q.1 ∧ p.2 ≠ q.2
    | _, _ => False
  symm := ⟨by rintro (x | p) (y | q) h
              · exact Ne.symm h
              · exact h
              · exact h
              · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by rintro (x | p) h
                  · exact h rfl
                  · exact h.2 rfl⟩

instance (k : ℕ) : DecidableRel (cliqueEdges k).Adj := fun u v => by
  rcases u with x | p <;> rcases v with y | q <;> unfold cliqueEdges <;> dsimp only <;> infer_instance

/-- **`4/3` is best possible even for `tr W = 0`.** For every `ε > 0` there are a finite graph `G` with
`n - α(G) > 0` and a diagonal matrix `W` of trace zero with `‖A - W‖_* < (4/3 + ε) (n - α(G))`. -/
theorem sharp_trace_zero (ε : ℝ) (hε : 0 < ε) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (w : V → ℝ) (hH : (G.adjMatrix ℝ - diagonal w).IsHermitian),
      ∑ u, w u = 0 ∧ 0 < (Fintype.card V : ℝ) - G.indepNum ∧
      ∑ i, |hH.eigenvalues i| < (4 / 3 + ε) * ((Fintype.card V : ℝ) - G.indepNum) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 + 1 / ε)
  have hk1 : (1 : ℝ) < k := lt_of_le_of_lt (by have := one_div_pos.2 hε; linarith) hk
  have hkε : 1 < ε * (k - 1) := by
    have : 1 / ε < k - 1 := by linarith
    rwa [div_lt_iff₀ hε, mul_comm] at this
  set G := cliqueEdges k with hG
  set w : Fin (2 * k) ⊕ (Fin k × Fin 2) → ℝ := Sum.elim (fun _ => -1) (fun _ => 1) with hw
  have hH : (G.adjMatrix ℝ - diagonal w).IsHermitian :=
    adj_sub_diag_herm G w
  have hα : (G.indepNum : ℝ) ≤ k + 1 := by
    have := indepNum_le_of_cliqueCover G (k := k + 1)
      (Sum.elim (fun _ => 0) (fun p => p.1.succ)) (by
        rintro (x | p) (y | q) hne h
        · exact fun h' => hne (by rw [h'])
        · exact absurd h (Fin.succ_ne_zero _).symm
        · exact absurd h (Fin.succ_ne_zero _)
        · have h1 : p.1 = q.1 := Fin.succ_injective _ h
          exact ⟨h1, fun h2 => hne (by rw [Prod.ext h1 h2])⟩)
    exact_mod_cast this
  have hcard : (Fintype.card (Fin (2 * k) ⊕ (Fin k × Fin 2)) : ℝ) = 4 * k := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hR := posSemidef_gram (V := Fin (2 * k) ⊕ (Fin k × Fin 2)) (fun _ : Fin 1 => 1)
    (fun _ => zero_le_one) (fun _ => Sum.elim (fun _ => 1) (fun _ => 0))
  have hR' := posSemidef_gram (V := Fin (2 * k) ⊕ (Fin k × Fin 2)) (fun _ : Fin k => 1)
    (fun _ => zero_le_one) (fun i => Sum.elim (fun _ => 0) (fun p => if p.1 = i then (if p.2 = 0 then 1 else -1) else 0))
  have h := sum_abs_le hH hR hR' (by
    ext u v
    rcases u with x | p <;> rcases v with y | q
    · by_cases h : x = y
      · simp [hw, h, SimpleGraph.adjMatrix_apply]
      · have : G.Adj (Sum.inl x) (Sum.inl y) := h
        simp [hw, h, SimpleGraph.adjMatrix_apply, this]
    · have : ¬ G.Adj (Sum.inl x) (Sum.inr q) := id
      simp [hw, SimpleGraph.adjMatrix_apply, this]
    · have : ¬ G.Adj (Sum.inr p) (Sum.inl y) := id
      simp [hw, SimpleGraph.adjMatrix_apply, this]
    · obtain ⟨i, a⟩ := p
      obtain ⟨j, b⟩ := q
      have e : G.Adj (Sum.inr (i, a)) (Sum.inr (j, b)) ↔ i = j ∧ a ≠ b := Iff.rfl
      by_cases h : i = j
      · subst h
        clear e
        have e : ∀ a b, G.Adj (Sum.inr (i, a)) (Sum.inr (i, b)) ↔ a ≠ b := fun _ _ => ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
        fin_cases a <;> fin_cases b <;> simp [hw, SimpleGraph.adjMatrix_apply, e, Matrix.diagonal_apply]
      · have h' : ¬ j = i := fun h2 => h h2.symm
        simp [hw, SimpleGraph.adjMatrix_apply, e, h, h'])
  have hb : ∑ i, |hH.eigenvalues i| ≤ 4 * k := by
    refine h.trans (le_of_eq ?_)
    have e : ∀ p : Fin k × Fin 2, ∑ i : Fin k, (1:ℝ) * (if p.1 = i then (if p.2 = 0 then (1:ℝ) else -1) else 0) *
        (if p.1 = i then (if p.2 = 0 then 1 else -1) else 0) = 1 := by
      intro p
      rw [Finset.sum_eq_single p.1 (fun b _ hb => by simp [hb.symm]) (by simp)]
      by_cases h : p.2 = 0 <;> simp [h]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, e]
    simp; ring
  refine ⟨_, inferInstance, inferInstance, G, inferInstance, w, hH, ?_, ?_, ?_⟩
  · simp [hw]; ring
  · rw [hcard]; linarith
  · rw [hcard]
    refine hb.trans_lt ?_
    have : (3 * k - 1 : ℝ) ≤ 4 * k - G.indepNum := by linarith
    calc (4 * k : ℝ) < (4 / 3 + ε) * (3 * k - 1) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)

end TraceZero
end LapEnergy

#print axioms LapEnergy.sharp_iff
#print axioms LapEnergy.sharp_trace_zero
