/- The constant 12/7 of the limit theorem cannot be improved: graphs of large mean degree with LE or QE close to (12/7) τ. -/
import EnergyTools

open Matrix Finset

namespace LapEnergy

/-- block matrices `v vᵀ` along a partition -/
lemma psd_key {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ] (key : V → κ) (val : V → ℝ) :
    (Matrix.of fun u v => if key u = key v then val u * val v else 0).PosSemidef := by
  have h : (Matrix.of fun u v => if key u = key v then val u * val v else 0)
      = (Matrix.of fun (i : κ) (u : V) => if key u = i then val u else 0)ᴴ * Matrix.of fun (i : κ) (u : V) => if key u = i then val u else 0 := by
    ext u v
    rw [Matrix.mul_apply, Finset.sum_eq_single (key u)]
    · simp only [Matrix.of_apply, conjTranspose_apply, star_trivial, if_true]
      by_cases h : key u = key v
      · simp [h]
      · simp [h, Ne.symm h]
    · intro i _ hi; simp [Ne.symm hi]
    · intro h; exact absurd (mem_univ _) h
  rw [h]; exact Matrix.posSemidef_conjTranspose_mul_self _

/-- vertices: `r` copies of `H` (side, pair, end), and `4k` copies of `K_r` -/
abbrev VS (k r : ℕ) := (Fin r × Bool × Fin k × Bool) ⊕ (Fin (4 * k) × Fin r)

/-- `r` disjoint copies of `H` and `4k` disjoint copies of `K_r`, where `H` is `K_{2k,2k}` with a perfect matching
added inside each of the two sides. -/
def sharpG (k r : ℕ) : SimpleGraph (VS k r) where
  Adj
    | .inl (c, σ, j, e), .inl (c', σ', j', e') => c = c' ∧ (σ ≠ σ' ∨ (j = j' ∧ e ≠ e'))
    | .inr p, .inr q => p.1 = q.1 ∧ p.2 ≠ q.2
    | _, _ => False
  symm := ⟨by rintro (⟨c, σ, j, e⟩ | p) (⟨c', σ', j', e'⟩ | q) h
              · exact ⟨h.1.symm, h.2.imp Ne.symm fun h => ⟨h.1.symm, h.2.symm⟩⟩
              · exact h
              · exact h
              · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by rintro (⟨c, σ, j, e⟩ | p) h
                  · rcases h.2 with h | h
                    · exact h rfl
                    · exact h.2 rfl
                  · exact h.2 rfl⟩

instance (k r : ℕ) : DecidableRel (sharpG k r).Adj := fun u v => by
  rcases u with ⟨c, σ, j, e⟩ | p <;> rcases v with ⟨c', σ', j', e'⟩ | q <;> unfold sharpG <;> dsimp only <;> infer_instance

namespace LS
variable {k r : ℕ}

/-- `W`: 1 on the copies of `H`, -1 on the cliques -/
def w : VS k r → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)
def sg (b : Bool) : ℝ := if b then 1 else -1

def k1 : VS k r → Option (Fin r × Bool × Fin k) := Sum.elim (fun x => some (x.1, x.2.1, x.2.2.1)) (fun _ => none)
def v1 : VS k r → ℝ := Sum.elim (fun x => sg x.2.2.2) (fun _ => 0)
def k2 : VS k r → Option (Fin r) := Sum.elim (fun x => some x.1) (fun _ => none)
def v2 : VS k r → ℝ := Sum.elim (fun x => sg x.2.1) (fun _ => 0)
def v3 : VS k r → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)
def k4 : VS k r → Option (Fin (4 * k)) := Sum.elim (fun _ => none) (fun x => some x.1)
def v4 : VS k r → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)

noncomputable def R : Matrix (VS k r) (VS k r) ℝ :=
  (Matrix.of fun u v => if k1 u = k1 v then v1 u * v1 v else 0) + (1 / 2 : ℝ) • Matrix.of fun u v => if k2 u = k2 v then v2 u * v2 v else 0
noncomputable def R' : Matrix (VS k r) (VS k r) ℝ :=
  (1 / 2 : ℝ) • (Matrix.of fun u v => if k2 u = k2 v then v3 u * v3 v else 0) + Matrix.of fun u v => if k4 u = k4 v then v4 u * v4 v else 0

lemma R_psd : (R : Matrix (VS k r) (VS k r) ℝ).PosSemidef := (psd_key _ _).add ((psd_key _ _).smul (by norm_num))
lemma R'_psd : (R' : Matrix (VS k r) (VS k r) ℝ).PosSemidef := ((psd_key _ _).smul (by norm_num)).add (psd_key _ _)

lemma split (u v : VS k r) : R u v - R' u v = (if u = v then w u else 0) - if (sharpG k r).Adj u v then 1 else 0 := by
  rcases u with ⟨c, σ, j, e⟩ | ⟨c, i⟩ <;> rcases v with ⟨c', σ', j', e'⟩ | ⟨c', i'⟩
  · have a : (sharpG k r).Adj (.inl (c, σ, j, e)) (.inl (c', σ', j', e')) ↔ c = c' ∧ (σ ≠ σ' ∨ (j = j' ∧ e ≠ e')) := Iff.rfl
    simp only [R, R', k1, k2, k4, v1, v2, v3, v4, w, a, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Sum.elim_inl,
      Option.some.injEq, Prod.mk.injEq, Sum.inl.injEq, smul_eq_mul]
    by_cases hc : c = c'
    · by_cases hj : j = j'
      · cases σ <;> cases σ' <;> cases e <;> cases e' <;> simp [hc, hj, sg] <;> norm_num
      · cases σ <;> cases σ' <;> cases e <;> cases e' <;> simp [hc, hj, sg] <;> norm_num
    · simp [hc]
  · have a : ¬ (sharpG k r).Adj (.inl (c, σ, j, e)) (.inr (c', i')) := id
    simp [R, R', k1, k2, k4, v1, v2, v3, v4, a]
  · have a : ¬ (sharpG k r).Adj (.inr (c, i)) (.inl (c', σ', j', e')) := id
    simp [R, R', k1, k2, k4, v1, v2, v3, v4, a]
  · have a : (sharpG k r).Adj (.inr (c, i)) (.inr (c', i')) ↔ c = c' ∧ i ≠ i' := Iff.rfl
    simp only [R, R', k1, k2, k4, v1, v2, v3, v4, w, a, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Sum.elim_inr,
      Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq, smul_eq_mul]
    by_cases hc : c = c' <;> by_cases hi : i = i' <;> simp [hc, hi]

lemma tr_R : (R : Matrix (VS k r) (VS k r) ℝ).trace = 6 * (k * r) := by
  have h : ∀ b, sg b * sg b = 1 := by intro b; cases b <;> simp [sg]
  simp only [R, Matrix.trace, Matrix.diag_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, if_true, Fintype.sum_sum_type,
    v1, v2, Sum.elim_inl, Sum.elim_inr, h, smul_eq_mul]
  simp; ring
lemma tr_R' : (R' : Matrix (VS k r) (VS k r) ℝ).trace = 6 * (k * r) := by
  simp only [R', Matrix.trace, Matrix.diag_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, if_true, Fintype.sum_sum_type,
    v3, v4, Sum.elim_inl, Sum.elim_inr, smul_eq_mul]
  simp; ring

lemma deg_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (G.degree u : ℝ) = ∑ v, if G.Adj u v then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree]; congr 2; ext; simp

lemma deg_inl (x) : ((sharpG k r).degree (.inl x) : ℝ) = 2 * k + 1 := by
  obtain ⟨c, σ, j, e⟩ := x
  rw [deg_eq, Fintype.sum_sum_type]
  have a : ∀ c' σ' j' e', (sharpG k r).Adj (.inl (c, σ, j, e)) (.inl (c', σ', j', e')) ↔ c = c' ∧ (σ ≠ σ' ∨ (j = j' ∧ e ≠ e')) := fun _ _ _ _ => Iff.rfl
  have b : ∀ q, ¬ (sharpG k r).Adj (.inl (c, σ, j, e)) (.inr q) := fun _ => id
  simp only [Fintype.sum_prod_type, a, b, if_false, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single c (fun c' _ hc => by simp [Ne.symm hc]) (by simp)]
  simp only [Fintype.sum_bool]
  cases σ <;> cases e <;> simp [Finset.sum_add_distrib] <;> ring

lemma deg_inr (hr : 0 < r) (x) : ((sharpG k r).degree (.inr x) : ℝ) = r - 1 := by
  obtain ⟨c, i⟩ := x
  rw [deg_eq, Fintype.sum_sum_type]
  have a : ∀ c' i', (sharpG k r).Adj (.inr (c, i)) (.inr (c', i')) ↔ c = c' ∧ i ≠ i' := fun _ _ => Iff.rfl
  have b : ∀ q, ¬ (sharpG k r).Adj (.inr (c, i)) (.inl q) := fun _ => id
  simp only [Fintype.sum_prod_type, a, b, if_false, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single c (fun c' _ hc => by simp [Ne.symm hc]) (by simp)]
  have : ∀ i', (if c = c ∧ i ≠ i' then (1 : ℝ) else 0) = 1 - if i = i' then 1 else 0 := by
    intro i'; by_cases h : i = i' <;> simp [h]
  rw [Finset.sum_congr rfl fun i' _ => this i', Finset.sum_sub_distrib]; simp

lemma card_VS : (Fintype.card (VS k r) : ℝ) = 8 * (k * r) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; push_cast; ring

/-- mean degree, if `d_u - c = ± w_u` -/
lemma mean {δ c : ℝ} (hk : 0 < k) (hr : 0 < r) (h : ∀ u : VS k r, ((sharpG k r).degree u : ℝ) - c = δ * w u) :
    2 * ((sharpG k r).edgeFinset.card : ℝ) / Fintype.card (VS k r) = c := by
  have h1 : ∑ u, ((sharpG k r).degree u : ℝ) = 2 * (sharpG k r).edgeFinset.card := by
    exact_mod_cast (sharpG k r).sum_degrees_eq_twice_card_edges
  have h2 : ∑ u : VS k r, w u = 0 := by
    simp only [Fintype.sum_sum_type, w, Sum.elim_inl, Sum.elim_inr]; simp; ring
  have h3 : ∑ u : VS k r, (((sharpG k r).degree u : ℝ) - c) = 0 := by
    rw [Finset.sum_congr rfl fun u _ => h u, ← Finset.mul_sum, h2, mul_zero]
  rw [Finset.sum_sub_distrib, h1, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h3
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have r0 : (0 : ℝ) < r := by exact_mod_cast hr
  have : (0 : ℝ) < Fintype.card (VS k r) := by rw [card_VS]; positivity
  rw [div_eq_iff this.ne']; linarith

lemma alpha : ((sharpG k r).indepNum : ℝ) ≤ r * k + 4 * k := by
  have := indepNum_le_of_cliqueCover (sharpG k r) (k := Fintype.card ((Fin r × Fin k) ⊕ Fin (4 * k)))
    (fun u => Fintype.equivFin _ (Sum.elim (fun x => .inl (x.1, x.2.2.1)) (fun x => .inr x.1) u : (Fin r × Fin k) ⊕ Fin (4 * k))) (by
      rintro (⟨c, σ, j, e⟩ | p) (⟨c', σ', j', e'⟩ | q) hne h
      · have h := (Fintype.equivFin _).injective h
        simp only [Sum.elim_inl, Sum.inl.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨rfl, ?_⟩
        by_cases hσ : σ = σ'
        · subst hσ; right; exact ⟨rfl, fun he => hne (by rw [he])⟩
        · left; exact hσ
      · exact absurd ((Fintype.equivFin _).injective h) (by simp)
      · exact absurd ((Fintype.equivFin _).injective h) (by simp)
      · have h := (Fintype.equivFin _).injective h
        simp only [Sum.elim_inr, Sum.inr.injEq] at h
        exact ⟨h, fun h2 => hne (by rw [Prod.ext h h2])⟩)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at this
  exact_mod_cast this

/-- the ratio -/
lemma ratio {ε : ℝ} (hε : 0 < ε) (hk : 0 < k) (hr : 4 + 4 / ε ≤ r) :
    12 * ((k : ℝ) * r) < (12 / 7 + ε) * ((Fintype.card (VS k r) : ℝ) - (sharpG k r).indepNum) := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have a := alpha (k := k) (r := r)
  have e4 : 0 < 4 / ε := by positivity
  have r0 : (0 : ℝ) < r := by linarith
  have h1 : (7 * (k * r) - 4 * k : ℝ) ≤ (Fintype.card (VS k r) : ℝ) - (sharpG k r).indepNum := by rw [card_VS]; linarith
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
  have h2 : 4 < ε * r := by
    have := mul_le_mul_of_nonneg_left hr hε.le
    have e : ε * (4 + 4 / ε) = 4 * ε + 4 := by field_simp
    rw [e] at this; linarith
  have h3 : 4 ≤ (r : ℝ) := by linarith
  have h4 : 0 < k * (ε * (7 * r - 4) - 48 / 7) := mul_pos k0 (by nlinarith)
  nlinarith
end LS

open LS

/-- **12/7 is best possible for the Laplacian energy, for large mean degree:** for every `ε > 0` and every `c₀` there is a
finite graph with mean degree at least `c₀` and `LE(G) < (12/7 + ε) (n - α(G))`. -/
theorem limit_sharp_lap (ε : ℝ) (hε : 0 < ε) (c₀ : ℝ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      c₀ ≤ 2 * (G.edgeFinset.card : ℝ) / Fintype.card V ∧
      lapEnergy G < (12 / 7 + ε) * ((Fintype.card V : ℝ) - G.indepNum) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (max c₀ (4 + 4 / ε))
  have hk1 := (le_max_left _ _).trans hk
  have hk2 := (le_max_right _ _).trans hk
  have e4 : 0 < 4 / ε := by positivity
  have k0 : (0 : ℝ) < k := by linarith
  have hk0 : 0 < k := by exact_mod_cast k0
  have hd : ∀ u : VS k (2 * k), ((sharpG k (2 * k)).degree u : ℝ) - 2 * k = 1 * w u := by
    rintro (x | x)
    · rw [deg_inl]; simp [w]
    · rw [deg_inr (by omega)]; simp [w]
  have hc := mean hk0 (by omega) hd
  refine ⟨_, inferInstance, inferInstance, sharpG k (2 * k), inferInstance, by rw [hc]; linarith, ?_⟩
  have h := sum_abs_sub_le ((sharpG k (2 * k)).isHermitian_lapMatrix ℝ) (2 * k) R_psd R'_psd (by
    ext u v
    rw [Matrix.sub_apply, split]
    have := hd u
    simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases huv : u = v
    · subst huv; simp; linarith
    · simp [huv])
  rw [tr_R, tr_R'] at h
  have hr := ratio (k := k) (r := 2 * k) hε hk0 (by push_cast; linarith)
  unfold lapEnergy
  rw [hc]; push_cast at h hr ⊢; linarith

/-- **12/7 is best possible for the signless Laplacian energy, for large mean degree.** -/
theorem limit_sharp_signless (ε : ℝ) (hε : 0 < ε) (c₀ : ℝ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      c₀ ≤ 2 * (G.edgeFinset.card : ℝ) / Fintype.card V ∧
      signlessEnergy G < (12 / 7 + ε) * ((Fintype.card V : ℝ) - G.indepNum) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (max c₀ (4 + 4 / ε))
  have hk1 := (le_max_left _ _).trans hk
  have hk2 := (le_max_right _ _).trans hk
  have e4 : 0 < 4 / ε := by positivity
  have k0 : (0 : ℝ) < k := by linarith
  have hk0 : 0 < k := by exact_mod_cast k0
  have hd : ∀ u : VS k (2 * k + 4), ((sharpG k (2 * k + 4)).degree u : ℝ) - (2 * k + 2) = -1 * w u := by
    rintro (x | x)
    · rw [deg_inl]; simp [w]; ring
    · rw [deg_inr (by omega)]; simp [w]; ring
  have hc := mean hk0 (by omega) hd
  refine ⟨_, inferInstance, inferInstance, sharpG k (2 * k + 4), inferInstance, by rw [hc]; linarith, ?_⟩
  have h := sum_abs_sub_le (signlessLap_herm (sharpG k (2 * k + 4))) (2 * k + 2) R'_psd R_psd (by
    ext u v
    rw [Matrix.sub_apply, ← neg_sub, split]
    have := hd u
    simp only [signlessLap, SimpleGraph.degMatrix, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases huv : u = v
    · subst huv; simp; linarith
    · simp [huv])
  rw [tr_R, tr_R'] at h
  have hr := ratio (k := k) (r := 2 * k + 4) hε hk0 (by push_cast; linarith)
  unfold signlessEnergy
  rw [hc]; push_cast at h hr ⊢; linarith
end LapEnergy
#print axioms LapEnergy.limit_sharp_lap
#print axioms LapEnergy.limit_sharp_signless
