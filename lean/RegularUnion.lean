/- Disjoint unions of regular graphs with integer mean degree `c`: if LE(G) < (8/5) τ(G), then there is a component of degree `c + 1` with small independence number,
or one of degree `c + 2` with small independence number and `9 ≤ c ≤ 76`. -/
import Regular
import Union
import Examples1

open Matrix Finset

universe u

namespace LapEnergy

/-! ### Numbers -/
namespace RU
/-- the cubic bound (K), and the bound (T) that comes from the number of triangles being non-negative -/
def Kp (δ k s : ℝ) : ℝ := δ * (δ + s) * (δ + 2 * s) - k * (1 - s) * (1 - 2 * s)
def Tp (δ k s : ℝ) : ℝ := (δ + s) * (δ + k * s) - k * (1 - s) ^ 2

lemma Kp_lt {δ k s σ : ℝ} (hδ : 0 < δ) (hk : 0 ≤ k) (s0 : 0 ≤ s) (h : s < σ) (h1 : σ ≤ 1 / 2) : Kp δ k s < Kp δ k σ := by
  have e : Kp δ k σ - Kp δ k s = (σ - s) * (δ * (3 * δ + 2 * (s + σ)) + k * (3 - 2 * (s + σ))) := by unfold Kp; ring
  have : 0 < (σ - s) * (δ * (3 * δ + 2 * (s + σ)) + k * (3 - 2 * (s + σ))) :=
    mul_pos (by linarith) (add_pos_of_pos_of_nonneg (mul_pos hδ (by linarith)) (mul_nonneg hk (by linarith)))
  linarith
lemma Tp_lt {δ k s σ : ℝ} (hδ : 0 < δ) (hk : 0 ≤ k) (s0 : 0 ≤ s) (h : s < σ) : Tp δ k s < Tp δ k σ := by
  have e : Tp δ k σ - Tp δ k s = (σ - s) * (δ + k * (δ + 2)) := by unfold Tp; ring
  have : 0 < (σ - s) * (δ + k * (δ + 2)) := mul_pos (by linarith) (add_pos_of_pos_of_nonneg hδ (mul_nonneg hk (by linarith)))
  linarith

/-- the conditions (K) and (T) exclude all `s < σ` -/
def out (δ k σ : ℚ) : Bool := decide (σ ≤ 0) || ((decide (σ ≤ 1 / 2) && decide (δ * (δ + σ) * (δ + 2 * σ) - k * (1 - σ) * (1 - 2 * σ) ≤ 0)) ||
  (decide (σ ≤ 1) && decide ((δ + σ) * (δ + k * σ) - k * (1 - σ) * (1 - σ) ≤ 0)))

/-- what is known about `s` -/
structure Cond (δ k s : ℝ) : Prop where
  s0 : 0 ≤ s
  K : s ≤ 1 / 2 → 0 ≤ Kp δ k s
  T : s ≤ 1 → 0 ≤ Tp δ k s

lemma not_lt_of_out {δ k σ : ℚ} (h : out δ k σ = true) (hδ : 0 < δ) (hk : 0 ≤ k) {s : ℝ} (hc : Cond δ k s) : ¬ s < σ := by
  intro hs
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [out, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : (σ : ℝ) ≤ 0 := by exact_mod_cast h
    linarith [hc.s0]
  · have h1 : (σ : ℝ) ≤ 1 / 2 := by have := (Rat.cast_le (K := ℝ)).2 h1; push_cast at this; exact this
    have h2 : Kp δ k σ ≤ 0 := by unfold Kp; exact_mod_cast h2
    linarith [Kp_lt hδ' hk' hc.s0 hs h1, hc.K (by linarith)]
  · have h1 : (σ : ℝ) ≤ 1 := by exact_mod_cast h1
    have h2 : Tp δ k σ ≤ 0 := by unfold Tp; rw [pow_two, ← mul_assoc]; exact_mod_cast h2
    linarith [Tp_lt hδ' hk' hc.s0 hs, hc.T (by linarith)]

lemma chk1 : ∀ k ∈ List.range 30, k < 2 ∨ out 1 k (4 / 5 * (5274 / 10000 - 1 / ((k : ℚ) - 1))) = true := by decide +kernel
lemma chk2 : ∀ k ∈ List.range 37, k < 3 ∨ out 2 k (4 / 5 * (35 / 100 - 2 / ((k : ℚ) - 2))) = true := by decide +kernel
lemma chk3 : ∀ k ∈ List.range 113, (k < 3 ∨ (10 < k ∧ k < 79)) ∨ out 2 k (4 / 5 * (1 / 2 - 2 / ((k : ℚ) - 2) - 1 / ((k : ℚ) + 1))) = true := by decide +kernel

lemma case1 {k : ℕ} (hk : 2 ≤ k) {s a : ℝ} (hc : Cond 1 k s) (hv : 1 / 4 + 1 / ((k : ℝ) - 1) + 5 / 4 * s + a < 1) : a < 0.2226 := by
  by_contra h; push Not at h
  have k2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have x0 : 0 < 1 / ((k : ℝ) - 1) := by have : (0 : ℝ) < k - 1 := by linarith
                                        positivity
  rcases Nat.lt_or_ge k 30 with h30 | h30
  · have := (chk1 k (List.mem_range.2 h30)).resolve_left (by omega)
    refine not_lt_of_out this (by norm_num) (by positivity) (by simpa using hc) ?_
    push_cast; linarith
  · have k30 : (30 : ℝ) ≤ k := by exact_mod_cast h30
    have s1 : s < 0.42192 := by norm_num at h; linarith
    have a1 := Kp_lt (δ := 1) (k := k) one_pos (by positivity) hc.s0 s1 (by norm_num)
    have a2 := hc.K (by norm_num at s1; linarith)
    unfold Kp at a1 a2; norm_num at a1; linarith

lemma case2 {k : ℕ} (hk : 3 ≤ k) {s a : ℝ} (hc : Cond 2 k s) (ha : 1 / ((k : ℝ) + 1) ≤ a) (hv : 1 / 2 + 2 / ((k : ℝ) - 2) + 5 / 4 * s + a < 1) : a < 0.15 ∧ 11 ≤ k ∧ k ≤ 78 := by
  have k3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have x0 : 0 < 2 / ((k : ℝ) - 2) := by have : (0 : ℝ) < k - 2 := by linarith
                                        positivity
  have y0 : 0 < 1 / ((k : ℝ) + 1) := by positivity
  constructor
  · by_contra h; push Not at h
    rcases Nat.lt_or_ge k 37 with h37 | h37
    · have := (chk2 k (List.mem_range.2 h37)).resolve_left (by omega)
      refine not_lt_of_out this (by norm_num) (by positivity) (by simpa using hc) ?_
      push_cast; norm_num at h; linarith
    · have k37 : (37 : ℝ) ≤ k := by exact_mod_cast h37
      have s1 : s < 0.28 := by norm_num at h ⊢; linarith
      have a1 := Kp_lt (δ := 2) (k := k) two_pos (by positivity) hc.s0 s1 (by norm_num)
      have a2 := hc.K (by norm_num at s1; linarith)
      unfold Kp at a1 a2; norm_num at a1; linarith
  · by_contra h
    rcases Nat.lt_or_ge k 113 with h113 | h113
    · have := (chk3 k (List.mem_range.2 h113)).resolve_left (by omega)
      refine not_lt_of_out this (by norm_num) (by positivity) (by simpa using hc) ?_
      push_cast; linarith
    · have k113 : (113 : ℝ) ≤ k := by exact_mod_cast h113
      have s1 : s < 0.4 := by norm_num; linarith
      have a1 := Kp_lt (δ := 2) (k := k) two_pos (by positivity) hc.s0 s1 (by norm_num)
      have a2 := hc.K (by norm_num at s1; linarith)
      unfold Kp at a1 a2; norm_num at a1; linarith

lemma case3 {k : ℕ} (hk : 4 ≤ k) {s a : ℝ} (hc : Cond 3 k s) (ha : 0 ≤ a) (hv : 3 / 4 + 3 / ((k : ℝ) - 3) + 5 / 4 * s + a < 1) : False := by
  have k4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have p : (0 : ℝ) < k - 3 := by linarith
  have e : 3 / ((k : ℝ) - 3) * (k - 3) = 3 := by field_simp
  have x0 : 0 < 3 / ((k : ℝ) - 3) := by positivity
  have T := hc.T (by linarith)
  unfold Tp at T
  have s1 : 3 / ((k : ℝ) - 3) * (k - 3) < (1 / 4 - 5 / 4 * s) * (k - 3) := mul_lt_mul_of_pos_right (by linarith) p
  rw [e] at s1
  have s0 := hc.s0
  nlinarith
end RU

section
variable {W : Type u} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]

/-- `S = Σ (λ_i - δ)^+` over the adjacency eigenvalues -/
noncomputable def SA (H : SimpleGraph W) [DecidableRel H.Adj] (δ : ℝ) : ℝ := ∑ i, max ((adj_herm H).eigenvalues i - δ) 0

lemma sum_ev : ∑ i, (adj_herm H).eigenvalues i = 0 := by
  have := (adj_herm H).trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id] at this
  rw [← this]; simp

lemma sum_ev_pow (j : ℕ) : ∑ i, (adj_herm H).eigenvalues i ^ j = (H.adjMatrix ℝ ^ j).trace := by
  have := trace_aeval (adj_herm H) (Polynomial.X ^ j)
  simpa using this.symm

lemma sum_ev_sq {k : ℕ} (hreg : ∀ v, H.degree v = k) : ∑ i, (adj_herm H).eigenvalues i ^ 2 = Fintype.card W * k := by
  rw [sum_ev_pow, pow_two]
  simp only [Matrix.trace, Matrix.diag_apply, SimpleGraph.adjMatrix_mul_self_apply_self, hreg]; simp

lemma sum_ev_cube : 0 ≤ ∑ i, (adj_herm H).eigenvalues i ^ 3 := by
  rw [sum_ev_pow]
  have nn : ∀ j : ℕ, ∀ u v, 0 ≤ (H.adjMatrix ℝ ^ j) u v := by
    intro j; induction j with
    | zero => intro u v; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ j ih => intro u v; rw [pow_succ, Matrix.mul_apply]; exact Finset.sum_nonneg fun w _ => mul_nonneg (ih u w) (by rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num)
  exact Finset.sum_nonneg fun u _ => nn 3 u u

lemma ev_le {k : ℕ} (hreg : ∀ v, H.degree v = k) (i : W) : (adj_herm H).eigenvalues i ≤ k := by
  set v : W → ℝ := ((adj_herm H).eigenvectorBasis i).ofLp with hv
  have h1 : H.adjMatrix ℝ *ᵥ v = (adj_herm H).eigenvalues i • v := (adj_herm H).mulVec_eigenvectorBasis i
  have hv0 : v ≠ 0 := fun h => (adj_herm H).eigenvectorBasis.orthonormal.ne_zero i (by ext u; exact congrFun h u)
  have pos : 0 < v ⬝ᵥ v := by
    have : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun u _ => mul_self_nonneg _
    exact lt_of_le_of_ne this fun h => hv0 (dotProduct_self_eq_zero.1 h.symm)
  have q := (H.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg v
  have L : H.lapMatrix ℝ = (k : ℝ) • 1 - H.adjMatrix ℝ := by
    ext a b; by_cases hab : a = b <;> simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hab, hreg]
  rw [L, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h1, dotProduct_sub, dotProduct_smul, dotProduct_smul] at q
  simp only [star_trivial, smul_eq_mul] at q
  have : 0 ≤ ((k : ℝ) - (adj_herm H).eigenvalues i) * (v ⬝ᵥ v) := by linarith
  have := nonneg_of_mul_nonneg_left this pos
  linarith

/-- the bound (T): the number of triangles is not negative -/
lemma bound_T [Nonempty W] {k : ℕ} (hreg : ∀ v, H.degree v = k) (hk : 0 < k) {δ s : ℝ} (hδ : 0 < δ) (hs : s * Fintype.card W = SA H δ) (s1 : s ≤ 1) : 0 ≤ RU.Tp δ k s := by
  have n0 : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have s0 : 0 ≤ s := by
    refine nonneg_of_mul_nonneg_left (b := (Fintype.card W : ℝ)) ?_ n0
    rw [hs]; exact Finset.sum_nonneg fun _ _ => le_max_right _ _
  have key : ∀ b : ℝ, 0 ≤ b → 0 ≤ k * δ + k ^ 2 * s - 2 * b * k * (1 - s) + b ^ 2 * (δ + s) := by
    intro b hb
    have t : ∀ i, 0 ≤ ((adj_herm H).eigenvalues i + b) ^ 2 * (δ - (adj_herm H).eigenvalues i) + (k + b) ^ 2 * max ((adj_herm H).eigenvalues i - δ) 0 := by
      intro i
      have h1 := ev_le hreg i
      set x := (adj_herm H).eigenvalues i
      rcases le_total x δ with h | h
      · rw [max_eq_right (by linarith), mul_zero, add_zero]; exact mul_nonneg (sq_nonneg _) (by linarith)
      · rw [max_eq_left (by linarith)]
        have : (x + b) ^ 2 ≤ (k + b) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        have := mul_nonneg (sub_nonneg.2 this) (sub_nonneg.2 h)
        linarith
    have S := Finset.sum_nonneg fun i (_ : i ∈ (univ : Finset W)) => t i
    have e : ∀ i, ((adj_herm H).eigenvalues i + b) ^ 2 * (δ - (adj_herm H).eigenvalues i) + (k + b) ^ 2 * max ((adj_herm H).eigenvalues i - δ) 0
        = (δ - 2 * b) * (adj_herm H).eigenvalues i ^ 2 + (-1) * (adj_herm H).eigenvalues i ^ 3 + (2 * b * δ - b ^ 2) * (adj_herm H).eigenvalues i + b ^ 2 * δ + (k + b) ^ 2 * max ((adj_herm H).eigenvalues i - δ) 0 := fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_ev, sum_ev_sq hreg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at S
    have hs' : ∑ i, max ((adj_herm H).eigenvalues i - δ) 0 = s * Fintype.card W := hs.symm
    rw [hs'] at S
    have c := sum_ev_cube (H := H)
    refine nonneg_of_mul_nonneg_left (b := (Fintype.card W : ℝ)) ?_ n0
    linarith
  have D : 0 < δ + s := by linarith
  have := key (k * (1 - s) / (δ + s)) (div_nonneg (mul_nonneg k0.le (by linarith)) D.le)
  have e : k * δ + k ^ 2 * s - 2 * (k * (1 - s) / (δ + s)) * k * (1 - s) + (k * (1 - s) / (δ + s)) ^ 2 * (δ + s) = k / (δ + s) * RU.Tp δ k s := by unfold RU.Tp; field_simp; ring
  rw [e] at this
  exact nonneg_of_mul_nonneg_right this (by positivity)

/-- `α ≥ N/(k+1)` -/
lemma indep_ge {k : ℕ} (hreg : ∀ v, H.degree v = k) : (Fintype.card W : ℝ) ≤ H.indepNum * (k + 1) := by
  obtain ⟨I, hI⟩ := H.exists_isNIndepSet_indepNum
  have cov : (Finset.univ : Finset W) ⊆ I.biUnion fun i => insert i (H.neighborFinset i) := by
    intro v _
    by_contra hv
    simp only [Finset.mem_biUnion, Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_exists, not_and, not_or] at hv
    have hvI : v ∉ I := fun h => (hv v h).1 rfl
    have : H.IsIndepSet ((insert v I : Finset W) : Set W) := by
      rw [Finset.coe_insert]; intro a ha b hb hab h
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact hab rfl
      · exact (hv b hb).2 h.symm
      · exact (hv a ha).2 h
      · exact hI.isIndepSet ha hb hab h
    have := this.card_le_indepNum
    rw [Finset.card_insert_of_notMem hvI, hI.card_eq] at this; omega
  have c := (Finset.card_le_card cov).trans Finset.card_biUnion_le
  have : ∀ i ∈ I, (insert i (H.neighborFinset i)).card = k + 1 := fun i _ => by
    rw [Finset.card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree, hreg]
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, hI.card_eq, Finset.card_univ] at c
  exact_mod_cast c

/-- what one component contributes -/
lemma component_bound [Nonempty W] {k c : ℕ} (hc : 1 ≤ c) (hreg : ∀ v, H.degree v = k)
    (h1 : k = c + 1 → 0.2226 * (Fintype.card W : ℝ) ≤ H.indepNum) (h2 : k = c + 2 → 9 ≤ c → c ≤ 76 → 0.15 * (Fintype.card W : ℝ) ≤ H.indepNum) :
    8 / 5 * ((Fintype.card W : ℝ) - H.indepNum) ≤ tn (lapS H c) + (1 - 8 * ((c : ℝ) - 1) / (5 * c)) * (((k : ℝ) - c) * Fintype.card W) := by
  have n0 : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have c0 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have α1 := indep_ge hreg
  set n : ℝ := (Fintype.card W : ℝ) with hn
  set α : ℝ := (H.indepNum : ℝ)
  rcases Nat.lt_trichotomy k c with h | h | h
  · -- degree less than c
    have hk : (k : ℝ) + 1 ≤ c := by exact_mod_cast h
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have t : (c - k : ℝ) * n ≤ tn (lapS H c) := by
      refine le_trans ?_ (abs_trace_le (lapS_herm H c))
      have : (lapS H c).trace = ((k : ℝ) - c) * n := by
        simp only [Matrix.trace, Matrix.diag_apply, lapS_apply, if_true, SimpleGraph.irrefl, if_false, sub_zero, hreg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      rw [this]; refine le_trans (le_of_eq ?_) (neg_le_abs _); ring
    have αn : n / (k + 1) ≤ α := by rw [div_le_iff₀ (by linarith)]; exact α1
    have e : 8 / 5 * n * ((c - k) * (c - 1) / c - k / (k + 1)) + 8 / 5 * (n - n / (k + 1)) = (c - k : ℝ) * n + (1 - 8 * ((c : ℝ) - 1) / (5 * c)) * (((k : ℝ) - c) * n) := by field_simp; ring
    have p : 0 ≤ (c - k : ℝ) * (c - 1) / c - k / (k + 1) := by
      rw [sub_nonneg, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_nonneg (show 0 ≤ (c : ℝ) - k - 1 by linarith) (show 0 ≤ (c - 1 : ℝ) * (k + 1) by nlinarith)]
    have := mul_nonneg (show 0 ≤ 8 / 5 * n by linarith) p
    linarith
  · subst h
    have e0 : tn (lapS H k) = ∑ i, |(adj_herm H).eigenvalues i| := by
      rw [tn_lapS_regular hreg]; simp only [sub_self, zero_smul, sub_zero]; rw [tn_eq (adj_herm H)]
    have := energy_ge_two_tau H
    have α0 : α ≤ n := by
      obtain ⟨I, hI⟩ := H.exists_isNIndepSet_indepNum
      have := hI.card_eq ▸ Finset.card_le_univ I
      have h : (H.indepNum : ℝ) ≤ Fintype.card W := by exact_mod_cast this
      exact h
    rw [sub_self, zero_mul, mul_zero, add_zero, e0]; linarith
  · -- degree larger than c
    obtain ⟨d, hd⟩ : ∃ d, d = k - c := ⟨_, rfl⟩
    have d1 : 1 ≤ d := by omega
    have hkc : (k : ℝ) = c + d := by exact_mod_cast (by omega : k = c + d)
    have d0 : (0 : ℝ) < d := by exact_mod_cast d1
    obtain ⟨s, hs⟩ : ∃ s, s = SA H d / n := ⟨_, rfl⟩
    have hs' : s * n = SA H d := by rw [hs]; field_simp
    have s0 : 0 ≤ s := by rw [hs]; exact div_nonneg (Finset.sum_nonneg fun _ _ => le_max_right _ _) n0.le
    have t : tn (lapS H c) = (2 * s + d) * n := by
      rw [tn_lapS_regular hreg, hkc, add_sub_cancel_left, ← tn_shift (adj_herm H)]
      have : ∀ i, |(adj_herm H).eigenvalues i - d| = 2 * max ((adj_herm H).eigenvalues i - d) 0 - ((adj_herm H).eigenvalues i - d) := fun i => by
        rcases le_total 0 ((adj_herm H).eigenvalues i - d) with h | h
        · rw [abs_of_nonneg h, max_eq_left h]; ring
        · rw [abs_of_nonpos h, max_eq_right h]; ring
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_ev, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      show 2 * SA H d - _ = _
      rw [← hs']; ring
    have cond : RU.Cond d k s := ⟨s0, fun h => by
        have := regular_cubic (G := H) hreg d0.le (s := s) (by rw [hs]; unfold SA; rw [hn]; ring) h
        unfold RU.Kp; linarith, fun h => bound_T hreg (by omega) d0 hs' h⟩
    -- the ratio
    obtain ⟨a, ha⟩ : ∃ a, a = α / n := ⟨_, rfl⟩
    have ha' : α = a * n := by rw [ha]; field_simp
    have a0 : 0 ≤ a := by rw [ha]; positivity
    have a1 : 1 / ((k : ℝ) + 1) ≤ a := by rw [ha, div_le_div_iff₀ (by positivity) n0]; linarith
    suffices V : 1 ≤ (d : ℝ) / 4 + d / c + 5 / 4 * s + a by
      rw [t, hkc, ha', add_sub_cancel_left]
      have e : (2 * s + d) * n + (1 - 8 * ((c : ℝ) - 1) / (5 * c)) * (d * n) - 8 / 5 * (n - a * n) = 8 / 5 * n * ((d : ℝ) / 4 + d / c + 5 / 4 * s + a - 1) := by field_simp; ring
      have := mul_nonneg (show 0 ≤ 8 / 5 * n by linarith) (sub_nonneg.2 V)
      linarith
    by_contra hV
    push Not at hV
    have hck : (c : ℝ) = k - d := by linarith
    rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ 4 ≤ d by omega) with rfl | rfl | rfl | h4
    · push_cast at *
      have := RU.case1 (k := k) (by omega) cond (a := a) (by rw [← hck]; linarith)
      have h := h1 (by omega)
      rw [ha] at this
      rw [div_lt_iff₀ n0] at this; linarith
    · push_cast at *
      obtain ⟨u1, u2, u3⟩ := RU.case2 (k := k) (by omega) cond a1 (by rw [← hck]; linarith)
      have h := h2 (by omega) (by omega) (by omega)
      rw [ha, div_lt_iff₀ n0] at u1; linarith
    · push_cast at *
      exact RU.case3 (k := k) (by omega) cond a0 (by rw [← hck]; linarith)
    · have : (4 : ℝ) ≤ d := by exact_mod_cast h4
      have : 0 ≤ (d : ℝ) / c := by positivity
      linarith
end
end LapEnergy
