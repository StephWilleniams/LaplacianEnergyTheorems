/- Connected split graphs: `tr (L - c I)^+ ≥ τ + β tr(L - c I)` with `β = 1 - 1/m`, `m = ⌈c⌉`. -/
import TrivPerf

open Matrix Finset

universe u

namespace LapEnergy
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- degree inside `S` -/
noncomputable def dg (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (u : V) : ℝ := ∑ v ∈ S, if G.Adj u v then 1 else 0

lemma Fq_eq (S : Finset V) (c : ℝ) (Q : Matrix V V ℝ) : Fq G S c Q = ∑ u ∈ S, ((dg G S u - c) * Q u u - ∑ v ∈ S, if G.Adj u v then Q u v else 0) := by
  unfold Fq dg
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have : ∀ v, (if G.Adj u v then Q u u - Q u v else 0) = (if G.Adj u v then (1 : ℝ) else 0) * Q u u - if G.Adj u v then Q u v else 0 := by intro v; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring

lemma Fq_add (S : Finset V) (c : ℝ) (P Q : Matrix V V ℝ) : Fq G S c (P + Q) = Fq G S c P + Fq G S c Q := by
  rw [Fq_eq, Fq_eq, Fq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have : ∀ v, (if G.Adj u v then (P + Q) u v else 0) = (if G.Adj u v then P u v else 0) + if G.Adj u v then Q u v else 0 := by intro v; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_add_distrib, Matrix.add_apply]; ring
lemma Fq_sub (S : Finset V) (c : ℝ) (P Q : Matrix V V ℝ) : Fq G S c (P - Q) = Fq G S c P - Fq G S c Q := by
  have := Fq_add (G := G) S c (P - Q) Q
  rw [sub_add_cancel] at this; linarith

lemma dg_nonneg (S : Finset V) (u : V) : 0 ≤ dg G S u := Finset.sum_nonneg fun v _ => by split_ifs <;> norm_num

/-- the projection onto the coordinates in `T` -/
noncomputable def QD (T : Finset V) : Matrix V V ℝ := diagonal fun u => if u ∈ T then 1 else 0
lemma QD_prj (T : Finset V) : Prj T (QD T) := by
  refine ⟨fun u v => ?_, ?_, fun u v hu => ?_⟩
  · unfold QD; by_cases h : u = v
    · rw [h]
    · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]
  · unfold QD; rw [Matrix.diagonal_mul_diagonal]; congr 1; ext u; split_ifs <;> norm_num
  · unfold QD; by_cases h : u = v
    · subst h; simp [hu]
    · rw [Matrix.diagonal_apply_ne _ h]
lemma QD_F {S T : Finset V} (h : T ⊆ S) (c : ℝ) : Fq G S c (QD T) = ∑ u ∈ T, (dg G S u - c) := by
  rw [Fq_eq]
  have : ∀ u ∈ S, ((dg G S u - c) * QD T u u - ∑ v ∈ S, if G.Adj u v then QD T u v else 0) = if u ∈ T then dg G S u - c else 0 := by
    intro u _
    have h0 : ∑ v ∈ S, (if G.Adj u v then QD T u v else 0) = 0 := Finset.sum_eq_zero fun v _ => by
      split_ifs with h
      · unfold QD; rw [Matrix.diagonal_apply_ne _ h.ne]
      · rfl
    rw [h0, QD, Matrix.diagonal_apply_eq]; split_ifs <;> ring
  rw [Finset.sum_congr rfl this, Finset.sum_ite_mem, Finset.inter_eq_right.2 h]

/-- the projection onto the vectors on `T ⊆ S` with sum 0 -/
lemma QJ_F' {S T : Finset V} (h : T ⊆ S) (hT : T.Nonempty) (c : ℝ) :
    Fq G S c (QJ T) = (1 - 1 / (T.card : ℝ)) * ∑ u ∈ T, dg G S u + E2 G T / T.card - c * ((T.card : ℝ) - 1) := by
  have c0 : (T.card : ℝ) ≠ 0 := by have := Finset.card_pos.2 hT; positivity
  rw [Fq_eq, ← Finset.sum_subset h fun u _ hu => by
    rw [(QJ_prj T).supp u u hu, Finset.sum_eq_zero fun v _ => by rw [(QJ_prj T).supp u v hu]; simp]; ring]
  have a : ∀ u ∈ T, ((dg G S u - c) * QJ T u u - ∑ v ∈ S, if G.Adj u v then QJ T u v else 0) = (dg G S u - c) * (1 - 1 / (T.card : ℝ)) + (1 / (T.card : ℝ)) * dg G T u := by
    intro u hu
    rw [← Finset.sum_subset h fun v _ hv => by rw [(QJ_prj T).supp' u v hv]; simp]
    have : ∀ v ∈ T, (if G.Adj u v then QJ T u v else 0) = -(1 / (T.card : ℝ)) * if G.Adj u v then 1 else 0 := by
      intro v hv; split_ifs with e
      · simp [QJ, hu, hv, e.ne]
      · ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, show QJ T u u = 1 - 1 / (T.card : ℝ) by simp [QJ, hu]]
    unfold dg; ring
  rw [Finset.sum_congr rfl a, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  unfold E2 dg
  field_simp; ring

/-- the projection onto `(e_j - e_i)/√2` -/
lemma QP_prj {S : Finset V} {i j : V} (hi : i ∈ S) (hj : j ∈ S) (h : i ≠ j) : Prj S (QW i {j}) :=
  (QW_prj i {j} (by simpa using h) (by simp)).mono (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
lemma QP_apply {i j : V} (u v : V) : QW i {j} u v = (if u = i then -1 else if u = j then 1 else 0) * (if v = i then -1 else if v = j then 1 else 0) / 2 := by
  simp only [QW, wv, Matrix.of_apply, Finset.card_singleton, Finset.mem_singleton]; norm_num
lemma QP_F {S : Finset V} {i j : V} (hi : i ∈ S) (hj : j ∈ S) (h : i ≠ j) (c : ℝ) :
    Fq G S c (QW i {j}) = (dg G S i + dg G S j) / 2 + (if G.Adj i j then 1 else 0) - c := by
  rw [Fq_eq, Finset.sum_sub_distrib]
  have a : ∑ u ∈ S, (dg G S u - c) * QW i {j} u u = (dg G S i + dg G S j) / 2 - c := by
    have : ∀ u, (dg G S u - c) * QW i {j} u u = (if u = i then (dg G S i - c) / 2 else 0) + if u = j then (dg G S j - c) / 2 else 0 := by
      intro u; rw [QP_apply]
      by_cases h1 : u = i
      · subst h1; simp [h]; ring
      · by_cases h2 : u = j
        · subst h2; simp [h1]; ring
        · simp [h1, h2]
    rw [Finset.sum_congr rfl fun u _ => this u, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos hi, if_pos hj]; ring
  have b : ∑ u ∈ S, ∑ v ∈ S, (if G.Adj u v then QW i {j} u v else 0) = -(if G.Adj i j then 1 else 0) := by
    have row : ∀ u, ∑ v ∈ S, (if G.Adj u v then QW i {j} u v else 0) = (if u = i then -1 else if u = j then 1 else 0) / 2 * ((if G.Adj u j then 1 else 0) - if G.Adj u i then 1 else 0) := by
      intro u
      have : ∀ v, (if G.Adj u v then QW i {j} u v else 0) = (if u = i then -1 else if u = j then 1 else 0) / 2 * ((if v = j then (if G.Adj u j then 1 else 0) else 0) - if v = i then (if G.Adj u i then 1 else 0) else 0) := by
        intro v; rw [QP_apply]
        by_cases h1 : v = i
        · subst h1; simp only [h, if_true, if_false]; split_ifs <;> ring
        · by_cases h2 : v = j
          · subst h2; simp only [h1, if_true, if_false]; split_ifs <;> ring
          · simp [h1, h2]
      rw [Finset.sum_congr rfl fun v _ => this v, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos hi, if_pos hj]
    rw [Finset.sum_congr rfl fun u _ => row u]
    have : ∀ u, (if u = i then (-1 : ℝ) else if u = j then 1 else 0) / 2 * ((if G.Adj u j then 1 else 0) - if G.Adj u i then 1 else 0)
        = (if u = i then -(if G.Adj i j then 1 else 0) / 2 else 0) + if u = j then -(if G.Adj i j then 1 else 0) / 2 else 0 := by
      intro u
      by_cases h1 : u = i
      · subst h1; simp only [h, if_true, if_false, G.irrefl]; ring
      · by_cases h2 : u = j
        · subst h2; simp only [h1, if_true, if_false, G.irrefl, G.adj_comm u i]; ring
        · simp [h1, h2]
    rw [Finset.sum_congr rfl fun u _ => this u, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos hi, if_pos hj]; ring
  rw [a, b]; ring

lemma Prj.sub {S : Finset V} {P D : Matrix V V ℝ} (hP : Prj S P) (hD : Prj S D) (h : P * D = D) : Prj S (P - D) := by
  have h' : D * P = D := by
    have e1 : Pᵀ = P := by ext u v; exact hP.symm v u
    have e2 : Dᵀ = D := by ext u v; exact hD.symm v u
    have := congrArg Matrix.transpose h
    rwa [Matrix.transpose_mul, e1, e2] at this
  refine ⟨fun u v => by rw [Matrix.sub_apply, Matrix.sub_apply, hP.symm, hD.symm], ?_, fun u v hu => by rw [Matrix.sub_apply, hP.supp u v hu, hD.supp u v hu, sub_zero]⟩
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h, h', hP.idem, hD.idem]; simp
end LapEnergy
