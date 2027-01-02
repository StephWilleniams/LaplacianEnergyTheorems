/- Lower bounds for `tr (L(H) - c I)^+` by projections, for vertex sets `S` of a fixed graph, and their sum over the components. -/
import CycTools

open Matrix Finset

universe u

namespace LapEnergy
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `Q` is an orthogonal projection supported on `S` -/
structure Prj (S : Finset V) (Q : Matrix V V ℝ) : Prop where
  symm : ∀ u v, Q u v = Q v u
  idem : Q * Q = Q
  supp : ∀ u v, u ∉ S → Q u v = 0

/-- twice the number of edges inside `S` -/
noncomputable def E2 (S : Finset V) : ℝ := ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then 1 else 0
/-- `tr ((L(G[S]) - c I) Q)` -/
noncomputable def Fq (S : Finset V) (c : ℝ) (Q : Matrix V V ℝ) : ℝ := ∑ u ∈ S, ∑ v ∈ S, (if G.Adj u v then Q u u - Q u v else 0) - c * ∑ u ∈ S, Q u u

/-- `tr (L(G[S]) - c I)^+ ≥ a τ(G[S]) + b tr(L(G[S]) - c I)`, with witnesses: an independent set `I` and a projection `Q` -/
def Wset (a b c : ℝ) (S : Finset V) : Prop :=
  ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧ ∃ Q, Prj S Q ∧ a * ((S.card : ℝ) - I.card) + b * (E2 G S - c * S.card) ≤ Fq G S c Q

variable {G}

lemma Prj.supp' {S : Finset V} {Q : Matrix V V ℝ} (h : Prj S Q) (u v : V) (hv : v ∉ S) : Q u v = 0 := by rw [h.symm]; exact h.supp v u hv
lemma Prj.zero (S : Finset V) : Prj S (0 : Matrix V V ℝ) := ⟨fun _ _ => rfl, by simp, fun _ _ _ => rfl⟩
lemma Prj.mono {S T : Finset V} {Q : Matrix V V ℝ} (h : Prj S Q) (hST : S ⊆ T) : Prj T Q := ⟨h.symm, h.idem, fun u v hu => h.supp u v fun h => hu (hST h)⟩

lemma Prj.add {S T : Finset V} {P Q : Matrix V V ℝ} (hP : Prj S P) (hQ : Prj S Q) (h0 : P * Q = 0) : Prj S (P + Q) := by
  have h1 : Q * P = 0 := by
    have e1 : Pᵀ = P := by ext u v; exact hP.symm v u
    have e2 : Qᵀ = Q := by ext u v; exact hQ.symm v u
    have := congrArg Matrix.transpose h0
    rwa [Matrix.transpose_mul, e1, e2, Matrix.transpose_zero] at this
  refine ⟨fun u v => by rw [Matrix.add_apply, Matrix.add_apply, hP.symm, hQ.symm], ?_, fun u v hu => by rw [Matrix.add_apply, hP.supp u v hu, hQ.supp u v hu, add_zero]⟩
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h0, h1, hP.idem, hQ.idem]; simp

lemma Prj.mul_disj {S T : Finset V} {P Q : Matrix V V ℝ} (hP : Prj S P) (hQ : Prj T Q) (hd : Disjoint S T) : P * Q = 0 := by
  ext u v
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun w _ => ?_
  by_cases h : w ∈ S
  · rw [hQ.supp w v (Finset.disjoint_left.1 hd h), mul_zero]
  · rw [hP.supp' u w h, zero_mul]

section union
variable {S T : Finset V}
lemma E2_union (hd : Disjoint S T) (h : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y) : E2 G (S ∪ T) = E2 G S + E2 G T := by
  unfold E2
  rw [Finset.sum_union hd]
  congr 1
  · refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_union hd, Finset.sum_eq_zero (s := T) fun v hv => if_neg (h u hu v hv), add_zero]
  · refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_union hd, Finset.sum_eq_zero (s := S) fun v hv => if_neg fun e => h v hv u hu e.symm, zero_add]

lemma Fq_union (hd : Disjoint S T) (h : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y) {c : ℝ} {P Q : Matrix V V ℝ} (hP : Prj S P) (hQ : Prj T Q) :
    Fq G (S ∪ T) c (P + Q) = Fq G S c P + Fq G T c Q := by
  unfold Fq
  rw [Finset.sum_union hd, Finset.sum_union hd]
  have a1 : ∀ u ∈ S, ∀ v, (P + Q) u v = P u v := fun u hu v => by rw [Matrix.add_apply, hQ.supp u v (Finset.disjoint_left.1 hd hu), add_zero]
  have a2 : ∀ u ∈ T, ∀ v, (P + Q) u v = Q u v := fun u hu v => by rw [Matrix.add_apply, hP.supp u v (Finset.disjoint_right.1 hd hu), zero_add]
  have b1 : ∑ u ∈ S, ∑ v ∈ S ∪ T, (if G.Adj u v then (P + Q) u u - (P + Q) u v else 0) = ∑ u ∈ S, ∑ v ∈ S, (if G.Adj u v then P u u - P u v else 0) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_union hd, Finset.sum_eq_zero (s := T) fun v hv => if_neg (h u hu v hv), add_zero]
    exact Finset.sum_congr rfl fun v _ => by rw [a1 u hu, a1 u hu]
  have b2 : ∑ u ∈ T, ∑ v ∈ S ∪ T, (if G.Adj u v then (P + Q) u u - (P + Q) u v else 0) = ∑ u ∈ T, ∑ v ∈ T, (if G.Adj u v then Q u u - Q u v else 0) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_union hd, Finset.sum_eq_zero (s := S) fun v hv => if_neg fun e => h v hv u hu e.symm, zero_add]
    exact Finset.sum_congr rfl fun v _ => by rw [a2 u hu, a2 u hu]
  rw [b1, b2, Finset.sum_congr rfl fun u hu => a1 u hu u, Finset.sum_congr (s₁ := T) rfl fun u hu => a2 u hu u]
  ring

lemma indep_union {I J : Finset V} (hI : I ⊆ S) (hJ : J ⊆ T) (iI : G.IsIndepSet (I : Set V)) (iJ : G.IsIndepSet (J : Set V)) (h : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y) :
    G.IsIndepSet ((I ∪ J : Finset V) : Set V) := by
  intro x hx y hy hxy hadj
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact iI hx hy hxy hadj
  · exact h x (hI hx) y (hJ hy) hadj
  · exact h y (hI hy) x (hJ hx) hadj.symm
  · exact iJ hx hy hxy hadj

lemma Wset.union {a b c : ℝ} (hd : Disjoint S T) (h : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y) (hS : Wset G a b c S) (hT : Wset G a b c T) : Wset G a b c (S ∪ T) := by
  obtain ⟨I, hI, iI, P, hP, e1⟩ := hS
  obtain ⟨J, hJ, iJ, Q, hQ, e2⟩ := hT
  refine ⟨I ∪ J, Finset.union_subset_union hI hJ, indep_union hI hJ iI iJ h, P + Q,
    (hP.mono Finset.subset_union_left).add (T := T) (hQ.mono Finset.subset_union_right) (hP.mul_disj hQ hd), ?_⟩
  rw [Fq_union hd h hP hQ, E2_union hd h, Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left hI (Finset.disjoint_of_subset_right hJ hd))]
  push_cast; linarith
end union

/-- **Sum over the components.** -/
lemma Wset.univ {a b c : ℝ} [Fintype G.ConnectedComponent] [DecidableEq G.ConnectedComponent] (h : ∀ K : G.ConnectedComponent, Wset G a b c (Finset.univ.filter fun v => G.connectedComponentMk v = K)) :
    Wset G a b c Finset.univ := by
  have key : ∀ T : Finset G.ConnectedComponent, Wset G a b c (Finset.univ.filter fun v => G.connectedComponentMk v ∈ T) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨∅, by simp, by simp, 0, Prj.zero _, ?_⟩
      simp [E2, Fq]
    | insert K T hK ih =>
      have e : (Finset.univ.filter fun v => G.connectedComponentMk v ∈ insert K T) = (Finset.univ.filter fun v => G.connectedComponentMk v = K) ∪ (Finset.univ.filter fun v => G.connectedComponentMk v ∈ T) := by
        ext v; simp
      rw [e]
      refine Wset.union ?_ ?_ (h K) ih
      · rw [Finset.disjoint_left]; intro v hv hv'
        simp only [mem_filter, mem_univ, true_and] at hv hv'
        exact hK (hv ▸ hv')
      · intro x hx y hy hadj
        simp only [mem_filter, mem_univ, true_and] at hx hy
        rw [← SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj, hx] at hy
        exact hK hy
  have := key Finset.univ
  simpa using this

/-- the energy bound -/
lemma lapEnergy_ge_of_Wset {a b : ℝ} (ha : 0 ≤ a) (h : Wset G a b (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) Finset.univ) :
    2 * a * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  obtain ⟨I, -, hI, Q, hQ, e⟩ := h
  have t0 : (lapS G (2 * (G.edgeFinset.card : ℝ) / Fintype.card V)).trace = 0 := by
    rw [← sum_shift G]; simp only [Matrix.trace, Matrix.diag_apply, lapS_apply, if_true, SimpleGraph.irrefl, if_false, sub_zero]
  have eE : E2 G Finset.univ = ∑ u, (G.degree u : ℝ) := by unfold E2; exact Finset.sum_congr rfl fun u _ => (LS.deg_eq G u).symm
  have e0 : E2 G Finset.univ - 2 * (G.edgeFinset.card : ℝ) / Fintype.card V * (Finset.univ : Finset V).card = 0 := by
    have := sum_shift G
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at this
    rw [eE]; linarith
  rw [e0, mul_zero, add_zero, Finset.card_univ] at e
  rw [lapEnergy_eq_tn]
  generalize 2 * (G.edgeFinset.card : ℝ) / Fintype.card V = c at *
  have hS : ((2 : ℝ) • Q - 1).IsHermitian := by
    ext u v; simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply, star_trivial, Matrix.one_apply, hQ.symm v u, eq_comm]
  have h2 : ((2 : ℝ) • Q - 1) * ((2 : ℝ) • Q - 1) = ((1 : ℝ) ^ 2) • 1 := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hQ.idem, smul_smul]
    module
  have T := tn_refl (lapS_herm G c) hS one_pos h2
  rw [one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, t0, sub_zero, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at T
  have F : (lapS G c * Q).trace = Fq G Finset.univ c Q := by
    unfold Fq
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.mul_apply]
    have : ∀ v, lapS G c u v * Q v u = (if u = v then ((G.degree u : ℝ) - c) * Q u u else 0) - if G.Adj u v then Q u v else 0 := by
      intro v; rw [lapS_apply, hQ.symm v u]
      by_cases h : u = v
      · subst h; simp
      · simp [h]
    rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos (mem_univ _), LS.deg_eq, sub_mul, Finset.sum_mul]
    have : ∀ v, (if G.Adj u v then Q u u - Q u v else 0) = (if G.Adj u v then (1 : ℝ) else 0) * Q u u - if G.Adj u v then Q u v else 0 := by intro v; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_sub_distrib]; ring
  rw [F] at T
  have hα : (I.card : ℝ) ≤ G.indepNum := by exact_mod_cast hI.card_le_indepNum
  have := mul_le_mul_of_nonneg_left hα ha
  linarith
end LapEnergy
#print axioms LapEnergy.lapEnergy_ge_of_Wset
