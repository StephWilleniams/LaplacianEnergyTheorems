/- Examples from the text whose components are complete graphs, cycles and strongly regular graphs. -/
import Union
import Graph54
import Graph18
import LimDense
import Mathlib.Combinatorics.SimpleGraph.Circulant

open Matrix Finset

namespace LapEnergy

section tools
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `L - c I` and `Q - c I` for a regular graph in terms of `A` -/
lemma tn_lapS_regular {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : ∀ u, G.degree u = k) (c : ℝ) :
    tn (lapS G c) = tn (G.adjMatrix ℝ - ((k : ℝ) - c) • 1) := by
  have h : -(lapS G c) = G.adjMatrix ℝ - ((k : ℝ) - c) • 1 := by
    ext a b; rw [Matrix.neg_apply, lapS_apply, hG]; by_cases hab : a = b <;> simp [hab]
  rw [← h, tn_neg (lapS_herm G c)]
lemma tn_sigS_regular {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : ∀ u, G.degree u = k) (c : ℝ) :
    tn (sigS G c) = tn (G.adjMatrix ℝ - (c - (k : ℝ)) • 1) := by
  congr 1; ext a b; rw [sigS_apply, hG]; by_cases hab : a = b <;> simp [hab]

/-- If the integer matrix `A` satisfies `A² = Y` and `A³ = a A² + b A + c`, and `|x - s| = q0 + q1 x + q2 x²` for the three roots, then
the trace norm of `A - s I` can be read off from traces. -/
lemma tn_cubic {H : Matrix V V ℝ} (hH : H.IsHermitian) (A Y : V → V → ℤ) (hA : ∀ u v, H u v = A u v) (a b c : ℤ)
    (h2 : ∀ u v, ∑ w, A u w * A w v = Y u v) (h3 : ∀ u v, ∑ w, Y u w * A w v = a * Y u v + b * A u v + if u = v then c else 0)
    (s q0 q1 q2 : ℝ) (hq : ∀ x : ℝ, x ^ 3 = a * x ^ 2 + b * x + c → |x - s| = q0 + q1 * x + q2 * x ^ 2) :
    tn (H - s • 1) = q0 * Fintype.card V + q1 * ((∑ u, A u u : ℤ) : ℝ) + q2 * ((∑ u, Y u u : ℤ) : ℝ) := by
  have e2 : ∀ u v, (H * H) u v = Y u v := fun u v => by
    rw [Matrix.mul_apply, ← h2]; push_cast; exact Finset.sum_congr rfl fun w _ => by rw [hA, hA]
  have e3 : H ^ 3 = (a : ℝ) • H ^ 2 + (b : ℝ) • H + (c : ℝ) • 1 := by
    ext u v
    rw [pow_succ, pow_two, Matrix.mul_apply]
    simp only [Matrix.add_apply, Matrix.smul_apply, e2, hA, smul_eq_mul, Matrix.one_apply]
    have : ∑ w, (Y u w : ℝ) * A w v = a * Y u v + b * A u v + if u = v then (c : ℝ) else 0 := by
      have := h3 u v
      have := congrArg (Int.cast (R := ℝ)) this
      push_cast at this; exact this
    rw [this]; split_ifs <;> simp
  open Polynomial in
  have := tn_of_poly hH (p := X ^ 3 - (C (a : ℝ) * X ^ 2 + C (b : ℝ) * X + C (c : ℝ))) (q := C q0 + C q1 * X + C q2 * X ^ 2) (by
    simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
    rw [e3]; abel) s (fun x hx => by
      simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx ⊢
      exact hq x (by linarith))
  rw [this]
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, pow_two]
  congr 1
  · congr 1
    simp only [Matrix.trace, Matrix.diag_apply, hA]; push_cast; rfl
  · simp only [Matrix.trace, Matrix.diag_apply, e2]; push_cast; rfl

theorem tn_sigS_top [Nonempty V] {c : ℝ} (hc0 : (Fintype.card V : ℝ) - 2 ≤ c) (hc : c ≤ 2 * Fintype.card V - 2) :
    tn (sigS (⊤ : SimpleGraph V) c) = (2 * Fintype.card V - 2 - c) + (Fintype.card V - 1) * (c - (Fintype.card V - 2)) := by
  have n1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have : -sigS (⊤ : SimpleGraph V) c = (c - ((Fintype.card V : ℝ) - 2)) • (1 : Matrix V V ℝ) + (-1 : ℝ) • Matrix.of fun _ _ => (1 : ℝ) := by
    ext a b; rw [Matrix.neg_apply, sigS_apply]
    by_cases h : a = b
    · simp [h, SimpleGraph.complete_graph_degree, Nat.cast_sub n1]; ring
    · simp [h, Matrix.one_apply]
  rw [← tn_neg (sigS_herm _ c), this, tn_xIyJ (by linarith) (by linarith)]; ring
end tools

/-! ### The graph with 18 vertices, and the graph with 54 vertices -/

/-- `α = 6`, so `τ = 12`, for the 18-vertex counterexample. -/
theorem graph18_indepNum_eq : graph18.indepNum = 6 := by
  refine le_antisymm graph18_indepNum ?_
  have h : graph18.IsIndepSet (({1, 6, 8, 9, 10, 11} : Finset (Fin 18)) : Set (Fin 18)) := by
    have : ∀ u ∈ ({1, 6, 8, 9, 10, 11} : Finset (Fin 18)), ∀ v ∈ ({1, 6, 8, 9, 10, 11} : Finset (Fin 18)), ¬ graph18.Adj u v := by decide +kernel
    exact fun u hu v hv _ => this u hu v hv
  exact h.card_le_indepNum

/-- The numbers for the 54-vertex graph: `n = 54`, `α = 9`, `LE = 72` (so `τ = 45` and `LE = (8/5) τ`). -/
theorem graph54_values : Fintype.card V54 = 54 ∧ graph54.indepNum = 9 ∧ lapEnergy graph54 = 72 :=
  ⟨by simp [G54.card_line], G54.indep, graph54_energy⟩

/-! ### The graph of the 27 lines -/
namespace G54
def Agq (u v : Line) : ℤ := if gq24.Adj u v then 1 else 0
def Ygq (u v : Line) : ℤ := if u = v then 10 else if gq24.Adj u v then 1 else 5
lemma gq_sq : ∀ u v, ∑ w, Agq u w * Agq w v = Ygq u v := by decide +kernel
lemma gq_cube : ∀ u v, ∑ w, Ygq u w * Agq w v = 6 * Ygq u v + 45 * Agq u v + if u = v then -50 else 0 := by decide +kernel
lemma gq_deg : ∀ u, gq24.degree u = 10 := by decide +kernel
lemma gq_tr : ∑ u, Agq u u = 0 ∧ ∑ u, Ygq u u = 270 := by decide +kernel
lemma gq_alpha : gq24.indepNum = 6 := by
  apply le_antisymm
  · obtain ⟨I, hI⟩ := gq24.exists_isNIndepSet_indepNum
    rw [← hI.card_eq]; exact alpha_gq I hI.isIndepSet
  · have h : gq24.IsIndepSet ((univ.image fun i : Fin 6 => Line.a i : Finset Line) : Set Line) := by
      have : ∀ u ∈ (univ.image fun i : Fin 6 => Line.a i), ∀ v ∈ (univ.image fun i : Fin 6 => Line.a i), ¬ gq24.Adj u v := by decide +kernel
      exact fun u hu v hv _ => this u hu v hv
    exact le_trans (le_of_eq (by decide +kernel)) h.card_le_indepNum
/-- `∑ |λ_i - 1| = 45` for the adjacency eigenvalues 10, 1 (20 times), -5 (6 times) -/
lemma gq_tn : tn (gq24.adjMatrix ℝ - (1 : ℝ) • 1) = 45 := by
  have hH : (gq24.adjMatrix ℝ).IsHermitian := by have := adj_sub_diag_herm gq24 (fun _ => 0); simpa using this
  rw [tn_cubic hH Agq Ygq (fun u v => by simp [Agq, SimpleGraph.adjMatrix_apply]) 6 45 (-50) gq_sq gq_cube 1 (1 / 3) (-(7 / 15)) (2 / 15) (fun x hx => by
    push_cast at hx
    have : (x - 10) * ((x - 1) * (x + 5)) = 0 := by linear_combination hx
    rcases mul_eq_zero.1 this with h | h
    · rw [show x = 10 by linarith]; norm_num
    rcases mul_eq_zero.1 h with h | h
    · rw [show x = 1 by linarith]; norm_num
    · rw [show x = -5 by linarith]; norm_num), gq_tr.1, gq_tr.2, card_line]
  norm_num
end G54
open G54

/-! ### QE(G) = (312/199) τ(G) -/
/-- 13 copies of the graph of the 27 lines and 27 copies of `K₁₃` -/
abbrev graphQ : SimpleGraph ((Fin 13 × Line) ⊕ (Fin 27 × Fin 13)) := copies (Fin 13) gq24 ⊕g copies (Fin 27) ⊤

/-- **QE(G) = 936, τ(G) = 597, so QE(G) = (312/199) τ(G)** for the disjoint union of 13 copies of the graph of the 27 lines (the collinearity
graph of GQ(2,4)) and 27 copies of `K₁₃`. -/
theorem graphQ_signlessEnergy : signlessEnergy graphQ = 936 ∧
    (Fintype.card ((Fin 13 × Line) ⊕ (Fin 27 × Fin 13)) : ℝ) - graphQ.indepNum = 597 ∧
    signlessEnergy graphQ = 312 / 199 * ((Fintype.card ((Fin 13 × Line) ⊕ (Fin 27 × Fin 13)) : ℝ) - graphQ.indepNum) := by
  have n : (Fintype.card ((Fin 13 × Line) ⊕ (Fin 27 × Fin 13)) : ℝ) = 702 := by simp [card_line]
  have a : graphQ.indepNum = 105 := by
    rw [indepNum_sum, indepNum_copies, indepNum_copies, gq_alpha, indepNum_top]; simp
  have m : 2 * (graphQ.edgeFinset.card : ℝ) = 7722 := by
    rw [two_card_edges_sum, two_card_edges_copies, two_card_edges_copies, two_card_edges_top, two_card_edges]
    simp only [gq_deg]; simp [card_line]; norm_num
  have e : signlessEnergy graphQ = 936 := by
    rw [signlessEnergy_eq_tn, m, n, show (7722 / 702 : ℝ) = 11 by norm_num, tn_sigS_sum, tn_sigS_copies, tn_sigS_copies, tn_sigS_regular gq_deg,
      show (11 : ℝ) - ((10 : ℕ) : ℝ) = 1 by norm_num, gq_tn, tn_sigS_top (by simp; norm_num) (by simp; norm_num)]
    simp; norm_num
  refine ⟨e, by rw [n, a]; norm_num, by rw [e, n, a]; norm_num⟩

/-! ### The Clebsch graph and four K₄ -/
/-- The Clebsch graph: `u ~ v` if the binary words `u`, `v` of length 4 differ in exactly one or in all four places. -/
def clebsch : SimpleGraph (Fin 16) := SimpleGraph.fromRel fun u v => (u.val ^^^ v.val) ∈ [1, 2, 4, 8, 15]
instance : DecidableRel clebsch.Adj := fun u v => by unfold clebsch; rw [SimpleGraph.fromRel_adj]; infer_instance
namespace Cl
def A (u v : Fin 16) : ℤ := if clebsch.Adj u v then 1 else 0
def Y (u v : Fin 16) : ℤ := if u = v then 5 else if clebsch.Adj u v then 0 else 2
lemma sq : ∀ u v, ∑ w, A u w * A w v = Y u v := by decide +kernel
lemma cube : ∀ u v, ∑ w, Y u w * A w v = 3 * Y u v + 13 * A u v + if u = v then -15 else 0 := by decide +kernel
lemma deg : ∀ u, clebsch.degree u = 5 := by decide +kernel
lemma tr : ∑ u, A u u = 0 ∧ ∑ u, Y u u = 80 := by decide +kernel
lemma alpha : clebsch.indepNum = 5 := by
  apply le_antisymm
  · obtain ⟨I, hI⟩ := clebsch.exists_isNIndepSet_indepNum
    rw [← hI.card_eq]
    exact noBig_sound clebsch (fun x y => decide (clebsch.Adj x y)) (fun _ _ h => by simpa using h) 16 5 (List.finRange 16) (by decide +kernel) I hI.isIndepSet
      fun x _ => List.mem_finRange x
  · have h : clebsch.IsIndepSet (({1, 2, 4, 8, 15} : Finset (Fin 16)) : Set (Fin 16)) := by
      have : ∀ u ∈ ({1, 2, 4, 8, 15} : Finset (Fin 16)), ∀ v ∈ ({1, 2, 4, 8, 15} : Finset (Fin 16)), ¬ clebsch.Adj u v := by decide +kernel
      exact fun u hu v hv _ => this u hu v hv
    exact h.card_le_indepNum
lemma tn1 : tn (clebsch.adjMatrix ℝ - (1 : ℝ) • 1) = 24 := by
  have hH : (clebsch.adjMatrix ℝ).IsHermitian := by have := adj_sub_diag_herm clebsch (fun _ => 0); simpa using this
  rw [tn_cubic hH A Y (fun u v => by simp [A, SimpleGraph.adjMatrix_apply]) 3 13 (-15) sq cube 1 (1 / 4) (-(1 / 2)) (1 / 4) (fun x hx => by
    push_cast at hx
    have : (x - 5) * ((x - 1) * (x + 3)) = 0 := by linear_combination hx
    rcases mul_eq_zero.1 this with h | h
    · rw [show x = 5 by linarith]; norm_num
    rcases mul_eq_zero.1 h with h | h
    · rw [show x = 1 by linarith]; norm_num
    · rw [show x = -3 by linarith]; norm_num), tr.1, tr.2]
  norm_num
end Cl

abbrev graphClebsch4K4 : SimpleGraph (Fin 16 ⊕ (Fin 4 × Fin 4)) := clebsch ⊕g copies (Fin 4) ⊤

/-- **LE = 40 and τ = 23, so LE = (40/23) τ, with average degree 4**, for the disjoint union of the Clebsch graph and four copies of `K₄`. -/
theorem clebsch_example : 2 * (graphClebsch4K4.edgeFinset.card : ℝ) / Fintype.card (Fin 16 ⊕ (Fin 4 × Fin 4)) = 4 ∧ lapEnergy graphClebsch4K4 = 40 ∧
    (Fintype.card (Fin 16 ⊕ (Fin 4 × Fin 4)) : ℝ) - graphClebsch4K4.indepNum = 23 := by
  have n : (Fintype.card (Fin 16 ⊕ (Fin 4 × Fin 4)) : ℝ) = 32 := by simp
  have a : graphClebsch4K4.indepNum = 9 := by rw [indepNum_sum, indepNum_copies, Cl.alpha, indepNum_top]; simp
  have m : 2 * (graphClebsch4K4.edgeFinset.card : ℝ) / Fintype.card (Fin 16 ⊕ (Fin 4 × Fin 4)) = 4 := by
    rw [two_card_edges_sum, two_card_edges_copies, two_card_edges_top, two_card_edges, n]
    simp only [Cl.deg]; simp; norm_num
  refine ⟨m, ?_, by rw [n, a]; norm_num⟩
  rw [lapEnergy_eq_tn, m, tn_lapS_sum, tn_lapS_copies, tn_lapS_regular Cl.deg, show ((5 : ℕ) : ℝ) - 4 = 1 by norm_num, Cl.tn1,
    tn_lapS_top (by norm_num) (by simp)]
  simp; norm_num

/-! ### C₅ and three K₂ -/
namespace C5
def G : SimpleGraph (Fin 5) := SimpleGraph.fromRel fun u v => v = u + 1
instance : DecidableRel G.Adj := fun u v => by unfold G; rw [SimpleGraph.fromRel_adj]; infer_instance
def A (u v : Fin 5) : ℤ := if G.Adj u v then 1 else 0
def Y (u v : Fin 5) : ℤ := if u = v then 2 else if G.Adj u v then 0 else 1
lemma sq : ∀ u v, ∑ w, A u w * A w v = Y u v := by decide +kernel
lemma cube : ∀ u v, ∑ w, Y u w * A w v = 1 * Y u v + 3 * A u v + if u = v then -2 else 0 := by decide +kernel
lemma deg : ∀ u, G.degree u = 2 := by decide +kernel
lemma tr : ∑ u, A u u = 0 ∧ ∑ u, Y u u = 10 := by decide +kernel
lemma alpha : G.indepNum = 2 := by
  apply le_antisymm
  · obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
    rw [← hI.card_eq]
    exact noBig_sound G (fun x y => decide (G.Adj x y)) (fun _ _ h => by simpa using h) 5 2 (List.finRange 5) (by decide +kernel) I hI.isIndepSet
      fun x _ => List.mem_finRange x
  · have h : G.IsIndepSet (({0, 2} : Finset (Fin 5)) : Set (Fin 5)) := by
      have : ∀ u ∈ ({0, 2} : Finset (Fin 5)), ∀ v ∈ ({0, 2} : Finset (Fin 5)), ¬ G.Adj u v := by decide +kernel
      exact fun u hu v hv _ => this u hu v hv
    exact h.card_le_indepNum
/-- the adjacency eigenvalues of `C₅` are 2 and `(-1 ± √5)/2`, twice each -/
lemma tnC {s : ℝ} (h1 : (-1 - √5) / 2 ≤ s) (h2 : s ≤ (-1 + √5) / 2) :
    tn (G.adjMatrix ℝ - s • 1) = 2 - s + 2 * √5 := by
  have hH : (G.adjMatrix ℝ).IsHermitian := by have := adj_sub_diag_herm G (fun _ => 0); simpa using this
  have r5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have r5p : 0 < √5 := Real.sqrt_pos.2 (by norm_num)
  have r2 : √5 ≤ 5 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  set m := (-1 - 2 * s) * √5 / 5 with hm
  set al := (2 - s - ((-1 + √5) / 2 - s + m * (2 - (-1 + √5) / 2))) / 5 with hal
  have hms : m * √5 = -1 - 2 * s := by rw [hm]; linear_combination ((-1 - 2 * s) / 5) * r5
  rw [tn_cubic hH A Y (fun u v => by simp [A, SimpleGraph.adjMatrix_apply]) 1 3 (-2) sq cube s
    ((-1 + √5) / 2 - s - m * ((-1 + √5) / 2) - al) (m + al) al (fun x hx => by
      push_cast at hx
      have : (x - 2) * ((x - (-1 + √5) / 2) * (x - (-1 - √5) / 2)) = 0 := by linear_combination hx - (x - 2) / 4 * r5
      rcases mul_eq_zero.1 this with h | h
      · rw [show x = 2 by linarith, abs_of_nonneg (by linarith), hal]; ring
      rcases mul_eq_zero.1 h with h | h
      · rw [show x = (-1 + √5) / 2 by linarith, abs_of_nonneg (by linarith)]; linear_combination (-al / 4) * r5
      · rw [show x = (-1 - √5) / 2 by linarith, abs_of_nonpos (by linarith)]; linear_combination (-al / 4) * r5 + hms), tr.1, tr.2, Fintype.card_fin]
  push_cast
  rw [hal]; linear_combination (-2) * hms
end C5

/-- `C₅` and three copies of `K₂` -/
abbrev graphC5K2 : SimpleGraph (Fin 5 ⊕ (Fin 3 × Fin 2)) := C5.G ⊕g copies (Fin 3) ⊤

/-- **LE(G) = 82/11 + 2√5 < 12 = 2 τ(G)** for the disjoint union of a 5-cycle and three copies of `K₂` (11 vertices). -/
theorem C5K2_example : lapEnergy graphC5K2 = 82 / 11 + 2 * √5 ∧ (Fintype.card (Fin 5 ⊕ (Fin 3 × Fin 2)) : ℝ) - graphC5K2.indepNum = 6 ∧
    lapEnergy graphC5K2 < 12 := by
  have n : (Fintype.card (Fin 5 ⊕ (Fin 3 × Fin 2)) : ℝ) = 11 := by simp
  have a : graphC5K2.indepNum = 5 := by rw [indepNum_sum, indepNum_copies, C5.alpha, indepNum_top]; simp
  have m : 2 * (graphC5K2.edgeFinset.card : ℝ) = 16 := by
    rw [two_card_edges_sum, two_card_edges_copies, two_card_edges_top, two_card_edges]; simp only [C5.deg]; simp; norm_num
  have r1 : √5 < 249 / 110 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have r2 : 23 / 11 ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
  have e : lapEnergy graphC5K2 = 82 / 11 + 2 * √5 := by
    rw [lapEnergy_eq_tn, m, n, tn_lapS_sum, tn_lapS_copies, tn_lapS_regular C5.deg, C5.tnC (by push_cast; linarith) (by push_cast; linarith),
      tn_lapS_top (by norm_num) (by simp; norm_num)]
    simp; ring
  exact ⟨e, by rw [n, a]; norm_num, by rw [e]; linarith⟩

/-! ### Small examples for the signless Laplacian -/
abbrev graphK3K2 : SimpleGraph (Fin 3 ⊕ Fin 2) := ⊤ ⊕g ⊤
/-- **QE = 28/5 < 6 = 2 τ** for the disjoint union of `K₃` and `K₂`. -/
theorem K3K2_example : signlessEnergy graphK3K2 = 28 / 5 ∧ (Fintype.card (Fin 3 ⊕ Fin 2) : ℝ) - graphK3K2.indepNum = 3 := by
  have n : (Fintype.card (Fin 3 ⊕ Fin 2) : ℝ) = 5 := by simp
  have m : 2 * (graphK3K2.edgeFinset.card : ℝ) = 8 := by rw [two_card_edges_sum, two_card_edges_top, two_card_edges_top]; simp; norm_num
  refine ⟨?_, by rw [n, indepNum_sum, indepNum_top, indepNum_top]; norm_num⟩
  rw [signlessEnergy_eq_tn, m, n, tn_sigS_sum, tn_sigS_top (by simp; norm_num) (by simp; norm_num), tn_sigS_top (by simp; norm_num) (by simp; norm_num)]
  simp; norm_num
abbrev graphK4K2 : SimpleGraph (Fin 4 ⊕ (Fin 2 × Fin 2)) := ⊤ ⊕g copies (Fin 2) ⊤
/-- **QE = 8 = (8/5) τ** for the disjoint union of `K₄` and two copies of `K₂`. -/
theorem K4K2_example : signlessEnergy graphK4K2 = 8 ∧ (Fintype.card (Fin 4 ⊕ (Fin 2 × Fin 2)) : ℝ) - graphK4K2.indepNum = 5 := by
  have n : (Fintype.card (Fin 4 ⊕ (Fin 2 × Fin 2)) : ℝ) = 8 := by simp
  have m : 2 * (graphK4K2.edgeFinset.card : ℝ) = 16 := by
    rw [two_card_edges_sum, two_card_edges_copies, two_card_edges_top, two_card_edges_top]; simp; norm_num
  refine ⟨?_, by rw [n, indepNum_sum, indepNum_copies, indepNum_top, indepNum_top]; simp; norm_num⟩
  rw [signlessEnergy_eq_tn, m, n, tn_sigS_sum, tn_sigS_copies, tn_sigS_top (by simp; norm_num) (by simp; norm_num), tn_sigS_top (by simp; norm_num) (by simp; norm_num)]
  simp; norm_num

/-! ### Adding one edge -/
lemma ite_and_mul (P Q : Prop) [Decidable P] [Decidable Q] : (if P ∧ Q then (1 : ℝ) else 0) = (if P then 1 else 0) * (if Q then 1 else 0) := by
  by_cases p : P <;> by_cases q : Q <;> simp [p, q]

lemma lapEnergy_le_of_add_edge {V : Type*} [Fintype V] [DecidableEq V] (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj] {s t : V}
    (hst : s ≠ t) (hG : ¬ G.Adj s t) (adj : ∀ u v, G'.Adj u v ↔ G.Adj u v ∨ (u = s ∧ v = t) ∨ (u = t ∧ v = s)) :
    lapEnergy G' ≤ lapEnergy G + 4 := by
  have hV : (0 : ℝ) < Fintype.card V := by have : Nonempty V := ⟨s⟩; exact_mod_cast Fintype.card_pos
  have ind : ∀ u v, (if G'.Adj u v then (1 : ℝ) else 0) = (if G.Adj u v then 1 else 0) + ((if u = s then 1 else 0) * (if v = t then 1 else 0)
      + (if u = t then 1 else 0) * (if v = s then 1 else 0)) := by
    intro u v
    have := adj u v
    by_cases h1 : G.Adj u v
    · have a : ¬ (u = s ∧ v = t) := by rintro ⟨rfl, rfl⟩; exact hG h1
      have b : ¬ (u = t ∧ v = s) := by rintro ⟨rfl, rfl⟩; exact hG h1.symm
      rw [if_pos h1, if_pos (this.2 (Or.inl h1)), ← ite_and_mul, ← ite_and_mul, if_neg a, if_neg b]; norm_num
    · by_cases a : u = s ∧ v = t
      · have b : ¬ (u = t ∧ v = s) := by rintro ⟨h, -⟩; exact hst (a.1.symm.trans h)
        rw [if_neg h1, if_pos (this.2 (Or.inr (Or.inl a))), ← ite_and_mul, ← ite_and_mul, if_pos a, if_neg b]; norm_num
      · by_cases b : u = t ∧ v = s
        · rw [if_neg h1, if_pos (this.2 (Or.inr (Or.inr b))), ← ite_and_mul, ← ite_and_mul, if_neg a, if_pos b]; norm_num
        · rw [if_neg h1, if_neg (by rw [this]; tauto), ← ite_and_mul, ← ite_and_mul, if_neg a, if_neg b]; norm_num
  have dg : ∀ u, (G'.degree u : ℝ) = G.degree u + ((if u = s then 1 else 0) + (if u = t then 1 else 0)) := by
    intro u
    rw [LS.deg_eq, LS.deg_eq]
    simp only [ind, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', mem_univ, if_true, mul_one]
  have hm : 2 * (G'.edgeFinset.card : ℝ) = 2 * (G.edgeFinset.card : ℝ) + 2 := by
    rw [two_card_edges, two_card_edges]; simp only [dg, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, if_true]; norm_num
  let z : V → ℝ := fun u => (if u = s then 1 else 0) - (if u = t then 1 else 0)
  set n : ℝ := ((Fintype.card V : ℕ) : ℝ) with hn
  have e : lapS G' (2 * (G'.edgeFinset.card : ℝ) / n) = lapS G (2 * (G.edgeFinset.card : ℝ) / n) + (rk z - (2 / n) • 1) := by
    ext u v
    rw [Matrix.add_apply, lapS_apply, lapS_apply, ind, hm, dg]
    simp only [rk, z, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases huv : u = v
    · subst huv
      have : (if u = s then (1 : ℝ) else 0) * (if u = t then 1 else 0) = 0 := by
        by_cases h : u = s <;> by_cases h' : u = t
        · exact absurd (h.symm.trans h') hst
        all_goals simp [h, h', hst, hst.symm]
      have q : ∀ P : Prop, ∀ [Decidable P], (if P then (1 : ℝ) else 0) * (if P then 1 else 0) = if P then 1 else 0 := fun P _ => by split_ifs <;> norm_num
      rw [if_pos rfl, if_pos rfl, if_pos rfl]
      have q1 := q (u = s); have q2 := q (u = t)
      linear_combination (-1 : ℝ) * q1 - q2 + 0 * this
    · rw [if_neg huv, if_neg huv, if_neg huv]
      have q : ∀ w : V, (if u = w then (1 : ℝ) else 0) * (if v = w then 1 else 0) = 0 := fun w => by
        by_cases h : u = w <;> by_cases h' : v = w
        · exact absurd (h.trans h'.symm) huv
        all_goals simp [h, h']
      have q1 := q s; have q2 := q t
      linear_combination (-1 : ℝ) * q1 - q2
  have t1 : tn (rk z - (2 / n) • (1 : Matrix V V ℝ)) ≤ 4 := by
    refine (tn_le (rk_psd z) (Matrix.PosSemidef.one.smul (show (0 : ℝ) ≤ 2 / n by positivity)) rfl).trans (le_of_eq ?_)
    rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, ← hn, div_mul_cancel₀ _ hV.ne']
    have : (rk z).trace = 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, rk, Matrix.of_apply, z]
      have : ∀ u, ((if u = s then (1 : ℝ) else 0) - (if u = t then 1 else 0)) * ((if u = s then 1 else 0) - (if u = t then 1 else 0))
          = (if u = s then 1 else 0) + (if u = t then 1 else 0) := fun u => by
        by_cases h : u = s <;> by_cases h' : u = t
        · exact absurd (h.symm.trans h') hst
        all_goals simp [h, h', hst, hst.symm]
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, if_true]; norm_num
    rw [this]; norm_num
  rw [lapEnergy_eq_tn, lapEnergy_eq_tn, ← hn, e]
  exact (tn_add_le (lapS_herm _ _) ((rk_psd z).isHermitian.sub (smul_one_herm _))).trans (by linarith)

/-- **Adding an edge increases the Laplacian energy by at most 4.** `G ⊔ edge s t` is `G` with the edge `st` added. -/
theorem lapEnergy_add_edge_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {s t : V} (hst : s ≠ t) (hG : ¬ G.Adj s t)
    [DecidableRel (G ⊔ SimpleGraph.edge s t).Adj] : lapEnergy (G ⊔ SimpleGraph.edge s t) ≤ lapEnergy G + 4 := by
  refine lapEnergy_le_of_add_edge G _ hst hG fun u v => ?_
  rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hst
      · exact hst.symm

/-! ### The condition in the second open question -/
/-- **If LE(G) ≥ (8/5) τ(G) holds for every graph, then every graph `H`** with `n` vertices, `m` edges and Laplacian eigenvalues `μ_i`
**satisfies `∑ |μ_i - 9| ≥ (8/5) τ(H) + (19/45) (2m - 9n)`.** -/
theorem condition_nine (h : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      8 / 5 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G)
    (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    8 / 5 * ((Fintype.card W : ℝ) - H.indepNum) + 19 / 45 * (2 * H.edgeFinset.card - 9 * Fintype.card W)
      ≤ ∑ i, |(H.isHermitian_lapMatrix ℝ).eigenvalues i - 9| := by
  rw [tn_shift]
  change _ ≤ tn (lapS H 9)
  rcases isEmpty_or_nonempty W with hW | hW
  · have a : H.indepNum = 0 := by
      obtain ⟨I, hI⟩ := H.exists_isNIndepSet_indepNum
      rw [← hI.card_eq, Finset.card_eq_zero]; exact Finset.eq_empty_of_isEmpty I
    rw [a, two_card_edges]; simpa using tn_nonneg _
  have w0 : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have hm := two_card_edges H
  rcases le_total (9 * Fintype.card W) (2 * H.edgeFinset.card) with hc | hc
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hc
    have he' : 2 * (H.edgeFinset.card : ℝ) = 9 * Fintype.card W + e := by exact_mod_cast he
    have := h _ (copies (Fin 9) H ⊕g copies (Fin e) (⊤ : SimpleGraph (Fin 9)))
    have n : (Fintype.card ((Fin 9 × W) ⊕ (Fin e × Fin 9)) : ℝ) = 9 * Fintype.card W + 9 * e := by simp; ring
    have m : 2 * ((copies (Fin 9) H ⊕g copies (Fin e) (⊤ : SimpleGraph (Fin 9))).edgeFinset.card : ℝ) = 9 * (9 * Fintype.card W + 9 * e) := by
      rw [two_card_edges_sum, two_card_edges_copies, two_card_edges_copies, two_card_edges_top, he']; simp; ring
    have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    rw [lapEnergy_eq_tn, m, n, mul_div_assoc, div_self (by positivity), mul_one, tn_lapS_sum, tn_lapS_copies, tn_lapS_copies,
      tn_lapS_top (by norm_num) (by simp), indepNum_sum, indepNum_copies, indepNum_copies, indepNum_top] at this
    simp only [Fintype.card_fin] at this
    push_cast at this
    rw [he']; linarith
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hc
    have he' : 9 * (Fintype.card W : ℝ) = 2 * (H.edgeFinset.card : ℝ) + e := by exact_mod_cast he
    have := h _ (copies (Fin 27) H ⊕g copies (Fin e) gq24)
    have n : (Fintype.card ((Fin 27 × W) ⊕ (Fin e × Line)) : ℝ) = 27 * Fintype.card W + 27 * e := by simp [card_line]; ring
    have m : 2 * ((copies (Fin 27) H ⊕g copies (Fin e) gq24).edgeFinset.card : ℝ) = 9 * (27 * Fintype.card W + 27 * e) := by
      rw [two_card_edges_sum, two_card_edges_copies, two_card_edges_copies, two_card_edges gq24]
      simp only [gq_deg]; simp [card_line]; linarith
    have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    rw [lapEnergy_eq_tn, m, n, mul_div_assoc, div_self (by positivity), mul_one, tn_lapS_sum, tn_lapS_copies, tn_lapS_copies,
      tn_lapS_regular gq_deg, show ((10 : ℕ) : ℝ) - 9 = 1 by norm_num, gq_tn, indepNum_sum, indepNum_copies, indepNum_copies, gq_alpha] at this
    simp only [Fintype.card_fin] at this
    push_cast at this
    linarith
end LapEnergy
#print axioms LapEnergy.graphQ_signlessEnergy
#print axioms LapEnergy.clebsch_example
#print axioms LapEnergy.C5K2_example
#print axioms LapEnergy.K4K2_example
#print axioms LapEnergy.lapEnergy_add_edge_le
#print axioms LapEnergy.condition_nine
