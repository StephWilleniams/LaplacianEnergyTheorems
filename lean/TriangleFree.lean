/- Laplacian and signless Laplacian energy of triangle-free graphs against the vertex cover number. -/
import TfMain
import TfACert
import TfBCert
import Union

open Finset Matrix

universe u

namespace LapEnergy
section
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- a graph without triangles, in the form used in the induction -/
lemma no_triangle (h : G.CliqueFree 3) : ∀ u v w, G.Adj u v → G.Adj u w → ¬ G.Adj v w := by
  intro u v w h1 h2 h3
  exact h {u, v, w} (by rw [SimpleGraph.is3Clique_iff]; exact ⟨u, v, w, h1, h2, h3, rfl⟩)

/-- trace norm of `diag p - A` if `tr p = 0` -/
lemma tn_ge_of_cert {S : Tf.Cert} {top : ℕ} (hs : Tf.Good S top) (h : G.CliqueFree 3) (p : V → ℝ) (hp : ∀ c, S.c = some c → ∀ u, (G.degree u : ℝ) - c ≤ p u) (h0 : ∑ u, p u = 0) :
    2 * S.R.ar * ((Fintype.card V : ℝ) - G.indepNum) ≤ tn (diagonal p - G.adjMatrix ℝ) := by
  have hH : (diagonal p - G.adjMatrix ℝ).IsHermitian := by have := (adj_sub_diag_herm G p).neg; rwa [neg_sub] at this
  obtain ⟨M, N, hM, hN, hMN, hX, tM, tN, -⟩ := parts hH 0
  rw [zero_smul, sub_zero] at hX
  obtain ⟨I, hI, H⟩ := Tf.ind hs _ V G p rfl (no_triangle h) hp M N ⟨hM, hN, hMN, hX⟩
  have hα : (I.card : ℝ) ≤ G.indepNum := by exact_mod_cast hI.card_le_indepNum
  have htr : M.trace - N.trace = 0 := by rw [← Matrix.trace_sub, hX, Matrix.trace_sub, Matrix.trace_diagonal, h0]; simp
  have e : tn (diagonal p - G.adjMatrix ℝ) = M.trace + N.trace := by
    rw [tn_eq hH, tM, tN, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simpa using abs_split (hH.eigenvalues i) 0
  rw [h0, mul_zero, add_zero] at H
  obtain ⟨hc, -⟩ := Tf.cst_of_static hs.st
  have a0 : 0 ≤ S.R.ar := by rw [hc.ab]; linarith [hc.b0]
  have := mul_le_mul_of_nonneg_left hα a0
  rw [e]; linarith

lemma lapS_eq (c : ℝ) : lapS G c = diagonal (fun u => (G.degree u : ℝ) - c) - G.adjMatrix ℝ := by
  ext u v; rw [lapS_apply, Matrix.sub_apply, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
lemma sigS_eq (c : ℝ) : -(sigS G c) = diagonal (fun u => c - (G.degree u : ℝ)) - G.adjMatrix ℝ := by
  ext u v; rw [Matrix.neg_apply, sigS_apply, Matrix.sub_apply, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]; split_ifs <;> ring

/-- **LE(G) ≥ (8/5) τ(G) for every triangle-free graph `G`.** `CliqueFree 3` is Mathlib's notion of a graph without triangles. -/
theorem lapEnergy_ge_of_triangleFree (h : G.CliqueFree 3) : 8 / 5 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  have := tn_ge_of_cert Tf.TfB.good h (fun u => (G.degree u : ℝ) - 2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (fun c hc => by simp [Tf.TfB.S] at hc) (sum_shift G)
  rw [← lapS_eq, ← lapEnergy_eq_tn] at this
  have e : 2 * Tf.TfB.S.R.ar = 8 / 5 := by norm_num [Tf.Par.ar, Tf.TfB.S]
  rwa [e] at this

/-- **QE(G) ≥ (8/5) τ(G) for every triangle-free graph `G`**, for the signless Laplacian energy. -/
theorem signlessEnergy_ge_of_triangleFree (h : G.CliqueFree 3) : 8 / 5 * ((Fintype.card V : ℝ) - G.indepNum) ≤ signlessEnergy G := by
  have := tn_ge_of_cert Tf.TfB.good h (fun u => 2 * (G.edgeFinset.card : ℝ) / Fintype.card V - (G.degree u : ℝ)) (fun c hc => by simp [Tf.TfB.S] at hc) (by
    have := sum_shift G
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← this]; exact Finset.sum_congr rfl fun u _ => by ring)
  rw [← sigS_eq, tn_neg (sigS_herm G _), ← signlessEnergy_eq_tn] at this
  have e : 2 * Tf.TfB.S.R.ar = 8 / 5 := by norm_num [Tf.Par.ar, Tf.TfB.S]
  rwa [e] at this

/-- **LE(G) ≥ (12/7) τ(G) for every triangle-free graph `G` of mean degree at most 4.** -/
theorem lapEnergy_ge_of_triangleFree_meanDegree_le_four (h : G.CliqueFree 3) (hc : 2 * (G.edgeFinset.card : ℝ) / Fintype.card V ≤ 4) :
    12 / 7 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  have := tn_ge_of_cert Tf.TfA.good h (fun u => (G.degree u : ℝ) - 2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (fun c hS u => by
    have : c = 4 := by simpa [Tf.TfA.S, eq_comm] using hS
    subst this; push_cast; linarith) (sum_shift G)
  rw [← lapS_eq, ← lapEnergy_eq_tn] at this
  have e : 2 * Tf.TfA.S.R.ar = 12 / 7 := by norm_num [Tf.Par.ar, Tf.TfA.S]
  rwa [e] at this

/-- **The form for planar graphs:** a triangle-free graph with at most `2 |V|` edges. (A planar triangle-free graph with at least 3 vertices has at most `2 |V| - 4` edges by
Euler's formula. Planarity is not defined in Mathlib, so the bound on the number of edges is the hypothesis.) -/
theorem lapEnergy_ge_of_triangleFree_edges_le (h : G.CliqueFree 3) (hm : G.edgeFinset.card ≤ 2 * Fintype.card V) :
    12 / 7 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  refine lapEnergy_ge_of_triangleFree_meanDegree_le_four h (div_le_of_le_mul₀ (by positivity) (by norm_num) ?_)
  have : (G.edgeFinset.card : ℝ) ≤ 2 * Fintype.card V := by exact_mod_cast hm
  linarith
end
end LapEnergy
#print axioms LapEnergy.lapEnergy_ge_of_triangleFree
#print axioms LapEnergy.signlessEnergy_ge_of_triangleFree
#print axioms LapEnergy.lapEnergy_ge_of_triangleFree_meanDegree_le_four
#print axioms LapEnergy.lapEnergy_ge_of_triangleFree_edges_le
