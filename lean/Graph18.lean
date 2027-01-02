/-
A connected graph with 18 vertices and `LE(G) < 2 τ(G)`.
The numbers in the certificate `gd, gb` come from `generators/gen18.py`.
-/
import EnergyTools

open Matrix Finset

namespace LapEnergy

/-- The graph of the paper on the vertices `0, …, 17`: a `K₆` on `{0,…,5}`; the complete bipartite graph
with parts `{6,…,11}` and `{12,…,17}`; one more edge inside each part, `6-7` and `12-13`; and the
bridge `0-8`. (`SimpleGraph.fromRel r` joins `u ≠ v` if `r u v` or `r v u`.) -/
def graph18 : SimpleGraph (Fin 18) := SimpleGraph.fromRel fun u v =>
  (u < 6 ∧ v < 6) ∨ (6 ≤ u ∧ u < 12 ∧ 12 ≤ v) ∨ (u = 6 ∧ v = 7) ∨ (u = 12 ∧ v = 13) ∨ (u = 0 ∧ v = 8)

instance : DecidableRel graph18.Adj := fun u v => by
  unfold graph18; rw [SimpleGraph.fromRel_adj]; infer_instance

namespace G18

/-- An approximation of the eigenvector of the second smallest eigenvalue. -/
def z : Fin 18 → ℤ := ![7, 9, 9, 9, 9, 9, -5, -5, -3, -5, -5, -5, -4, -4, -4, -4, -4, -4]
def gd : Fin 5 → ℤ := ![1147, 14136, 884241, 10305828855, 40568977080]
def gb : Fin 5 → Fin 18 → ℤ :=
 ![![5171, -843, -843, -843, -843, -843, 215, 215, -5799, 215, 215, 215, 628, 628, 628, 628, 628, 628],
   ![0, 185, 185, 185, 185, 185, -771, -771, -586, -771, -771, -771, 586, 586, 586, 586, 586, 586],
   ![0, 0, 0, 0, 0, 0, 248, -122, 63, 63, 63, 63, -63, -63, -63, -63, -63, -63],
   ![0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]]

/-- `L - 6 + J/3 + (59/6840) z zᵀ` is an explicit sum of squares (common denominator cleared). -/
lemma cert : ∀ u v : Fin 18, 40568977080 * ((if u = v then ((graph18.degree u : ℕ) : ℤ) - 6 else 0)
      - (if graph18.Adj u v then 1 else 0)) + 13522992360 + 349937083 * (z u * z v)
    = ∑ i, gd i * gb i u * gb i v := by decide +kernel

lemma edges : graph18.edgeFinset.card = 54 := by
  have h := graph18.sum_degrees_eq_twice_card_edges
  have h2 : ∑ u, graph18.degree u = 108 := by decide +kernel
  omega

end G18

open G18

lemma graph18_connected : graph18.Connected := by
  have h : ∀ v, graph18.Reachable 0 v := by
    have h0 : ∀ v, graph18.Adj 0 v → graph18.Reachable 0 v := fun v h => h.reachable
    have h1 : ∀ v, ∃ a b, (a = 0 ∨ graph18.Adj 0 a) ∧ (b = a ∨ graph18.Adj a b) ∧
        (v = b ∨ graph18.Adj b v) := by decide +kernel
    have st : ∀ {a b}, graph18.Reachable 0 a → (b = a ∨ graph18.Adj a b) → graph18.Reachable 0 b := by
      rintro a b ha (rfl | h)
      · exact ha
      · exact ha.trans h.reachable
    intro v
    obtain ⟨a, b, ha, hb, hv⟩ := h1 v
    exact st (st (st (SimpleGraph.Reachable.refl 0) ha) hb) hv
  exact ⟨fun u v => (h u).symm.trans (h v)⟩

lemma graph18_indepNum : graph18.indepNum ≤ 6 :=
  indepNum_le_of_cliqueCover graph18
    (![0, 0, 0, 0, 0, 0, 1, 1, 2, 3, 4, 5, 1, 1, 2, 3, 4, 5] : Fin 18 → Fin 6) (by decide +kernel)

/-- **Counterexample.** The graph `graph18` on 18 vertices is connected and `LE(G) < 2 (n - α(G)) = 2 τ(G)`.
Here `lapEnergy G = ∑ |μ_i - 2m/n|` over the eigenvalues `μ_i` of Mathlib's `G.lapMatrix ℝ`, and
`indepNum` is the independence number. -/
theorem graph18_counterexample : graph18.Connected ∧
    lapEnergy graph18 < 2 * ((Fintype.card (Fin 18) : ℝ) - graph18.indepNum) := by
  refine ⟨graph18_connected, ?_⟩
  have hc : 2 * (graph18.edgeFinset.card : ℝ) / Fintype.card (Fin 18) = 6 := by
    rw [edges]; norm_num
  have hR := posSemidef_gram (V := Fin 18) (fun i => (gd i : ℝ) / 40568977080)
    (fun i => div_nonneg (by exact_mod_cast (by decide +kernel : ∀ i, 0 ≤ gd i) i) (by norm_num))
    (fun i u => (gb i u : ℝ))
  have hR' := posSemidef_gram (V := Fin 18) (![1 / 3, 59 / 6840] : Fin 2 → ℝ)
    (fun i => by fin_cases i <;> norm_num) (![fun _ => 1, fun u => (z u : ℝ)])
  have hE := sum_abs_sub_le (graph18.isHermitian_lapMatrix ℝ) 6 hR hR' (by
    ext u v
    have h : (40568977080 * ((if u = v then ((graph18.degree u : ℕ) : ℝ) - 6 else 0)
      - (if graph18.Adj u v then 1 else 0)) + 13522992360 + 349937083 * (z u * z v) : ℝ)
        = ∑ i, (gd i : ℝ) * gb i u * gb i v := by exact_mod_cast cert u v
    have e1 : ∑ i, (gd i : ℝ) / 40568977080 * gb i u * gb i v
        = (∑ i, (gd i : ℝ) * gb i u * gb i v) / 40568977080 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
    simp only [Matrix.sub_apply, Matrix.of_apply, e1, ← h, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.diagonal_apply,
      SimpleGraph.adjMatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring)
  have tr : ∑ i, |(graph18.isHermitian_lapMatrix ℝ).eigenvalues i - 6| ≤ 119 / 5 := by
    refine hE.trans (le_of_eq ?_)
    have t2 : (Matrix.of fun u v : Fin 18 => ∑ i : Fin 2, (![1 / 3, 59 / 6840] : Fin 2 → ℝ) i *
        (![fun _ => 1, fun u => (z u : ℝ)] : Fin 2 → Fin 18 → ℝ) i u *
        (![fun _ => 1, fun u => (z u : ℝ)] : Fin 2 → Fin 18 → ℝ) i v).trace = 119 / 10 := by
      have hz : ∑ u, (z u : ℝ) * z u = 684 := by exact_mod_cast (by decide +kernel : ∑ u, z u * z u = 684)
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_add_distrib, mul_assoc,
        ← Finset.mul_sum, hz]
      norm_num
    have t1 : (Matrix.of fun u v : Fin 18 => ∑ i, (gd i : ℝ) / 40568977080 * gb i u * gb i v).trace
        = 119 / 10 := by
      have hz : ∑ u, ∑ i, (gd i : ℝ) * gb i u * gb i u = 482770827252 := by
        exact_mod_cast (by decide +kernel : ∑ u, ∑ i, gd i * gb i u * gb i u = 482770827252)
      have : ∀ u, ∑ i, (gd i : ℝ) / 40568977080 * gb i u * gb i u
          = (∑ i, (gd i : ℝ) * gb i u * gb i u) / 40568977080 := fun u => by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, this, ← Finset.sum_div, hz]
      norm_num
    rw [t1, t2]; norm_num
  have ha : (graph18.indepNum : ℝ) ≤ 6 := by exact_mod_cast graph18_indepNum
  rw [lapEnergy, hc, Fintype.card_fin]
  push_cast; linarith

end LapEnergy

#print axioms LapEnergy.graph18_counterexample
