/- More examples from the text: conjectured extremal graphs for maximum degree 3 and 4, the graphs after the limit theorem, and cases of equality. -/
import CycTools
import KumarPragada
import ClassesA

open Matrix Finset Filter Topology Polynomial

namespace LapEnergy

section quintic
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- If the integer matrix `A` satisfies an equation of degree 5 and `|x - s|` is given by a polynomial `q` of degree 4 at its roots, then the trace norm of
`A - s I` can be read off from traces. -/
lemma tn_quintic {H : Matrix V V ℝ} (hH : H.IsHermitian) (A A2 A3 A4 : V → V → ℤ) (hA : ∀ u v, H u v = A u v) (p0 p1 p2 p3 p4 : ℤ)
    (h2 : ∀ u v, ∑ w, A u w * A w v = A2 u v) (h3 : ∀ u v, ∑ w, A2 u w * A w v = A3 u v) (h4 : ∀ u v, ∑ w, A3 u w * A w v = A4 u v)
    (h5 : ∀ u v, ∑ w, A4 u w * A w v = p4 * A4 u v + p3 * A3 u v + p2 * A2 u v + p1 * A u v + if u = v then p0 else 0)
    (s q0 q1 q2 q3 q4 : ℝ) (hq : ∀ x : ℝ, x ^ 5 = p4 * x ^ 4 + p3 * x ^ 3 + p2 * x ^ 2 + p1 * x + p0 → |x - s| = q0 + q1 * x + q2 * x ^ 2 + q3 * x ^ 3 + q4 * x ^ 4) :
    tn (H - s • 1) = q0 * Fintype.card V + q1 * ((∑ u, A u u : ℤ) : ℝ) + q2 * ((∑ u, A2 u u : ℤ) : ℝ) + q3 * ((∑ u, A3 u u : ℤ) : ℝ) + q4 * ((∑ u, A4 u u : ℤ) : ℝ) := by
  have step : ∀ (k : ℕ) (B C : V → V → ℤ), (∀ u v, (H ^ k) u v = B u v) → (∀ u v, ∑ w, B u w * A w v = C u v) → ∀ u v, (H ^ (k + 1)) u v = C u v := by
    intro k B C hB hC u v
    rw [pow_succ, Matrix.mul_apply, ← hC]; push_cast; exact Finset.sum_congr rfl fun w _ => by rw [hB, hA]
  have e1 : ∀ u v, (H ^ 1) u v = A u v := fun u v => by rw [pow_one, hA]
  have e2 := step 1 A A2 e1 h2
  have e3 := step 2 A2 A3 e2 h3
  have e4 := step 3 A3 A4 e3 h4
  have e5 : H ^ 5 = (p4 : ℝ) • H ^ 4 + (p3 : ℝ) • H ^ 3 + (p2 : ℝ) • H ^ 2 + (p1 : ℝ) • H + (p0 : ℝ) • 1 := by
    ext u v
    rw [step 4 A4 (fun u v => ∑ w, A4 u w * A w v) e4 (fun _ _ => rfl), h5]
    simp only [Matrix.add_apply, Matrix.smul_apply, e2, e3, e4, hA, smul_eq_mul, Matrix.one_apply]
    push_cast; split_ifs <;> simp
  have := tn_of_poly hH (p := X ^ 5 - (C (p4 : ℝ) * X ^ 4 + C (p3 : ℝ) * X ^ 3 + C (p2 : ℝ) * X ^ 2 + C (p1 : ℝ) * X + C (p0 : ℝ)))
    (q := C q0 + C q1 * X + C q2 * X ^ 2 + C q3 * X ^ 3 + C q4 * X ^ 4) (by
      simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
      rw [e5]; abel) s (fun x hx => by
        simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx ⊢
        exact hq x (by linarith))
  rw [this]
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_one, smul_eq_mul]
  simp only [Matrix.trace, Matrix.diag_apply, hA, e2, e3, e4]; push_cast; ring
end quintic

/-! ### Maximum degree 4: four triangles and the circulant graph `C₁₂(2,3)` -/
/-- the circulant graph on `0, …, 11`: `u ~ v` if `v - u` is `±2` or `±3` modulo 12 -/
def circ12 : SimpleGraph (Fin 12) where
  Adj u v := v - u = 2 ∨ v - u = 10 ∨ v - u = 3 ∨ v - u = 9
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩
instance : DecidableRel circ12.Adj := fun u v => by unfold circ12; infer_instance
namespace C12
def tab (l : List ℤ) (u v : Fin 12) : ℤ := l.getD (v - u).val 0
def A := tab [0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0]
def A2 := tab [4, 2, 0, 0, 1, 2, 2, 2, 1, 0, 0, 2]
def A3 := tab [0, 3, 9, 10, 6, 3, 2, 3, 6, 10, 9, 3]
def A4 := tab [38, 28, 12, 8, 17, 28, 32, 28, 17, 8, 12, 28]
lemma hA : ∀ u v, A u v = if circ12.Adj u v then 1 else 0 := by decide +kernel
lemma h2 : ∀ u v, ∑ w, A u w * A w v = A2 u v := by decide +kernel
lemma h3 : ∀ u v, ∑ w, A2 u w * A w v = A3 u v := by decide +kernel
lemma h4 : ∀ u v, ∑ w, A3 u w * A w v = A4 u v := by decide +kernel
lemma h5 : ∀ u v, ∑ w, A4 u w * A w v = 0 * A4 u v + 15 * A3 u v + 10 * A2 u v + (-24) * A u v + if u = v then 0 else 0 := by decide +kernel
lemma tr : ∑ u, A u u = 0 ∧ ∑ u, A2 u u = 48 ∧ ∑ u, A3 u u = 0 ∧ ∑ u, A4 u u = 456 := by decide +kernel
lemma deg : ∀ u, circ12.degree u = 4 := by decide +kernel
lemma alpha : circ12.indepNum = 4 := by
  apply le_antisymm
  · obtain ⟨I, hI⟩ := circ12.exists_isNIndepSet_indepNum
    rw [← hI.card_eq]
    exact noBig_sound circ12 (fun x y => decide (circ12.Adj x y)) (fun _ _ h => by simpa using h) 12 4 (List.finRange 12) (by decide +kernel) I hI.isIndepSet
      fun x _ => List.mem_finRange x
  · have h : circ12.IsIndepSet (({0, 1, 6, 7} : Finset (Fin 12)) : Set (Fin 12)) := by
      have : ∀ u ∈ ({0, 1, 6, 7} : Finset (Fin 12)), ∀ v ∈ ({0, 1, 6, 7} : Finset (Fin 12)), ¬ circ12.Adj u v := by decide +kernel
      exact fun u hu v hv _ => this u hu v hv
    exact h.card_le_indepNum
/-- the adjacency eigenvalues are 4, 1, 0, -2, -3 -/
lemma tn1 : tn (circ12.adjMatrix ℝ - (1 : ℝ) • 1) = 18 := by
  rw [tn_quintic (adj_herm circ12) A A2 A3 A4 (fun u v => by rw [hA, SimpleGraph.adjMatrix_apply]; push_cast; rfl) 0 (-24) 10 15 0 h2 h3 h4 h5 1 1 (-(15 / 14)) (1 / 84) (1 / 21) (1 / 84)
    (fun x hx => by
      push_cast at hx
      have : (x - 4) * ((x - 1) * (x * ((x + 2) * (x + 3)))) = 0 := by linear_combination hx
      rcases mul_eq_zero.1 this with h | h
      · rw [show x = 4 by linarith]; norm_num
      rcases mul_eq_zero.1 h with h | h
      · rw [show x = 1 by linarith]; norm_num
      rcases mul_eq_zero.1 h with h | h
      · rw [h]; norm_num
      rcases mul_eq_zero.1 h with h | h
      · rw [show x = -2 by linarith]; norm_num
      · rw [show x = -3 by linarith]; norm_num), tr.1, tr.2.1, tr.2.2.1, tr.2.2.2]
  norm_num
end C12

abbrev graphK3C12 : SimpleGraph ((Fin 4 × Fin 3) ⊕ Fin 12) := copies (Fin 4) ⊤ ⊕g circ12

/-- **LE = 30 and τ = 16, so LE = (15/8) τ, with maximum degree 4**, for the disjoint union of four triangles and the circulant graph `C₁₂(2,3)`. -/
theorem K3C12_example : (∀ v, graphK3C12.degree v ≤ 4) ∧ (∃ v, graphK3C12.degree v = 4) ∧ lapEnergy graphK3C12 = 30 ∧
    (Fintype.card ((Fin 4 × Fin 3) ⊕ Fin 12) : ℝ) - graphK3C12.indepNum = 16 := by
  have n : (Fintype.card ((Fin 4 × Fin 3) ⊕ Fin 12) : ℝ) = 24 := by simp
  have a : graphK3C12.indepNum = 8 := by rw [indepNum_sum, indepNum_copies, C12.alpha, indepNum_top]; simp
  have m : 2 * (graphK3C12.edgeFinset.card : ℝ) / Fintype.card ((Fin 4 × Fin 3) ⊕ Fin 12) = 3 := by
    rw [two_card_edges_sum, two_card_edges_copies, two_card_edges_top, two_card_edges, n]
    simp only [C12.deg]; simp; norm_num
  refine ⟨?_, ⟨.inr 0, by rw [sum_degree_inr, C12.deg]⟩, ?_, by rw [n, a]; norm_num⟩
  · rintro (⟨i, v⟩ | v)
    · rw [sum_degree_inl, copies_degree]; simp
    · rw [sum_degree_inr, C12.deg]
  rw [lapEnergy_eq_tn, m, tn_lapS_sum, tn_lapS_copies, tn_lapS_regular C12.deg, show ((4 : ℕ) : ℝ) - 3 = 1 by norm_num, C12.tn1,
    tn_lapS_top (by norm_num) (by simp)]
  simp; norm_num

/-! ### Maximum degree 3: triangles and the Wagner graph -/
/-- the Wagner graph (Möbius ladder on 8 vertices): `u ~ v` if `v - u` is `±1` or `4` modulo 8 -/
def wagner : SimpleGraph (Fin 8) where
  Adj u v := v - u = 1 ∨ v - u = 7 ∨ v - u = 4
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩
instance : DecidableRel wagner.Adj := fun u v => by unfold wagner; infer_instance
namespace Wa
def tab (l : List ℤ) (u v : Fin 8) : ℤ := l.getD (v - u).val 0
def A := tab [0, 1, 0, 0, 1, 0, 0, 1]
def A2 := tab [3, 0, 1, 2, 0, 2, 1, 0]
def A3 := tab [0, 6, 3, 1, 7, 1, 3, 6]
def A4 := tab [19, 4, 10, 16, 2, 16, 10, 4]
lemma hA : ∀ u v, A u v = if wagner.Adj u v then 1 else 0 := by decide +kernel
lemma h2 : ∀ u v, ∑ w, A u w * A w v = A2 u v := by decide +kernel
lemma h3 : ∀ u v, ∑ w, A2 u w * A w v = A3 u v := by decide +kernel
lemma h4 : ∀ u v, ∑ w, A3 u w * A w v = A4 u v := by decide +kernel
lemma h5 : ∀ u v, ∑ w, A4 u w * A w v = 1 * A4 u v + 8 * A3 u v + (-4) * A2 u v + (-7) * A u v + if u = v then 3 else 0 := by decide +kernel
lemma tr : ∑ u, A u u = 0 ∧ ∑ u, A2 u u = 24 ∧ ∑ u, A3 u u = 0 ∧ ∑ u, A4 u u = 152 := by decide +kernel
lemma deg : ∀ u, wagner.degree u = 3 := by decide +kernel
lemma alpha : wagner.indepNum ≤ 3 := by
  obtain ⟨I, hI⟩ := wagner.exists_isNIndepSet_indepNum
  rw [← hI.card_eq]
  exact noBig_sound wagner (fun x y => decide (wagner.Adj x y)) (fun _ _ h => by simpa using h) 8 3 (List.finRange 8) (by decide +kernel) I hI.isIndepSet
    fun x _ => List.mem_finRange x
/-- the adjacency eigenvalues are 3, 1, -1 and `-1 ± √2` -/
lemma tnW {d : ℝ} (h1 : √2 - 1 ≤ d) (h2' : d ≤ 1) : tn (wagner.adjMatrix ℝ - d • 1) = 10 + 2 * d := by
  have r2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have r0 : 0 ≤ √2 := Real.sqrt_nonneg _
  rw [tn_quintic (adj_herm wagner) A A2 A3 A4 (fun u v => by rw [hA, SimpleGraph.adjMatrix_apply]; push_cast; rfl) 3 (-7) (-4) 8 1 h2 h3 h4 h5 d
    ((97 * d - 39) / 56) (-(3 * (9 * d + 1) / 28)) (-((55 * d - 53) / 28)) (-((d - 3) / 28)) ((13 * d - 11) / 56)
    (fun x hx => by
      push_cast at hx
      have : (x - 3) * ((x - 1) * ((x + 1) * ((x - (√2 - 1)) * (x - (-√2 - 1))))) = 0 := by linear_combination hx - (x - 3) * (x - 1) * (x + 1) * r2
      rcases mul_eq_zero.1 this with h | h
      · rw [show x = 3 by linarith, abs_of_nonneg (by linarith)]; ring
      rcases mul_eq_zero.1 h with h | h
      · rw [show x = 1 by linarith, abs_of_nonneg (by linarith)]; ring
      rcases mul_eq_zero.1 h with h | h
      · rw [show x = -1 by linarith, abs_of_nonpos (by linarith)]; ring
      have q : x ^ 2 = 1 - 2 * x := by linear_combination h + r2
      have hx0 : x ≤ d := by rcases mul_eq_zero.1 h with h | h <;> linarith
      have q3 : x ^ 3 = 5 * x - 2 := by linear_combination (x - 2) * q
      have q4 : x ^ 4 = 5 - 12 * x := by linear_combination (x ^ 2 - 2 * x + 5) * q
      rw [abs_of_nonpos (by linarith), q, q3, q4]; ring), tr.1, tr.2.1, tr.2.2.1, tr.2.2.2, Fintype.card_fin]
  push_cast; ring
end Wa

/-- the union of `x` triangles and `y` copies of the Wagner graph -/
abbrev graphK3W (x y : ℕ) : SimpleGraph ((Fin x × Fin 3) ⊕ (Fin y × Fin 8)) := copies (Fin x) ⊤ ⊕g copies (Fin y) wagner

/-- with `D = 3x + 8y` and `3 - 3x/D` the mean degree, if `√2 - 1 ≤ 3x/D` -/
lemma K3W_energy {x y : ℕ} (hx : 0 < x) (hd : √2 - 1 ≤ 3 * x / (3 * x + 8 * y : ℝ)) :
    lapEnergy (graphK3W x y) = x * (3 + 3 * x / (3 * x + 8 * y : ℝ)) + y * (10 + 2 * (3 * x / (3 * x + 8 * y : ℝ))) := by
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hy' : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  have P : (0 : ℝ) < 3 * x + 8 * y := by linarith
  have d1 : 3 * x / (3 * x + 8 * y : ℝ) ≤ 1 := by rw [div_le_one P]; linarith
  have d0 : 0 ≤ 3 * x / (3 * x + 8 * y : ℝ) := by positivity
  have m : 2 * ((graphK3W x y).edgeFinset.card : ℝ) / Fintype.card ((Fin x × Fin 3) ⊕ (Fin y × Fin 8)) = 3 - 3 * x / (3 * x + 8 * y : ℝ) := by
    rw [two_card_edges_sum, two_card_edges_copies, two_card_edges_copies, two_card_edges_top, two_card_edges]
    have n : (Fintype.card ((Fin x × Fin 3) ⊕ (Fin y × Fin 8)) : ℝ) = 3 * x + 8 * y := by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    rw [n]
    simp only [Wa.deg, Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; push_cast
    field_simp; ring
  rw [lapEnergy_eq_tn, m]
  generalize 3 * x / (3 * x + 8 * y : ℝ) = d at *
  rw [tn_lapS_sum, tn_lapS_copies, tn_lapS_copies, tn_lapS_regular Wa.deg, show ((3 : ℕ) : ℝ) - (3 - d) = d by push_cast; ring, Wa.tnW hd d1, tn_lapS_top (by linarith) (by simp; linarith)]
  simp only [Fintype.card_fin]; push_cast; ring

/-- **The constant `16√15 - 60 ≈ 1.9677` for maximum degree 3 is approached** by disjoint unions of triangles and Wagner graphs: for every `ε > 0` there is a
graph of maximum degree 3 with `LE(G) < (16√15 - 60 + ε) τ(G)`. -/
theorem maxDegree_three_limit (ε : ℝ) (hε : 0 < ε) : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    (∀ v, G.degree v ≤ 3) ∧ (∃ v, G.degree v = 3) ∧ lapEnergy G < (16 * √15 - 60 + ε) * ((Fintype.card V : ℝ) - G.indepNum) := by
  have s : √15 * √15 = 15 := Real.mul_self_sqrt (by norm_num)
  have r0 : 0 ≤ √15 := Real.sqrt_nonneg _
  have l : (3.87 : ℝ) < √15 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have uu : √15 < (3.88 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have s2 : √2 < (1.42 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  let h : ℝ → ℝ := fun u => (3 + 3 / (3 + 8 * u) + u * (10 + 2 * (3 / (3 + 8 * u)))) / (2 + 5 * u)
  let ρ : ℝ := √15 / 10
  have hρ : h ρ = 16 * √15 - 60 := by
    simp only [h, ρ]
    have a : 3 + 8 * (√15 / 10) ≠ 0 := by positivity
    have b : 2 + 5 * (√15 / 10) ≠ 0 := by positivity
    rw [div_eq_iff b]
    field_simp
    linear_combination (-(640 * √15) - 2480 : ℝ) * s
  have hcont : ContinuousAt h ρ := by
    have a : 3 + 8 * ρ ≠ 0 := by simp only [ρ]; positivity
    have b : 2 + 5 * ρ ≠ 0 := by simp only [ρ]; positivity
    simp only [h]
    have c1 : ContinuousAt (fun u : ℝ => 3 / (3 + 8 * u)) ρ := continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) a
    exact ((continuousAt_const.add c1).add (continuousAt_id.mul (continuousAt_const.add (continuousAt_const.mul c1)))).div (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) b
  have ev := hcont.eventually (gt_mem_nhds (show h ρ < 16 * √15 - 60 + ε by rw [hρ]; linarith))
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 ev
  have ρ1 : 0 < ρ := by simp only [ρ]; positivity
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 (ρ - δ) < ρ from max_lt ρ1 (by linarith))
  have q1 : (0 : ℝ) < q := (le_max_left _ _).trans_lt hq1
  have hlt := hδ (y := (q : ℝ)) (by rw [Real.dist_eq, abs_lt]; have := (le_max_right _ _).trans_lt hq1; constructor <;> linarith)
  have q0 : 0 < q := by exact_mod_cast q1
  obtain ⟨x, hx⟩ : ∃ x : ℕ, x = q.den := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℕ, y = q.num.toNat := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; exact q.den_pos
  have x0' : (0 : ℝ) < x := by exact_mod_cast x0
  have hqy : (y : ℝ) = q * x := by
    have h1 : ((q.num.toNat : ℤ)) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 q0.le)
    have h2 : (q : ℝ) = (q.num : ℝ) / q.den := by exact_mod_cast (Rat.num_div_den q).symm
    have h3 : (y : ℝ) = q.num := by rw [hy]; exact_mod_cast h1
    rw [h3, h2, hx]; have : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
    field_simp
  have y0 : 0 < y := by
    have : (0 : ℝ) < y := by rw [hqy]; positivity
    exact_mod_cast this
  refine ⟨_, inferInstance, inferInstance, graphK3W x y, inferInstance, ?_, ⟨.inr (⟨0, y0⟩, 0), ?_⟩, ?_⟩
  · rintro (⟨i, v⟩ | ⟨i, v⟩)
    · rw [sum_degree_inl, copies_degree]; simp
    · rw [sum_degree_inr, copies_degree, Wa.deg]
  · rw [sum_degree_inr, copies_degree, Wa.deg]
  · have e : 3 * (x : ℝ) / (3 * x + 8 * y) = 3 / (3 + 8 * q) := by
      rw [hqy, show 3 * (x : ℝ) + 8 * (q * x) = (3 + 8 * q) * x by ring, mul_div_mul_right _ _ x0'.ne']
    have hq3 : (0 : ℝ) < 3 + 8 * q := by linarith
    have hc : √2 - 1 ≤ 3 * (x : ℝ) / (3 * x + 8 * y) := by
      rw [e, le_div_iff₀ hq3]
      have : (q : ℝ) < 0.388 := by simp only [ρ] at hq2; linarith
      nlinarith
    rw [K3W_energy x0 hc, e]
    have a : ((graphK3W x y).indepNum : ℝ) ≤ x + 3 * y := by
      have : (graphK3W x y).indepNum ≤ x + 3 * y := by
        rw [indepNum_sum, indepNum_copies, indepNum_copies, indepNum_top]
        have := Nat.mul_le_mul_left y Wa.alpha
        simp only [Fintype.card_fin]; omega
      exact_mod_cast this
    have n : (Fintype.card ((Fin x × Fin 3) ⊕ (Fin y × Fin 8)) : ℝ) = 3 * x + 8 * y := by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    have L0 : 0 < 16 * √15 - 60 + ε := by linarith
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (show x * (2 + 5 * (q : ℝ)) ≤ (Fintype.card ((Fin x × Fin 3) ⊕ (Fin y × Fin 8)) : ℝ) - (graphK3W x y).indepNum by
      rw [n]; linarith) L0.le)
    simp only [h] at hlt
    rw [div_lt_iff₀ (show (0 : ℝ) < 2 + 5 * q by linarith)] at hlt
    have := mul_lt_mul_of_pos_left hlt x0'
    refine lt_of_eq_of_lt ?_ (this.trans_eq (by ring))
    rw [hqy]; ring

/-! ### The graphs after the limit theorem -/
/-- `K_{2k,2k}` with a perfect matching added inside each side; a vertex is (side, pair, end) -/
def graphH (k : ℕ) : SimpleGraph (Bool × Fin k × Bool) where
  Adj u v := u.1 ≠ v.1 ∨ (u.2.1 = v.2.1 ∧ u.2.2 ≠ v.2.2)
  symm := ⟨fun u v h => h.imp Ne.symm fun h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h => h.elim (fun h => h rfl) fun h => h.2 rfl⟩
instance (k : ℕ) : DecidableRel (graphH k).Adj := fun u v => by unfold graphH; infer_instance
namespace HH
variable {k : ℕ}
lemma card : (Fintype.card (Bool × Fin k × Bool) : ℝ) = 4 * k := by simp; ring
lemma deg (u) : (graphH k).degree u = 2 * k + 1 := by
  obtain ⟨σ, j, e⟩ := u
  have : ((graphH k).degree (σ, j, e) : ℝ) = 2 * k + 1 := by
    rw [LS.deg_eq]
    have a : ∀ σ' j' e', (graphH k).Adj (σ, j, e) (σ', j', e') ↔ (σ ≠ σ' ∨ (j = j' ∧ e ≠ e')) := fun _ _ _ => Iff.rfl
    simp only [Fintype.sum_prod_type, a, Fintype.sum_bool]
    cases σ <;> cases e <;> simp [Finset.sum_add_distrib] <;> ring
  exact_mod_cast this
/-- the eigenvalues of `I - A` are `-2k`, `2k`, `0` and (`2k` times) `2` -/
lemma tnH (hk : 0 < k) : tn ((graphH k).adjMatrix ℝ - (1 : ℝ) • 1) = 8 * k := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hH : ((graphH k).adjMatrix ℝ - (1 : ℝ) • 1).IsHermitian := (adj_herm _).sub (smul_one_herm _)
  apply le_antisymm
  · -- a difference of two positive semidefinite matrices
    have P1 := psd_key (V := Bool × Fin k × Bool) (fun _ => ()) (fun _ => (1 : ℝ))
    have P2 := psd_key (V := Bool × Fin k × Bool) (fun u => (u.1, u.2.1)) (fun u => LS.sg u.2.2)
    have P3 := psd_key (V := Bool × Fin k × Bool) (fun _ => ()) (fun u => LS.sg u.1)
    refine (tn_le (P1.smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)) (P2.add (P3.smul (show (0 : ℝ) ≤ 1 / 2 by norm_num))) ?_).trans (le_of_eq ?_)
    · ext ⟨σ, j, e⟩ ⟨σ', j', e'⟩
      have a : (graphH k).Adj (σ, j, e) (σ', j', e') ↔ (σ ≠ σ' ∨ (j = j' ∧ e ≠ e')) := Iff.rfl
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, SimpleGraph.adjMatrix_apply, a, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
      by_cases hj : j = j'
      · cases σ <;> cases σ' <;> cases e <;> cases e' <;> simp [hj, LS.sg] <;> norm_num
      · cases σ <;> cases σ' <;> cases e <;> cases e' <;> simp [hj, LS.sg] <;> norm_num
    · have h : ∀ b, LS.sg b * LS.sg b = 1 := by intro b; cases b <;> simp [LS.sg]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, if_true, h, smul_eq_mul]
      simp; ring
  · -- the reflection in the all-one vector
    set J : Matrix (Bool × Fin k × Bool) (Bool × Fin k × Bool) ℝ := Matrix.of fun _ _ => (1 : ℝ) with hJ
    have JJ : J * J = (4 * k : ℝ) • J := by
      ext a b; rw [Matrix.mul_apply]; simp only [hJ, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rw [card]
    have hJh : J.IsHermitian := by ext a b; simp [hJ]
    have hS : ((1 / (2 * k) : ℝ) • J - 1).IsHermitian := (by
      have := hJh.sub (Matrix.isHermitian_one (n := Bool × Fin k × Bool) (α := ℝ))
      ext a b; simp [hJ, Matrix.one_apply, eq_comm])
    have S2 : ((1 / (2 * k) : ℝ) • J - 1) * ((1 / (2 * k) : ℝ) • J - 1) = ((1 : ℝ) ^ 2) • 1 := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, JJ, Matrix.mul_one, Matrix.one_mul, smul_smul, smul_smul]
      have : (1 / (2 * k) : ℝ) * (1 / (2 * k)) * (4 * k) = 1 / (2 * k) + 1 / (2 * k) := by field_simp; norm_num
      rw [this, add_smul, one_pow, one_smul]; abel
    have := tn_refl hH hS one_pos S2
    rw [one_mul] at this
    refine le_trans (le_of_eq ?_) this
    have t1 : (((graphH k).adjMatrix ℝ - (1 : ℝ) • 1) * J).trace = 8 * k ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hJ, Matrix.of_apply, mul_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib]
      have e : ∀ u, ∑ v, (graphH k).adjMatrix ℝ u v = 2 * k + 1 := fun u => by
        simp only [SimpleGraph.adjMatrix_apply]; rw [← LS.deg_eq, deg]; push_cast; ring
      have e' : ∑ u : Bool × Fin k × Bool, ∑ v, (1 : ℝ) * (1 : Matrix (Bool × Fin k × Bool) (Bool × Fin k × Bool) ℝ) u v = 4 * k := by
        rw [← card]; simp [Matrix.one_apply]
      simp only [one_mul] at e' ⊢
      rw [e', Finset.sum_congr rfl fun u _ => e u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card]; ring
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, t1, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, card]
    simp only [SimpleGraph.trace_adjMatrix, smul_eq_mul]
    field_simp; ring
lemma alpha : (graphH k).indepNum = k := by
  apply le_antisymm
  · refine indepNum_le_of_cliqueCover (graphH k) (fun u => u.2.1) ?_
    rintro ⟨σ, j, e⟩ ⟨σ', j', e'⟩ hne (rfl : j = j')
    by_cases hσ : σ = σ'
    · subst hσ; exact Or.inr ⟨rfl, fun he => hne (by simp only at he; rw [he])⟩
    · exact Or.inl hσ
  · have h : (graphH k).IsIndepSet ((univ.image fun j : Fin k => (true, j, true) : Finset (Bool × Fin k × Bool)) : Set (Bool × Fin k × Bool)) := by
      intro u hu v hv _ hadj
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
      obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
      rcases hadj with h | h
      · exact h rfl
      · exact h.2 rfl
    have := h.card_le_indepNum
    rwa [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_univ, Fintype.card_fin] at this
end HH

/-- **The graphs after the limit theorem.** Let `s = 2k ≥ 2`, and let `H` be `K_{s,s}` with a perfect matching added inside each side. The disjoint union of `H` and
two copies of `K_s` has mean degree `s`, `LE = 6s` and `τ = (7/2) s - 2`. -/
theorem H2Ks_example {k : ℕ} (hk : 0 < k) :
    let G : SimpleGraph ((Bool × Fin k × Bool) ⊕ (Fin 2 × Fin (2 * k))) := graphH k ⊕g copies (Fin 2) ⊤
    2 * (G.edgeFinset.card : ℝ) / Fintype.card ((Bool × Fin k × Bool) ⊕ (Fin 2 × Fin (2 * k))) = 2 * k ∧ lapEnergy G = 6 * (2 * k) ∧
    (Fintype.card ((Bool × Fin k × Bool) ⊕ (Fin 2 × Fin (2 * k))) : ℝ) - G.indepNum = 7 / 2 * (2 * k) - 2 := by
  intro G
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  haveI : Nonempty (Fin (2 * k)) := ⟨⟨0, by omega⟩⟩
  have n : (Fintype.card ((Bool × Fin k × Bool) ⊕ (Fin 2 × Fin (2 * k))) : ℝ) = 8 * k := by
    rw [Fintype.card_sum]; push_cast [HH.card]; simp; ring
  have a : G.indepNum = k + 2 := by show (graphH k ⊕g copies (Fin 2) ⊤).indepNum = _; rw [indepNum_sum, indepNum_copies, HH.alpha, indepNum_top]; simp
  have m : 2 * (G.edgeFinset.card : ℝ) / Fintype.card ((Bool × Fin k × Bool) ⊕ (Fin 2 × Fin (2 * k))) = 2 * k := by
    show 2 * ((graphH k ⊕g copies (Fin 2) ⊤).edgeFinset.card : ℝ) / _ = _
    rw [two_card_edges_sum, two_card_edges_copies, two_card_edges_top, two_card_edges, n]
    simp only [HH.deg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [HH.card]; simp only [Fintype.card_fin]; push_cast; field_simp; ring
  refine ⟨m, ?_, by rw [n, a]; push_cast; ring⟩
  rw [lapEnergy_eq_tn, m]
  show tn (lapS (graphH k ⊕g copies (Fin 2) ⊤) _) = _
  rw [tn_lapS_sum, tn_lapS_copies, tn_lapS_regular HH.deg, show ((2 * k + 1 : ℕ) : ℝ) - 2 * k = 1 by push_cast; ring, HH.tnH hk,
    tn_lapS_top (by positivity) (by simp)]
  simp only [Fintype.card_fin]; push_cast; ring

/-! ### Cases of equality for the graph of the 27 lines and for `K₂` -/
open G54
/-- for the collinearity graph of GQ(2,4): `∑ max(λ_i - 1, 0) = 9` and `∑ max(1 - λ_i, 0) = 36` -/
lemma gq_parts : ∑ i, max ((adj_herm gq24).eigenvalues i - 1) 0 = 9 ∧ ∑ i, max (1 - (adj_herm gq24).eigenvalues i) 0 = 36 := by
  have h1 : ∑ i, |(adj_herm gq24).eigenvalues i - 1| = 45 := by rw [tn_shift, gq_tn]
  have h2 : ∑ i, ((adj_herm gq24).eigenvalues i - 1) = -27 := by
    have := (adj_herm gq24).trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id, SimpleGraph.trace_adjMatrix] at this
    rw [Finset.sum_sub_distrib, ← this]; simp [card_line]
  have e1 : ∀ x : ℝ, max (x - 1) 0 = (|x - 1| + (x - 1)) / 2 := fun x => by
    rcases le_total 0 (x - 1) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h, abs_of_nonpos h]; ring
  have e2 : ∀ x : ℝ, max (1 - x) 0 = (|x - 1| - (x - 1)) / 2 := fun x => by
    rcases le_total 0 (x - 1) with h | h
    · rw [max_eq_right (by linarith), abs_of_nonneg h]; ring
    · rw [max_eq_left (by linarith), abs_of_nonpos h]; ring
  simp only [e1, e2, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1 h2 ⊢
  rw [h1, h2]; norm_num

/-- **Equality in `regular_cubic`** for the collinearity graph of GQ(2,4), which is regular of degree 10 on 27 vertices, with `δ = 1`: here `s = 1/3`, and both sides are `20/9`. -/
theorem regular_cubic_eq : ∃ s : ℝ, s = 1 / Fintype.card Line * ∑ i, max ((adj_herm gq24).eigenvalues i - 1) 0 ∧ s ≤ 1 / 2 ∧ gq24.IsRegularOfDegree 10 ∧
    ((10 : ℕ) : ℝ) * (1 - s) * (1 - 2 * s) = 1 * (1 + s) * (1 + 2 * s) := by
  refine ⟨1 / 3, ?_, by norm_num, gq_deg, by norm_num⟩
  rw [gq_parts.1, card_line]; norm_num

/-- **Equality in Question 3 for GQ(2,4) with `P = I`:** `∑ max(ν_i, 0) = (6/5) τ + (4/5) tr P - (2/5) n` for the eigenvalues `ν_i` of `I - A`; both sides are 36. -/
theorem question3_eq_gq (hH : (1 - gq24.adjMatrix ℝ).IsHermitian) :
    ∑ i, max (hH.eigenvalues i) 0 = 6 / 5 * ((Fintype.card Line : ℝ) - gq24.indepNum) + 4 / 5 * (1 : Matrix Line Line ℝ).trace - 2 / 5 * Fintype.card Line ∧
    ∑ i, max (hH.eigenvalues i) 0 = 36 := by
  have t : ∑ i, |hH.eigenvalues i| = 45 := by
    rw [← tn_eq hH, ← tn_neg hH, neg_sub, ← gq_tn, one_smul]
  have tr : ∑ i, hH.eigenvalues i = 27 := by
    have := hH.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at this
    rw [← this, Matrix.trace_sub, SimpleGraph.trace_adjMatrix, Matrix.trace_one, card_line]; norm_num
  have e1 : ∀ x : ℝ, max x 0 = (|x| + x) / 2 := fun x => by
    rcases le_total 0 x with h | h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h, abs_of_nonpos h]; ring
  have : ∑ i, max (hH.eigenvalues i) 0 = 36 := by
    simp only [e1, ← Finset.sum_div, Finset.sum_add_distrib]; rw [t, tr]; norm_num
  exact ⟨by rw [this, Matrix.trace_one, gq_alpha, card_line]; norm_num, this⟩

/-- **Equality in Question 3 for `K₂` with `P = I`**; both sides are 2. -/
theorem question3_eq_K2 (hH : (1 - (⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ).IsHermitian) :
    ∑ i, max (hH.eigenvalues i) 0 = 6 / 5 * ((Fintype.card (Fin 2) : ℝ) - (⊤ : SimpleGraph (Fin 2)).indepNum) + 4 / 5 * (1 : Matrix (Fin 2) (Fin 2) ℝ).trace - 2 / 5 * Fintype.card (Fin 2) ∧
    ∑ i, max (hH.eigenvalues i) 0 = 2 := by
  have L : 1 - (⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ = (⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ := by
    ext a b; by_cases hab : a = b <;> simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hab]
  have P : (1 - (⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ).PosSemidef := L ▸ (⊤ : SimpleGraph (Fin 2)).posSemidef_lapMatrix ℝ
  have : ∑ i, max (hH.eigenvalues i) 0 = 2 := by
    have := hH.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at this
    rw [Finset.sum_congr rfl fun i _ => max_eq_left (P.eigenvalues_nonneg i), ← this, Matrix.trace_sub, SimpleGraph.trace_adjMatrix, Matrix.trace_one]; simp
  exact ⟨by rw [this, Matrix.trace_one, indepNum_top]; norm_num, this⟩

/-- **The constant 2 is best possible for split graphs:** the complete graph `K_n` is a split graph with `LE = 2(n-1) = 2 τ`. -/
theorem split_best (n : ℕ) (hn : 0 < n) : IsSplitGraph (⊤ : SimpleGraph (Fin n)) ∧
    lapEnergy (⊤ : SimpleGraph (Fin n)) = 2 * ((Fintype.card (Fin n) : ℝ) - (⊤ : SimpleGraph (Fin n)).indepNum) ∧
    (Fintype.card (Fin n) : ℝ) - (⊤ : SimpleGraph (Fin n)).indepNum = n - 1 := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have t : (Fintype.card (Fin n) : ℝ) - (⊤ : SimpleGraph (Fin n)).indepNum = n - 1 := by rw [indepNum_top]; simp
  refine ⟨⟨Set.univ, fun u _ v _ h => h, by simp⟩, ?_, t⟩
  rw [t, lapEnergy_eq_tn, two_card_edges_top, Fintype.card_fin]
  have c : (n : ℝ) * (n - 1) / n = n - 1 := by field_simp
  rw [c, tn_lapS_top (by linarith) (by simp), Fintype.card_fin]; ring

/-- If `LE(G) < 2 τ(G)`, then the energy `∑ |λ_i|` of `G` (`λ_i` the adjacency eigenvalues) is larger than `LE(G)`. -/
theorem energy_gt_of_lt {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : lapEnergy G < 2 * ((Fintype.card V : ℝ) - G.indepNum)) : lapEnergy G < ∑ i, |(adj_herm G).eigenvalues i| :=
  h.trans_le (energy_ge_two_tau (G := G))
end LapEnergy
#print axioms LapEnergy.K3C12_example
#print axioms LapEnergy.maxDegree_three_limit
#print axioms LapEnergy.H2Ks_example
#print axioms LapEnergy.regular_cubic_eq
#print axioms LapEnergy.question3_eq_gq
#print axioms LapEnergy.question3_eq_K2
#print axioms LapEnergy.split_best
#print axioms LapEnergy.energy_gt_of_lt
