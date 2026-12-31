/- Two small connected counterexamples: 20 vertices with LE < 2 τ, 13 vertices with QE < 2 τ. The certificates are in SmallCerts.lean. -/
import Union
import SmallCerts

open Matrix Finset

namespace LapEnergy

/-- `K = R - R'` with `R`, `R'` sums of squares over the integers with denominators `D`, `D'`; then `tn K ≤ tr R + tr R'`. -/
lemma tn_le_of_cert {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (Z : Fin n → Fin n → ℤ) (s D D' : ℤ) (d d' : Fin n → ℤ) (b b' : Fin n → Fin n → ℤ)
    (hs : 0 < s) (hD : 0 < D) (hD' : 0 < D') (hd : ∀ i, 0 ≤ d i) (hd' : ∀ i, 0 ≤ d' i) (hZ : ∀ u v, (s : ℝ) * K u v = Z u v)
    (h : ∀ u v, s * (D' * ∑ i, d i * b i u * b i v - D * ∑ i, d' i * b' i u * b' i v) = D * D' * Z u v) (t : ℚ)
    (ht : D' * ∑ u, ∑ i, d i * b i u * b i u + D * ∑ u, ∑ i, d' i * b' i u * b' i u ≤ t * (D * D' : ℤ)) : tn K ≤ t := by
  have s0 : (0 : ℝ) < s := by exact_mod_cast hs
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  have D0' : (0 : ℝ) < D' := by exact_mod_cast hD'
  have p : ∀ (E : ℤ) (_ : 0 < E) (e : Fin n → ℤ) (_ : ∀ i, 0 ≤ e i) (c : Fin n → Fin n → ℤ),
      (Matrix.of fun u v => ∑ i, ((e i : ℝ) / E) * c i u * c i v : Matrix (Fin n) (Fin n) ℝ).PosSemidef := fun E hE e he c =>
    posSemidef_gram (V := Fin n) (fun i => (e i : ℝ) / E) (fun i => div_nonneg (by exact_mod_cast he i) (by exact_mod_cast hE.le)) (fun i u => (c i u : ℝ))
  have q : ∀ (E : ℤ) (e : Fin n → ℤ) (c : Fin n → Fin n → ℤ) u v, ∑ i, ((e i : ℝ) / E) * c i u * c i v = ((∑ i, e i * c i u * c i v : ℤ) : ℝ) / E := by
    intro E e c u v
    push_cast; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  refine (tn_le (p D hD d hd b) (p D' hD' d' hd' b') ?_).trans ?_
  · ext u v
    rw [Matrix.sub_apply, Matrix.of_apply, Matrix.of_apply, q, q]
    have h1 := congrArg (Int.cast (R := ℝ)) (h u v)
    rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_sub, Int.cast_mul, Int.cast_mul, ← hZ] at h1
    generalize ((∑ i, d i * b i u * b i v : ℤ) : ℝ) = x at *
    generalize ((∑ i, d' i * b' i u * b' i v : ℤ) : ℝ) = y at *
    have : (s : ℝ) * (D * D') * (x / D - y / D') = (s : ℝ) * (D * D') * K u v := by
      have e : (D * D' : ℝ) * (x / D - y / D') = D' * x - D * y := by field_simp
      rw [mul_assoc, e, h1]; ring
    exact mul_left_cancel₀ (by positivity) this
  · have tr : ∀ (E : ℤ) (e : Fin n → ℤ) (c : Fin n → Fin n → ℤ), (Matrix.of fun u v => ∑ i, ((e i : ℝ) / E) * c i u * c i v : Matrix (Fin n) (Fin n) ℝ).trace
        = ((∑ u, ∑ i, e i * c i u * c i u : ℤ) : ℝ) / E := by
      intro E e c
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, q]
      rw [← Finset.sum_div]; push_cast; rfl
    rw [tr, tr]
    have ht' : ((D' * ∑ u, ∑ i, d i * b i u * b i u + D * ∑ u, ∑ i, d' i * b' i u * b' i u : ℤ) : ℝ) ≤ (t : ℝ) * ((D * D' : ℤ) : ℝ) := by exact_mod_cast ht
    rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_mul] at ht'
    generalize ((∑ u, ∑ i, d i * b i u * b i u : ℤ) : ℝ) = x at *
    generalize ((∑ u, ∑ i, d' i * b' i u * b' i u : ℤ) : ℝ) = y at *
    rw [div_add_div _ _ D0.ne' D0'.ne', div_le_iff₀ (by positivity)]
    linarith

lemma connected_of_steps {n : ℕ} (G : SimpleGraph (Fin (n + 1))) (h : ∀ v, ∃ a b, (a = 0 ∨ G.Adj 0 a) ∧ (b = a ∨ G.Adj a b) ∧ ∃ c, (c = b ∨ G.Adj b c) ∧ ∃ d, (d = c ∨ G.Adj c d) ∧ (v = d ∨ G.Adj d v)) :
    G.Connected := by
  have st : ∀ {a b}, G.Reachable 0 a → (b = a ∨ G.Adj a b) → G.Reachable 0 b := by
    rintro a b ha (rfl | h)
    · exact ha
    · exact ha.trans h.reachable
  have h' : ∀ v, G.Reachable 0 v := fun v => by
    obtain ⟨a, b, ha, hb, c, hc, d, hd, hv⟩ := h v
    exact st (st (st (st (st (SimpleGraph.Reachable.refl 0) ha) hb) hc) hd) hv
  exact ⟨fun u v => (h' u).symm.trans (h' v)⟩

/-! ### 20 vertices -/
/-- `K₈` on `{0,…,7}`; the complete tripartite graph with parts `{8,…,11}`, `{12,…,15}`, `{16,…,19}`; one more edge inside each part, `8-9`,
`12-13`, `16-17`; and the bridge `0-10`. -/
def graph20 : SimpleGraph (Fin 20) := SimpleGraph.fromRel fun u v =>
  (u < 8 ∧ v < 8) ∨ (8 ≤ u ∧ u.val / 4 ≠ v.val / 4 ∧ 8 ≤ v) ∨ (u = 8 ∧ v = 9) ∨ (u = 12 ∧ v = 13) ∨ (u = 16 ∧ v = 17) ∨ (u = 0 ∧ v = 10)
instance : DecidableRel graph20.Adj := fun u v => by unfold graph20; rw [SimpleGraph.fromRel_adj]; infer_instance

/-- **A connected graph with 20 vertices, `τ = 16` and `LE < 31.7 < 32 = 2 τ`.** -/
theorem graph20_counterexample : graph20.Connected ∧ (Fintype.card (Fin 20) : ℝ) - graph20.indepNum = 16 ∧ lapEnergy graph20 < 317 / 10 := by
  have hdeg : ∑ u, graph20.degree u = 160 := by decide +kernel
  have hm : 2 * (graph20.edgeFinset.card : ℝ) = 160 := by rw [two_card_edges]; exact_mod_cast hdeg
  have a : graph20.indepNum = 4 := by
    apply le_antisymm
    · obtain ⟨I, hI⟩ := graph20.exists_isNIndepSet_indepNum
      rw [← hI.card_eq]
      exact noBig_sound graph20 (fun x y => decide (graph20.Adj x y)) (fun _ _ h => by simpa using h) 20 4 (List.finRange 20) (by decide +kernel) I hI.isIndepSet
        fun x _ => List.mem_finRange x
    · have h : graph20.IsIndepSet (({1, 8, 10, 11} : Finset (Fin 20)) : Set (Fin 20)) := by
        have : ∀ u ∈ ({1, 8, 10, 11} : Finset (Fin 20)), ∀ v ∈ ({1, 8, 10, 11} : Finset (Fin 20)), ¬ graph20.Adj u v := by decide +kernel
        exact fun u hu v hv _ => this u hu v hv
      exact h.card_le_indepNum
  refine ⟨connected_of_steps graph20 (by decide +kernel), by rw [a]; simp; norm_num, ?_⟩
  rw [lapEnergy_eq_tn, hm, Fintype.card_fin, show (160 : ℝ) / ((20 : ℕ) : ℝ) = 8 by norm_num]
  refine lt_of_le_of_lt (tn_le_of_cert (fun u v => (if u = v then ((graph20.degree u : ℕ) : ℤ) - 8 else 0) - if graph20.Adj u v then 1 else 0) 1
    Certs.l20D Certs.l20D' Certs.l20d Certs.l20d' Certs.l20b Certs.l20b' (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun u v => by rw [lapS_apply]; push_cast; ring) (by decide +kernel) (316995 / 10000) (by decide +kernel)) (by norm_num)

/-! ### 13 vertices -/
/-- A `K₅` on `{3, 4, 7, 8, 12}`, the edge `2-12`, and the edges `0-6, 0-9, 0-10, 1-5, 1-6, 2-10, 2-11, 5-9, 5-10, 9-11`. -/
def graph13 : SimpleGraph (Fin 13) := SimpleGraph.fromRel fun u v =>
  (u ∈ [3, 4, 7, 8, 12] ∧ v ∈ [3, 4, 7, 8, 12]) ∨ (u, v) ∈ [(2, 12), (0, 6), (0, 9), (0, 10), (1, 5), (1, 6), (2, 10), (2, 11), (5, 9), (5, 10), (9, 11)]
instance : DecidableRel graph13.Adj := fun u v => by unfold graph13; rw [SimpleGraph.fromRel_adj]; infer_instance

/-- **A connected graph with 13 vertices and 21 edges, `τ = 9` and `QE < 17.9 < 18 = 2 τ`.** -/
theorem graph13_counterexample : graph13.Connected ∧ graph13.edgeFinset.card = 21 ∧ (Fintype.card (Fin 13) : ℝ) - graph13.indepNum = 9 ∧
    signlessEnergy graph13 < 179 / 10 := by
  have hdeg : ∑ u, graph13.degree u = 42 := by decide +kernel
  have hm : 2 * (graph13.edgeFinset.card : ℝ) = 42 := by rw [two_card_edges]; exact_mod_cast hdeg
  have a : graph13.indepNum = 4 := by
    apply le_antisymm
    · obtain ⟨I, hI⟩ := graph13.exists_isNIndepSet_indepNum
      rw [← hI.card_eq]
      exact noBig_sound graph13 (fun x y => decide (graph13.Adj x y)) (fun _ _ h => by simpa using h) 13 4 (List.finRange 13) (by decide +kernel) I hI.isIndepSet
        fun x _ => List.mem_finRange x
    · obtain ⟨S, hc, hS⟩ : ∃ S : Finset (Fin 13), S.card = 4 ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ graph13.Adj u v := ⟨{3, 0, 5, 2}, by decide +kernel, by decide +kernel⟩
      rw [← hc]; exact SimpleGraph.IsIndepSet.card_le_indepNum fun u hu v hv _ => hS u hu v hv
  refine ⟨connected_of_steps graph13 (by decide +kernel), by have : (graph13.edgeFinset.card : ℝ) = 21 := by linarith
                                                             exact_mod_cast this, by rw [a]; simp; norm_num, ?_⟩
  rw [signlessEnergy_eq_tn, hm, Fintype.card_fin]
  refine lt_of_le_of_lt (tn_le_of_cert (fun u v => (if u = v then 13 * ((graph13.degree u : ℕ) : ℤ) - 42 else 0) + if graph13.Adj u v then 13 else 0) 13
    Certs.q13D Certs.q13D' Certs.q13d Certs.q13d' Certs.q13b Certs.q13b' (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun u v => by rw [sigS_apply]; split_ifs <;> push_cast <;> ring) (by decide +kernel) (17885 / 1000) (by decide +kernel)) (by norm_num)
end LapEnergy
#print axioms LapEnergy.graph20_counterexample
#print axioms LapEnergy.graph13_counterexample
