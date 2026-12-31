/- A connected graph with 1064 vertices and LE < 1.641 τ. -/
import GQ39
import Examples1
set_option maxRecDepth 100000

open Matrix Finset

namespace LapEnergy

section sup
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma degree_sup {G B H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel B.Adj] [DecidableRel H.Adj] (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∨ B.Adj u v)
    (h : ∀ u v, G.Adj u v → ¬ B.Adj u v) : (∀ u, (H.degree u : ℝ) = G.degree u + B.degree u) := by
  intro u
  rw [LS.deg_eq, LS.deg_eq, LS.deg_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases a : G.Adj u v
  · simp [hH, a, h u v a]
  · by_cases b : B.Adj u v <;> simp [hH, a, b]

lemma sum_degree_sup {G B H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel B.Adj] [DecidableRel H.Adj] (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∨ B.Adj u v)
    (h : ∀ u v, G.Adj u v → ¬ B.Adj u v) {a b : ℝ} (hG : ∀ I : ∀ x, Fintype (G.neighborSet x), ∑ x, ((@SimpleGraph.degree _ G x (I x) : ℕ) : ℝ) = a)
    (hB : ∑ x, (B.degree x : ℝ) = b) : ∑ x, (H.degree x : ℝ) = a + b := by
  rw [Finset.sum_congr rfl fun x _ => degree_sup hH h x, Finset.sum_add_distrib, hB, hG]
lemma trace_lapS (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) {a : ℝ} (hG : ∀ I : ∀ x, Fintype (G.neighborSet x), ∑ x, ((@SimpleGraph.degree _ G x (I x) : ℕ) : ℝ) = a) :
    (lapS G c).trace = a - Fintype.card V * c := by
  simp only [Matrix.trace, Matrix.diag_apply, lapS_apply, if_true, SimpleGraph.irrefl, if_false, sub_zero]
  rw [Finset.sum_sub_distrib, hG, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Adding the edges of `B` to `G` gives `H`: the energy of `H` in terms of the matrix `L(G) - c I`, where `c` is the average degree of `H`. -/
lemma lapEnergy_sup_le (G B H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel B.Adj] [DecidableRel H.Adj] (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∨ B.Adj u v) (h : ∀ u v, G.Adj u v → ¬ B.Adj u v)
    {c : ℝ} (hc : 2 * (H.edgeFinset.card : ℝ) / Fintype.card V = c) : lapEnergy H ≤ tn (lapS G c) - (lapS G c).trace := by
  have dg := degree_sup hH h
  have e : lapS H c = lapS G c + B.lapMatrix ℝ := by
    ext u v
    rw [Matrix.add_apply, lapS_apply, lapS_apply, dg]
    simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
    by_cases a : G.Adj u v
    · by_cases huv : u = v <;> simp [hH, a, h u v a, huv] <;> ring
    · by_cases b : B.Adj u v <;> by_cases huv : u = v <;> simp [hH, a, b, huv] <;> ring
  have t0 : (lapS H c).trace = 0 := by
    have := sum_shift H
    rw [hc] at this
    rw [← this]; simp only [Matrix.trace, Matrix.diag_apply, lapS_apply, if_true, SimpleGraph.irrefl, if_false, sub_zero]
  obtain ⟨R, R', hR, hR', hX, ht⟩ := tn_exists (lapS_herm G c)
  obtain ⟨M, N, hM, hN, -, hX2, tM, tN, hopt⟩ := parts (lapS_herm H c) 0
  rw [zero_smul, sub_zero] at hX2 hopt
  have h1 := hopt (R + B.lapMatrix ℝ) R' (hR.add (B.posSemidef_lapMatrix ℝ)) hR' (by rw [e, ← hX]; abel)
  have h2 : M.trace - N.trace = 0 := by rw [← Matrix.trace_sub, hX2, t0]
  have h3 : (lapS G c).trace = R.trace - R'.trace := by rw [← hX, Matrix.trace_sub]
  have h4 : (lapS G c).trace + (B.lapMatrix ℝ).trace = 0 := by rw [← Matrix.trace_add, ← e, t0]
  have h5 : lapEnergy H = M.trace + N.trace := by
    rw [lapEnergy_eq_tn, hc, tn_eq (lapS_herm H c), tM, tN, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simpa using abs_split ((lapS_herm H c).eigenvalues i) 0
  rw [Matrix.trace_add] at h1
  rw [h5, ht]; linarith

lemma indepNum_anti {G H : SimpleGraph V} (h : G ≤ H) : H.indepNum ≤ G.indepNum := by
  obtain ⟨I, hI⟩ := H.exists_isNIndepSet_indepNum
  rw [← hI.card_eq]
  exact SimpleGraph.IsIndepSet.card_le_indepNum fun a ha b hb hab hadj => hI.isIndepSet ha hb hab (h hadj)
end sup

namespace G39
lemma deg39 (u : Fin 112) : gq39.degree u = 30 := by
  have := deg_nat u
  rw [← Finset.card_filter] at this
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← this]; congr 1; ext; simp

/-- `∑ |λ_i - 2| = 280` for the adjacency eigenvalues 30, 2 (90 times), -10 (21 times) -/
lemma tn39 : tn (gq39.adjMatrix ℝ - (2 : ℝ) • 1) = 280 := by
  have hH : (gq39.adjMatrix ℝ).IsHermitian := by have := adj_sub_diag_herm gq39 (fun _ => 0); simpa using this
  let A : Fin 112 → Fin 112 → ℤ := fun u v => if gq39.Adj u v then 1 else 0
  let Y : Fin 112 → Fin 112 → ℤ := fun u v => 10 + (if u = v then 20 else 0) - 8 * A u v
  have hY : ∀ u v, ∑ w, A u w * A w v = Y u v := by
    intro u v
    have h : (∑ w, A u w * A w v) = ((T2 u v : ℕ) : ℤ) := by
      unfold T2; push_cast
      exact Finset.sum_congr rfl fun w _ => by by_cases a : gq39.Adj u w <;> by_cases b : gq39.Adj w v <;> simp [A, a, b]
    rw [h, T2_eq]
    by_cases a : u = v
    · subst a; simp [Y, A]
    · by_cases b : gq39.Adj u v <;> simp [Y, A, a, b]
  have dA : ∀ v, ∑ w, A w v = 30 := fun v => by
    have := deg_nat v
    simp only [A, gq39.adj_comm _ v]; exact_mod_cast this
  rw [tn_cubic hH A Y (fun u v => by simp [A, SimpleGraph.adjMatrix_apply]) 22 260 (-600) hY (fun u v => ?_) 2 1 (-(3 / 5)) (1 / 20) (fun x hx => ?_)]
  · have a : ∑ u, A u u = 0 := Finset.sum_eq_zero fun u _ => by simp [A]
    have b : ∑ u, Y u u = 3360 := by
      rw [Finset.sum_congr rfl fun u _ => show Y u u = 30 by simp [Y, A]]; simp
    rw [a, b, Fintype.card_fin]; norm_num
  · have : ∀ w, Y u w * A w v = 10 * A w v + (if u = w then 20 * A w v else 0) - 8 * (A u w * A w v) := fun w => by
      simp only [Y]; split_ifs <;> ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, dA, hY, Finset.sum_ite_eq, mem_univ, if_true]
    simp only [Y]; split_ifs <;> ring
  · push_cast at hx
    have : (x - 30) * ((x - 2) * (x + 10)) = 0 := by linear_combination hx
    rcases mul_eq_zero.1 this with h | h
    · rw [show x = 30 by linarith]; norm_num
    rcases mul_eq_zero.1 h with h | h
    · rw [show x = 2 by linarith]; norm_num
    · rw [show x = -10 by linarith]; norm_num

lemma conn39 (u v : Fin 112) : gq39.Reachable u v := by
  by_cases h : u = v
  · rw [h]
  · by_cases ha : gq39.Adj u v
    · exact ha.reachable
    · have := T2_eq u v
      rw [if_neg h, if_neg ha] at this
      have : 0 < T2 u v := by omega
      obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show T2 u v ≠ 0 by omega)
      have hc : gq39.Adj u c ∧ gq39.Adj c v := by by_contra hh; exact hc (if_neg hh)
      exact hc.1.reachable.trans hc.2.reachable
end G39
open G39

abbrev V1064 := (Fin 3 × Fin 112) ⊕ (Fin 26 × Fin 28)
/-- three copies of the graph of GQ(3,9) and 26 copies of `K₂₈` -/
abbrev pieces : SimpleGraph V1064 := copies (Fin 3) gq39 ⊕g copies (Fin 26) ⊤
/-- the other end of the bridge at the vertex `i` of the copy number 0 of `K₂₈`: the vertex 0 of a copy of GQ(3,9) for `i < 3`, and the vertex 0 of the
copy number `i - 2` of `K₂₈` for `i ≥ 3` -/
def far1064 (i : Fin 28) : V1064 := if h : i.val < 3 then .inl (⟨i.val, h⟩, 0) else .inr (⟨i.val - 2, by omega⟩, 0)
/-- the 28 bridges -/
def bridges : SimpleGraph V1064 := SimpleGraph.fromRel fun x y => ∃ i, x = .inr (0, i) ∧ y = far1064 i
/-- **the graph:** every vertex of one copy of `K₂₈` is joined by a bridge to a different one of the other 28 components -/
def graph1064 : SimpleGraph V1064 := pieces ⊔ bridges

instance : DecidableRel bridges.Adj := fun x y => by unfold bridges; rw [SimpleGraph.fromRel_adj]; infer_instance
instance : DecidableRel graph1064.Adj := fun x y => inferInstanceAs (Decidable (pieces.Adj x y ∨ bridges.Adj x y))

lemma far_ne (i j : Fin 28) : far1064 i ≠ .inr (0, j) := by
  unfold far1064; split_ifs with h
  · simp
  · intro hh
    have := congrArg Fin.val (Prod.ext_iff.1 (Sum.inr_injective hh)).1
    simp at this; omega
lemma far_inj : Function.Injective far1064 := by
  intro i j h
  unfold far1064 at h
  split_ifs at h with h1 h2 h2
  · have := congrArg Fin.val (Prod.ext_iff.1 (Sum.inl_injective h)).1
    exact Fin.ext (by simpa using this)
  · have := congrArg Fin.val (Prod.ext_iff.1 (Sum.inr_injective h)).1
    exact Fin.ext (by simp at this; omega)

lemma bridges_deg : ∑ x, (bridges.degree x : ℝ) = 56 := by
  have h : ∀ x y, (if bridges.Adj x y then (1 : ℝ) else 0) = ∑ i : Fin 28, ((if x = .inr (0, i) then 1 else 0) * (if y = far1064 i then 1 else 0)
      + (if y = .inr (0, i) then 1 else 0) * (if x = far1064 i then 1 else 0)) := by
    intro x y
    have hb : bridges.Adj x y ↔ (∃ i, x = .inr (0, i) ∧ y = far1064 i) ∨ ∃ i, y = .inr (0, i) ∧ x = far1064 i := by
      unfold bridges; rw [SimpleGraph.fromRel_adj]
      constructor
      · exact fun h => h.2
      · intro h; refine ⟨?_, h⟩
        rcases h with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
        · exact (far_ne i i).symm
        · exact far_ne i i
    simp only [← ite_and_mul]
    by_cases h1 : ∃ i, x = .inr (0, i) ∧ y = far1064 i
    · rw [if_pos (hb.2 (Or.inl h1))]
      obtain ⟨i, rfl, rfl⟩ := h1
      rw [Finset.sum_eq_single i]
      · rw [if_pos ⟨rfl, rfl⟩, if_neg (fun hh => far_ne i i hh.1)]; norm_num
      · intro j _ hj
        rw [if_neg (fun hh => hj (far_inj hh.2.symm)), if_neg (fun hh => far_ne i j hh.1)]; norm_num
      · intro hh; exact absurd (mem_univ _) hh
    · by_cases h2 : ∃ i, y = .inr (0, i) ∧ x = far1064 i
      · rw [if_pos (hb.2 (Or.inr h2))]
        obtain ⟨i, rfl, rfl⟩ := h2
        rw [Finset.sum_eq_single i]
        · rw [if_pos (⟨rfl, rfl⟩ : _ ∧ _), if_neg (fun hh => far_ne i i hh.1)]; norm_num
        · intro j _ hj
          rw [if_neg (fun hh => far_ne i j hh.1), if_neg (fun hh => hj (far_inj hh.2.symm))]; norm_num
        · intro hh; exact absurd (mem_univ _) hh
      · rw [if_neg (fun hh => (hb.1 hh).elim h1 h2)]
        refine (Finset.sum_eq_zero fun i _ => ?_).symm
        rw [if_neg (fun hh => h1 ⟨i, hh⟩), if_neg (fun hh => h2 ⟨i, hh⟩)]; norm_num
  simp only [LS.deg_eq, h]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
  have : ∀ i : Fin 28, ∑ x : V1064, ∑ y : V1064, ((if x = .inr (0, i) then (1 : ℝ) else 0) * (if y = far1064 i then 1 else 0)
      + (if y = .inr (0, i) then 1 else 0) * (if x = far1064 i then 1 else 0)) = 2 := by
    intro i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_ite_eq', mem_univ, if_true]; norm_num
  rw [Finset.sum_congr rfl fun i _ => this i]; simp; norm_num

lemma disj1064 : ∀ u v, pieces.Adj u v → ¬ bridges.Adj u v := by
  have key : ∀ i, ¬ pieces.Adj (.inr (0, i)) (far1064 i) := by
    intro i h
    unfold far1064 at h
    split_ifs at h with h1
    · simp at h
    · rw [SimpleGraph.sum_adj_inr] at h
      have := congrArg Fin.val h.1
      simp at this; omega
  intro u v h hb
  unfold bridges at hb
  rw [SimpleGraph.fromRel_adj] at hb
  rcases hb.2 with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
  · exact key i h
  · exact key i h.symm

lemma conn1064 : graph1064.Connected := by
  have le1 : pieces ≤ graph1064 := le_sup_left
  have le2 : bridges ≤ graph1064 := le_sup_right
  have comp1 : ∀ i (x y : Fin 112), graph1064.Reachable (.inl (i, x)) (.inl (i, y)) := by
    intro i x y
    let f : gq39 →g graph1064 := ⟨fun x => .inl (i, x), fun {a b} h => le1 (by rw [SimpleGraph.sum_adj_inl]; exact ⟨rfl, h⟩)⟩
    exact (conn39 x y).map f
  have comp2 : ∀ i (x y : Fin 28), graph1064.Reachable (.inr (i, x)) (.inr (i, y)) := by
    intro i x y
    by_cases h : x = y
    · rw [h]
    · exact SimpleGraph.Adj.reachable (le1 (by rw [SimpleGraph.sum_adj_inr]; exact ⟨rfl, h⟩))
  have br : ∀ i, graph1064.Reachable (.inr (0, i)) (far1064 i) := fun i =>
    SimpleGraph.Adj.reachable (le2 (by unfold bridges; rw [SimpleGraph.fromRel_adj]; exact ⟨(far_ne i i).symm, Or.inl ⟨i, rfl, rfl⟩⟩))
  have all : ∀ x, graph1064.Reachable (.inr (0, 0)) x := by
    rintro (⟨i, x⟩ | ⟨j, x⟩)
    · have h1 := br ⟨i.val, by omega⟩
      have e : far1064 ⟨i.val, by omega⟩ = .inl (i, 0) := by unfold far1064; rw [dif_pos (by simp)]
      rw [e] at h1
      exact ((comp2 0 0 _).trans h1).trans (comp1 i 0 x)
    · by_cases hj : j = 0
      · subst hj; exact comp2 0 0 x
      · have hj' : 0 < j.val := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
        have h1 := br ⟨j.val + 2, by omega⟩
        have e : far1064 ⟨j.val + 2, by omega⟩ = .inr (j, 0) := by
          unfold far1064; rw [dif_neg (by simp only; omega)]; congr
        rw [e] at h1
        exact ((comp2 0 0 _).trans h1).trans (comp2 j 0 x)
  exact ⟨fun x y => (all x).symm.trans (all y)⟩

lemma sum_deg_pieces (I : ∀ x, Fintype (pieces.neighborSet x)) : ∑ x, ((@SimpleGraph.degree _ pieces x (I x) : ℕ) : ℝ) = 29736 := by
  have h := two_card_edges pieces
  rw [two_card_edges_sum, two_card_edges_copies, two_card_edges_copies, two_card_edges_top, two_card_edges] at h
  have e : ∑ x, ((@SimpleGraph.degree _ pieces x (I x) : ℕ) : ℝ) = ∑ x, (pieces.degree x : ℝ) := Finset.sum_congr rfl fun x _ => by congr!
  refine e.trans (Eq.trans ?_ (h.symm.trans ?_))
  · exact Finset.sum_congr rfl fun x _ => by congr!
  · simp only [deg39]; simp; norm_num

/-- **A connected graph with 1064 vertices whose ratio LE/τ is slightly above 8/5:** `τ ≥ 990`, `LE ≤ 1624`, so `LE < 1.641 τ`. -/
theorem connected_example : graph1064.Connected ∧ Fintype.card V1064 = 1064 ∧ 990 ≤ (Fintype.card V1064 : ℝ) - graph1064.indepNum ∧
    lapEnergy graph1064 ≤ 1624 ∧ lapEnergy graph1064 < 1.641 * ((Fintype.card V1064 : ℝ) - graph1064.indepNum) := by
  have nn : Fintype.card V1064 = 1064 := by simp
  have n : (Fintype.card V1064 : ℝ) = 1064 := by rw [nn]; norm_num
  have a : (graph1064.indepNum : ℝ) ≤ 74 := by
    have h1 := indepNum_anti (show pieces ≤ graph1064 from le_sup_left)
    have h2 : pieces.indepNum ≤ 74 := by
      rw [indepNum_sum, indepNum_copies, indepNum_copies, indepNum_top]
      have := alpha_le; simp only [Fintype.card_fin]; omega
    exact_mod_cast h1.trans h2
  have m : 2 * (graph1064.edgeFinset.card : ℝ) / Fintype.card V1064 = 28 := by
    have := sum_degree_sup (G := pieces) (B := bridges) (H := graph1064) (fun _ _ => Iff.rfl) disj1064 sum_deg_pieces bridges_deg
    rw [two_card_edges, this, n]; norm_num
  have LE : lapEnergy graph1064 ≤ 1624 := by
    refine (lapEnergy_sup_le pieces bridges graph1064 (fun _ _ => Iff.rfl) disj1064 m).trans ?_
    have t1 : tn (lapS pieces 28) = 1568 := by
      rw [tn_lapS_sum, tn_lapS_copies, tn_lapS_copies, tn_lapS_regular deg39, show ((30 : ℕ) : ℝ) - 28 = 2 by norm_num, tn39, tn_lapS_top (by norm_num) (by simp)]
      simp; norm_num
    have t2 : (lapS pieces 28).trace = -56 := by
      rw [trace_lapS pieces 28 sum_deg_pieces, n]; norm_num
    rw [t1, t2]; norm_num
  refine ⟨conn1064, nn, by rw [n]; linarith, LE, ?_⟩
  rw [n]; linarith
end LapEnergy
#print axioms LapEnergy.connected_example
