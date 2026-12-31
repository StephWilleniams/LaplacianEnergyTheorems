/- Connected graphs with few cycles: `n - 1 + g` edges and `n ≥ 255 g` vertices give LE > 2 τ. -/
import TreeInd

open Matrix Finset

universe u

namespace LapEnergy
section
variable {V : Type u} [Fintype V] [DecidableEq V]

lemma comap_degree_eq (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset V) (x : {v // v ∈ S}) : (T.comap (Subtype.val : {v // v ∈ S} → V)).degree x = (S.filter (T.Adj x)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext v; simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj, Function.Embedding.coe_subtype, Finset.mem_filter]
  constructor
  · rintro ⟨w, h, rfl⟩; exact ⟨w.2, h⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨v, h1⟩, h2, rfl⟩

/-- a tree with at least 3 vertices, labelled by its degrees -/
lemma LF_of_tree {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) : LF T fun v => T.degree v := by
  refine ⟨fun v => le_rfl, fun x y hxy ⟨hx, hy⟩ => ?_, fun S hS => ?_⟩
  · have ux : ∀ v, T.Adj x v → v = y := fun v hv => by
      obtain ⟨w, -, hw⟩ := T.degree_eq_one_iff_existsUnique_adj.1 hx; rw [hw v hv, hw y hxy]
    have uy : ∀ v, T.Adj y v → v = x := fun v hv => by
      obtain ⟨w, -, hw⟩ := T.degree_eq_one_iff_existsUnique_adj.1 hy; rw [hw v hv, hw x hxy.symm]
    have all : ∀ {a b : V}, T.Walk a b → (a = x ∨ a = y) → (b = x ∨ b = y) := by
      intro a b p
      induction p with
      | nil => exact id
      | cons h _ ih => rintro (rfl | rfl)
                       · exact ih (Or.inr (ux _ h))
                       · exact ih (Or.inl (uy _ h))
    have : (Finset.univ : Finset V) ⊆ {x, y} := fun v _ => by
      obtain ⟨p⟩ := hT.connected.preconnected x v
      simpa using all p (Or.inl rfl)
    have := Finset.card_le_card this
    rw [Finset.card_univ] at this
    have := this.trans Finset.card_le_two
    omega
  · classical
    by_contra hno
    push Not at hno
    let H := T.comap (Subtype.val : {v // v ∈ S} → V)
    have hH : H.IsAcyclic := hT.isAcyclic.comap (⟨Subtype.val, fun h => h⟩ : H →g T) Subtype.val_injective
    haveI : Nonempty {v // v ∈ S} := by obtain ⟨v, hv⟩ := hS; exact ⟨⟨v, hv⟩⟩
    have e := hH.ncard_edgeSet_add_one_le_card
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at e
    have h2 := H.sum_degrees_eq_twice_card_edges
    have h3 : ∑ _v : {v // v ∈ S}, 2 ≤ ∑ v, H.degree v := Finset.sum_le_sum fun v _ => by rw [comap_degree_eq]; exact hno v v.2
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h3
    omega

/-- the total weight of a tree -/
lemma WT_tree {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) : kap / 10 * (Fintype.card V + 14) ≤ WT T (fun v => T.degree v) Finset.univ := by
  have kl := kap_l
  set s := kap / 10 with hs
  have s0 : 0 < s := by rw [hs]; linarith
  let z : V → ℝ := fun x => if T.degree x = 2 then 1 else 0
  have hw : ∀ x v, s * (3 * z x + 3 * z v - 4) ≤ wh (fun v => T.degree v) x v := by
    intro x v; simp only [z, wh]
    by_cases h1 : T.degree x = 2 <;> by_cases h2 : T.degree v = 2 <;> simp [h1, h2] <;> linarith
  have hsum : ∑ x, ∑ v, (if T.Adj x v then s * (3 * z x + 3 * z v - 4) else 0) = 2 * ∑ x, s * (T.degree x * (3 * z x - 2)) := by
    have a : ∀ x v, (if T.Adj x v then s * (3 * z x + 3 * z v - 4) else 0) = (if T.Adj x v then s * (3 * z x - 2) else 0) + if T.Adj x v then s * (3 * z v - 2) else 0 := by
      intro x v; split_ifs <;> ring
    have b : ∑ x, ∑ v, (if T.Adj x v then s * (3 * z x - 2) else 0) = ∑ x, s * (T.degree x * (3 * z x - 2)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [LS.deg_eq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    have c : ∑ x, ∑ v, (if T.Adj x v then s * (3 * z v - 2) else 0) = ∑ x, s * (T.degree x * (3 * z x - 2)) := by
      rw [Finset.sum_comm, ← b]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => by simp only [T.adj_comm]
    simp only [a, Finset.sum_add_distrib]; rw [b, c]; ring
  have low : ∑ x, (wa (fun v => T.degree v) x + s * (T.degree x * (3 * z x - 2))) ≤ WT T (fun v => T.degree v) Finset.univ := by
    unfold WT
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
    have : ∑ x, ∑ v, (if T.Adj x v then s * (3 * z x + 3 * z v - 4) else 0) ≤ ∑ x, ∑ v, (if T.Adj x v then wh (fun v => T.degree v) x v else 0) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun v _ => by split_ifs; exacts [hw x v, le_rfl]
    rw [hsum] at this; linarith
  refine le_trans ?_ low
  have d1 : ∀ x, 1 ≤ T.degree x := fun x => by
    haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    exact hT.connected.preconnected.degree_pos_of_nontrivial x
  have each : ∀ x ∈ (Finset.univ : Finset V), s * (1 - 7 * ((T.degree x : ℝ) - 2)) ≤ wa (fun v => T.degree v) x + s * (T.degree x * (3 * z x - 2)) := by
    intro x _
    have ks : kap = 10 * s := by rw [hs]; ring
    simp only [wa, z, ← hs]
    rcases (show T.degree x = 1 ∨ T.degree x = 2 ∨ 3 ≤ T.degree x by have := d1 x; omega) with h | h | h
    · rw [h]; norm_num; rw [ks]; linarith
    · rw [h]; norm_num; linarith
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have : (3 : ℝ) ≤ T.degree x := by exact_mod_cast h
      nlinarith
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum each)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have e := hT.card_edgeFinset
  have e2 : ∑ x, (T.degree x : ℝ) = 2 * (Fintype.card V - 1) := by
    have h1 : ∑ x, (T.degree x : ℝ) = 2 * (T.edgeFinset.card : ℝ) := by exact_mod_cast T.sum_degrees_eq_twice_card_edges
    have h2 : (T.edgeFinset.card : ℝ) + 1 = Fintype.card V := by exact_mod_cast e
    rw [h1]; linarith
  rw [e2]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- **LE(G) > 2 τ(G) if `G` is connected with `n` vertices and `n - 1 + g` edges, where `g ≥ 1` and `n ≥ 255 g`.** -/
theorem lapEnergy_gt_two_tau_of_sparse {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {g : ℕ} (hg : 1 ≤ g) (he : G.edgeFinset.card + 1 = Fintype.card V + g)
    (hn : 255 * g ≤ Fintype.card V) : 2 * ((Fintype.card V : ℝ) - G.indepNum) < lapEnergy G := by
  classical
  have n3 : 3 ≤ Fintype.card V := by omega
  have g1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hn' : (255 : ℝ) * g ≤ Fintype.card V := by exact_mod_cast hn
  have n0 : (0 : ℝ) < Fintype.card V := by linarith
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  obtain ⟨B, hB'⟩ : ∃ B : SimpleGraph V, B = G \ T := ⟨_, rfl⟩
  have hH : ∀ u v, G.Adj u v ↔ T.Adj u v ∨ B.Adj u v := fun u v => by
    simp only [hB', SimpleGraph.sdiff_adj]
    by_cases h : T.Adj u v
    · simp [h, hTG h]
    · simp [h]
  have hdis : ∀ u v, T.Adj u v → ¬ B.Adj u v := fun u v h h' => by
    simp only [hB', SimpleGraph.sdiff_adj] at h'; exact h'.2 h
  have dg : ∀ u, (G.degree u : ℝ) = T.degree u + B.degree u := by
    intro u
    rw [LS.deg_eq, LS.deg_eq, LS.deg_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases a : T.Adj u v
    · simp [hH, a, hdis u v a]
    · by_cases b : B.Adj u v <;> simp [hH, a, b]
  have eT := hT.card_edgeFinset
  have eB : B.edgeFinset.card = g := by
    have h1 : ∑ u, (G.degree u : ℝ) = ∑ u, (T.degree u : ℝ) + ∑ u, (B.degree u : ℝ) := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ => dg u
    rw [← two_card_edges, ← two_card_edges, ← two_card_edges] at h1
    have h1 : 2 * G.edgeFinset.card = 2 * T.edgeFinset.card + 2 * B.edgeFinset.card := by exact_mod_cast h1
    omega
  -- the bound for the tree
  obtain ⟨I, -, iI, H⟩ := forest_ind (LF_of_tree hT n3) _ Finset.univ rfl
  have W := WT_tree hT n3
  have tT : 2 * ((Fintype.card V : ℝ) - I.card) + kap / 10 * (Fintype.card V + 14) ≤ tn (lapS T 2) := by
    have h1 : tn (MS T (fun v => T.degree v) Finset.univ) ≤ tn (lapS T 2) := by
      rw [← dm_deg]; exact tn_ge_block (dm_herm _ _) _ Subtype.val_injective
    rw [Finset.card_univ] at H; linarith
  -- comparison of the matrices
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * (G.edgeFinset.card : ℝ) / Fintype.card V := ⟨_, rfl⟩
  have hcn : (c - 2) * Fintype.card V = 2 * g - 2 := by
    have : (G.edgeFinset.card : ℝ) + 1 = Fintype.card V + g := by exact_mod_cast he
    rw [hc]; field_simp; linarith
  have c2 : 0 ≤ c - 2 := by
    by_contra h; push Not at h
    have := mul_neg_of_neg_of_pos h n0; linarith
  have e : lapS T 2 + B.lapMatrix ℝ = lapS G c + (c - 2) • 1 := by
    ext u v
    rw [Matrix.add_apply, Matrix.add_apply, lapS_apply, lapS_apply, dg, Matrix.smul_apply, Matrix.one_apply]
    simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, hH]
    by_cases a : T.Adj u v
    · by_cases huv : u = v <;> simp [a, hdis u v a, huv] <;> ring
    · by_cases b : B.Adj u v <;> by_cases huv : u = v <;> simp [a, b, huv] <;> ring
  have trB : (B.lapMatrix ℝ).trace = 2 * g := by
    have : (B.lapMatrix ℝ).trace = ∑ u, (B.degree u : ℝ) := by
      simp only [Matrix.trace, Matrix.diag_apply]; exact Finset.sum_congr rfl fun u _ => by simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
    rw [this, ← two_card_edges, eB]
  have hBh := (B.posSemidef_lapMatrix ℝ).isHermitian
  have t1 : tn (-(B.lapMatrix ℝ)) ≤ 2 * g := by
    rw [tn_neg hBh]
    have := tn_le (B.posSemidef_lapMatrix ℝ) Matrix.PosSemidef.zero (sub_zero _)
    rw [Matrix.trace_zero, add_zero, trB] at this; exact this
  have t2 : tn ((c - 2) • (1 : Matrix V V ℝ)) ≤ 2 * g - 2 := by
    have := tn_le (Matrix.PosSemidef.one.smul c2) Matrix.PosSemidef.zero (sub_zero ((c - 2) • (1 : Matrix V V ℝ)))
    rw [Matrix.trace_zero, add_zero, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, hcn] at this; exact this
  have t3 : tn (lapS T 2) ≤ tn (lapS G c) + (2 * g - 2) + 2 * g := by
    have e' : lapS T 2 = (lapS G c + (c - 2) • 1) + -(B.lapMatrix ℝ) := by rw [← e]; abel
    rw [e']
    have a := tn_add_le ((lapS_herm G c).add (smul_one_herm (c - 2))) hBh.neg
    have b := tn_add_le (lapS_herm G c) (smul_one_herm (V := V) (c - 2))
    linarith
  -- an independent set of `G`
  have ind : (I.card : ℝ) ≤ G.indepNum + g := by
    let R := B.edgeFinset.image fun e => (Quot.out e).1
    have cR : R.card ≤ g := by rw [← eB]; exact Finset.card_image_le
    have iJ : G.IsIndepSet ((I \ R : Finset V) : Set V) := by
      intro x hx y hy hxy hadj
      obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 (Finset.mem_coe.1 hx)
      obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.1 (Finset.mem_coe.1 hy)
      have hB : B.Adj x y := ((hH x y).1 hadj).resolve_left (iI hx1 hy1 hxy)
      have hm : (Quot.out s(x, y)).1 ∈ R := Finset.mem_image.2 ⟨s(x, y), by simpa using hB, rfl⟩
      have ho : (Quot.out s(x, y)).1 ∈ s(x, y) := by
        have : s((Quot.out s(x, y)).1, (Quot.out s(x, y)).2) = s(x, y) := Quot.out_eq _
        have h := Sym2.mem_mk_left (Quot.out s(x, y)).1 (Quot.out s(x, y)).2
        rwa [this] at h
      rcases Sym2.mem_iff.1 ho with h | h
      · exact hx2 (h ▸ hm)
      · exact hy2 (h ▸ hm)
    have h1 := iJ.card_le_indepNum
    have h2 := Finset.le_card_sdiff R I
    exact_mod_cast (by omega : I.card ≤ G.indepNum + g)
  have kl := kap_l
  rw [lapEnergy_eq_tn, ← hc]
  have : (0.0236 : ℝ) * (255 * g + 14) ≤ kap / 10 * (Fintype.card V + 14) := mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  linarith
end
end LapEnergy
#print axioms LapEnergy.lapEnergy_gt_two_tau_of_sparse
