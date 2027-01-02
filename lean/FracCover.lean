/- Fractional vertex covers: `‖A - W‖_* ≥ 2 τ_f(G) ≥ τ(G) + 1`, and `‖A - W‖_* ≥ 2 τ(G)` for graphs whose vertex cover number equals
the matching number, in particular for bipartite graphs. -/
import EnergyTools
import MatrixFacts

open Matrix Finset

universe u

namespace LapEnergy

section
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `x` is a fractional vertex cover: weights between 0 and 1 such that the two ends of every edge have total weight at least 1. -/
def IsFracCover (x : V → ℝ) : Prop := (∀ v, 0 ≤ x v ∧ x v ≤ 1) ∧ ∀ u v, G.Adj u v → 1 ≤ x u + x v

/-- `τ_f(G)`, the smallest possible sum of the weights (it is attained, see `fracCoverNum_isLeast`). -/
noncomputable def fracCoverNum : ℝ := sInf {s | ∃ x, IsFracCover G x ∧ ∑ v, x v = s}

variable {G} in
/-- a partial injection `u ↦ f u` along edges gives a lower bound for the trace norm -/
lemma card_le_traceNorm (w : V → ℝ) (hH : (G.adjMatrix ℝ - diagonal w).IsHermitian) (S : Finset V) (f : V → V)
    (hf : ∀ u ∈ S, G.Adj u (f u)) (hinj : Set.InjOn f S) : (S.card : ℝ) ≤ ∑ i, |hH.eigenvalues i| := by
  obtain ⟨M, N, hM, hN, -, hX, tM, tN, -⟩ := parts hH 0
  rw [zero_smul, sub_zero] at hX
  have habs : ∑ i, |hH.eigenvalues i| = M.trace + N.trace := by
    rw [tM, tN, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simpa using abs_split (hH.eigenvalues i) 0
  have key : ∀ {Z : Matrix V V ℝ}, Z.PosSemidef → ∑ u ∈ S, |Z u (f u)| ≤ Z.trace := by
    intro Z hZ
    have h1 : ∀ u ∈ S, |Z u (f u)| ≤ (Z u u + Z (f u) (f u)) / 2 := fun u _ => by
      have a := diag_nn hZ u
      have b := diag_nn hZ (f u)
      refine abs_le_of_sq_le_sq ((minor hZ u (f u)).trans ?_) (by linarith)
      nlinarith [sq_nonneg (Z u u - Z (f u) (f u))]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    have a : ∑ u ∈ S, Z u u ≤ Z.trace := Finset.sum_le_univ_sum_of_nonneg fun u => diag_nn hZ u
    have b : ∑ u ∈ S, Z (f u) (f u) ≤ Z.trace := by
      rw [← Finset.sum_image (f := fun u => Z u u) hinj]
      exact Finset.sum_le_univ_sum_of_nonneg fun u => diag_nn hZ u
    linarith
  rw [habs]
  have h2 : (S.card : ℝ) = ∑ u ∈ S, (M u (f u) - N u (f u)) := by
    rw [← nsmul_one, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun u hu => ?_
    have := congrFun (congrFun hX u) (f u)
    rw [Matrix.sub_apply] at this
    rw [this]; simp [hf u hu, (hf u hu).ne]
  rw [h2]
  refine (Finset.sum_le_sum fun u _ => ?_).trans ((Finset.sum_add_distrib (f := fun u => |M u (f u)|) (g := fun u => |N u (f u)|)).le.trans (add_le_add (key hM) (key hN)))
  linarith [le_abs_self (M u (f u)), neg_abs_le (N u (f u))]

/-- the neighbours of a set -/
def nbs (S : Finset V) : Finset V := S.biUnion fun u => G.neighborFinset u

/-- the half-integral cover defined by a set `S` -/
noncomputable def halfCover (S : Finset V) : V → ℝ := fun v => ((if v ∈ S then 0 else 1) + (if v ∈ nbs G S then 1 else 0)) / 2

lemma halfCover_ok (S : Finset V) : IsFracCover G (halfCover G S) := by
  refine ⟨fun v => ?_, fun u v h => ?_⟩
  · unfold halfCover; split_ifs <;> constructor <;> norm_num
  · have h1 : u ∈ S → v ∈ nbs G S := fun hu => Finset.mem_biUnion.2 ⟨u, hu, by simpa using h⟩
    have h2 : v ∈ S → u ∈ nbs G S := fun hv => Finset.mem_biUnion.2 ⟨v, hv, by simpa using h.symm⟩
    unfold halfCover
    by_cases a : u ∈ S <;> by_cases b : v ∈ S
    · simp only [a, b, h1 a, h2 b, if_true]; norm_num
    · simp only [a, b, h1 a, if_true, if_false]; split_ifs <;> norm_num
    · simp only [a, b, h2 b, if_true, if_false]; split_ifs <;> norm_num
    · simp only [a, b, if_false]; split_ifs <;> norm_num

lemma halfCover_sum (S : Finset V) : 2 * ∑ v, halfCover G S v = (Fintype.card V : ℝ) - S.card + (nbs G S).card := by
  unfold halfCover
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  have h1 : ∑ v, (if v ∈ S then (0:ℝ) else 1) = Fintype.card V - S.card := by
    have : ∀ v, (if v ∈ S then (0:ℝ) else 1) = 1 - if v ∈ S then 1 else 0 := fun v => by split_ifs <;> norm_num
    simp [this]
  have h2 : ∑ v, (if v ∈ nbs G S then (1:ℝ) else 0) = (nbs G S).card := by simp
  rw [h1, h2]; ring

/-- Hall's theorem with deficiency: a set `S` and a partial injection along edges with `|V| - |S| + |N(S)|` elements -/
lemma exists_deficient : ∃ S T : Finset V, ∃ f : V → V, (∀ u ∈ T, G.Adj u (f u)) ∧ Set.InjOn f T ∧
    (T.card : ℝ) = (Fintype.card V : ℝ) - S.card + (nbs G S).card := by
  obtain ⟨S, -, hS⟩ := Finset.exists_max_image (univ : Finset (Finset V)) (fun S => (S.card : ℤ) - (nbs G S).card) ⟨∅, mem_univ _⟩
  have h0 := hS ∅ (mem_univ _)
  simp only [Finset.card_empty, nbs, Finset.biUnion_empty] at h0
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (show (0:ℤ) ≤ (S.card : ℤ) - (nbs G S).card by simpa [nbs] using h0)
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (ι := V) (α := V ⊕ Fin d)
    (fun u => (G.neighborFinset u).disjSum univ)).1 (by
      intro A
      rcases A.eq_empty_or_nonempty with rfl | hA
      · simp
      have e : (A.biUnion fun u => (G.neighborFinset u).disjSum (univ : Finset (Fin d))) = (nbs G A).disjSum univ := by
        ext x
        rcases x with x | x
        · simp [nbs]
        · simp only [Finset.mem_biUnion, Finset.inr_mem_disjSum, Finset.mem_univ, and_true, iff_true]; exact hA
      rw [e, Finset.card_disjSum, Finset.card_univ, Fintype.card_fin]
      have := hS A (mem_univ _)
      omega)
  let g : V → V := fun u => (f u).elim id (fun _ => u)
  let T : Finset V := univ.filter fun u => (f u).isLeft
  have hT : ∀ u ∈ T, f u = .inl (g u) := fun u hu => by
    have h := (mem_filter.1 hu).2
    obtain ⟨y, hy⟩ := Sum.isLeft_iff.1 h
    simp [g, hy]
  have adj : ∀ u ∈ T, G.Adj u (g u) := fun u hu => by
    have h := hft u; rw [hT u hu] at h; simpa using h
  have inj : Set.InjOn g T := fun u hu v hv h => hf (by rw [hT u hu, hT v hv, h])
  -- the size of `T`
  have hTc : (Tᶜ).card ≤ d := by
    have : (Tᶜ).card ≤ (univ : Finset (Fin d)).card := by
      rw [← Finset.card_map (Function.Embedding.inr : Fin d ↪ V ⊕ Fin d), ← Finset.card_map ⟨f, hf⟩]
      refine Finset.card_le_card fun y hy => ?_
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hy
      have hu : ¬ (f u).isLeft := by simpa [T] using hu
      obtain ⟨z, hz⟩ := Sum.isRight_iff.1 (Sum.not_isLeft.1 hu)
      exact Finset.mem_map.2 ⟨z, mem_univ _, hz.symm⟩
    simpa using this
  -- the other inequality: `f` maps `S` into `N(S)`
  have hle : (S.card : ℤ) - (nbs G S).card ≤ (Tᶜ).card := by
    have h1 : (S ∩ T).card ≤ (nbs G S).card := by
      refine Finset.card_le_card_of_injOn g (fun u hu => ?_) (inj.mono (by simp))
      have hu := Finset.mem_inter.1 hu
      exact Finset.mem_biUnion.2 ⟨u, hu.1, by simpa using adj u hu.2⟩
    have h2 : S.card ≤ (S ∩ T).card + (Tᶜ).card := by
      refine (Finset.card_le_card fun u hu => ?_).trans (Finset.card_union_le _ _)
      by_cases h : u ∈ T <;> simp [h, hu]
    omega
  refine ⟨S, T, g, adj, inj, ?_⟩
  have h3 := Finset.card_add_card_compl T
  have h4 : (T.card : ℤ) = Fintype.card V - S.card + (nbs G S).card := by omega
  exact_mod_cast h4

/-- weak duality -/
lemma card_le_two_cover {x : V → ℝ} (hx : IsFracCover G x) (T : Finset V) (f : V → V) (hf : ∀ u ∈ T, G.Adj u (f u)) (hinj : Set.InjOn f T) :
    (T.card : ℝ) ≤ 2 * ∑ v, x v := by
  have a : ∑ u ∈ T, x u ≤ ∑ v, x v := Finset.sum_le_univ_sum_of_nonneg fun u => (hx.1 u).1
  have b : ∑ u ∈ T, x (f u) ≤ ∑ v, x v := by
    rw [← Finset.sum_image (f := x) hinj]
    exact Finset.sum_le_univ_sum_of_nonneg fun u => (hx.1 u).1
  have c : (T.card : ℝ) ≤ ∑ u ∈ T, (x u + x (f u)) := by
    rw [← nsmul_one, ← Finset.sum_const]
    exact Finset.sum_le_sum fun u hu => hx.2 _ _ (hf u hu)
  rw [Finset.sum_add_distrib] at c
  linarith

/-- The optimal value is attained by a half-integral cover, and equals half the size of a partial injection along edges. -/
lemma fracCover_data : ∃ S T : Finset V, ∃ f : V → V, (∀ u ∈ T, G.Adj u (f u)) ∧ Set.InjOn f T ∧ (T.card : ℝ) = 2 * fracCoverNum G ∧
    ∑ v, halfCover G S v = fracCoverNum G ∧ ∀ x, IsFracCover G x → fracCoverNum G ≤ ∑ v, x v := by
  obtain ⟨S, T, f, hf, hinj, hc⟩ := exists_deficient G
  rw [← halfCover_sum] at hc
  have low : ∀ x, IsFracCover G x → ∑ v, halfCover G S v ≤ ∑ v, x v := fun x hx => by
    have := card_le_two_cover G hx T f hf hinj; linarith
  have e : fracCoverNum G = ∑ v, halfCover G S v :=
    IsLeast.csInf_eq ⟨⟨_, halfCover_ok G S, rfl⟩, by rintro s ⟨x, hx, rfl⟩; exact low x hx⟩
  exact ⟨S, T, f, hf, hinj, by rw [e]; exact hc, e.symm, fun x hx => by rw [e]; exact low x hx⟩

/-- `fracCoverNum G` is the minimum of the total weight over all fractional vertex covers. -/
theorem fracCoverNum_isLeast : IsLeast {s | ∃ x, IsFracCover G x ∧ ∑ v, x v = s} (fracCoverNum G) := by
  obtain ⟨S, T, f, -, -, -, h1, h2⟩ := fracCover_data G
  exact ⟨⟨_, halfCover_ok G S, h1⟩, by rintro s ⟨x, hx, rfl⟩; exact h2 x hx⟩

/-- **`‖A - W‖_* ≥ 2 τ_f(G)` for every graph and every real diagonal `W`.** -/
theorem traceNorm_ge_two_fracCover (w : V → ℝ) (hH : (G.adjMatrix ℝ - diagonal w).IsHermitian) :
    2 * fracCoverNum G ≤ ∑ i, |hH.eigenvalues i| := by
  obtain ⟨S, T, f, hf, hinj, h, -⟩ := fracCover_data G
  rw [← h]; exact card_le_traceNorm w hH T f hf hinj

/-- **`2 τ_f(G) ≥ τ(G) + 1` if `G` has an edge.** -/
theorem two_fracCover_ge (hG : G ≠ ⊥) : ((Fintype.card V : ℝ) - G.indepNum) + 1 ≤ 2 * fracCoverNum G := by
  obtain ⟨S, T, f, hf, hinj, -, h, -⟩ := fracCover_data G
  rw [← h, halfCover_sum]
  have adjS : ∀ a ∈ S, ∀ b, G.Adj a b → b ∈ nbs G S := fun a ha b hab => Finset.mem_biUnion.2 ⟨a, ha, by simpa using hab⟩
  set Z := S \ nbs G S with hZ
  have cZ : (Z.card : ℝ) + (S ∩ nbs G S).card = S.card := by exact_mod_cast Finset.card_sdiff_add_card_inter S (nbs G S)
  have indZ : G.IsIndepSet (Z : Set V) := fun a ha b hb _ hab => by
    have ha := Finset.mem_sdiff.1 (Finset.mem_coe.1 ha)
    have hb := Finset.mem_sdiff.1 (Finset.mem_coe.1 hb)
    exact hb.2 (adjS a ha.1 b hab)
  -- weight 1/2
  by_cases hhalf : ∃ v, (v ∉ S ∧ v ∉ nbs G S) ∨ (v ∈ S ∧ v ∈ nbs G S)
  · obtain ⟨v, hv⟩ := hhalf
    have vZ : v ∉ Z := by simp only [hZ, Finset.mem_sdiff]; tauto
    have ind : G.IsIndepSet ((insert v Z : Finset V) : Set V) := by
      have na : ∀ z ∈ Z, ¬ G.Adj v z := fun z hz hvz => by
        have hz := Finset.mem_sdiff.1 hz
        rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2 (adjS z hz.1 v hvz.symm)
        · exact hz.2 (adjS v h1 z hvz)
      intro a ha b hb hab hadj
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact hab rfl
      · exact na b hb hadj
      · exact na a ha hadj.symm
      · exact indZ (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb) hab hadj
    have := ind.card_le_indepNum
    rw [Finset.card_insert_of_notMem vZ] at this
    have : (Z.card : ℝ) + 1 ≤ G.indepNum := by exact_mod_cast this
    have h2 : ((S ∩ nbs G S).card : ℝ) ≤ (nbs G S).card := by exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    linarith
  · -- all weights are 0 or 1
    push Not at hhalf
    have e1 : S ∩ nbs G S = ∅ := by
      ext v; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]; rintro ⟨a, b⟩; exact (hhalf v).2 a b
    have e2 : (Fintype.card V : ℝ) = S.card + (nbs G S).card := by
      have : (univ : Finset V) = S ∪ nbs G S := by
        ext v; simp only [mem_univ, Finset.mem_union, true_iff]; by_contra hc; push Not at hc; exact hc.2 ((hhalf v).1 hc.1)
      have h3 := Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.2 e1)
      rw [← this, Finset.card_univ] at h3; exact_mod_cast h3
    have e3 : 1 ≤ ((nbs G S).card : ℝ) := by
      obtain ⟨a, b, hab⟩ := SimpleGraph.ne_bot_iff_exists_adj.1 hG
      have : 0 < (nbs G S).card := by
        rw [Finset.card_pos]
        by_cases ha : a ∈ S
        · exact ⟨b, adjS a ha b hab⟩
        · exact ⟨a, (hhalf a).1 ha⟩
      exact_mod_cast this
    have e4 : (Z.card : ℝ) ≤ G.indepNum := by exact_mod_cast indZ.card_le_indepNum
    rw [e1, Finset.card_empty, Nat.cast_zero, add_zero] at cZ
    linarith

/-- **Proposition:** if `G` has an edge, then `‖A - W‖_* ≥ τ(G) + 1` for every real diagonal `W`. -/
theorem traceNorm_ge_tau_add_one (hG : G ≠ ⊥) (w : V → ℝ) (hH : (G.adjMatrix ℝ - diagonal w).IsHermitian) :
    ((Fintype.card V : ℝ) - G.indepNum) + 1 ≤ ∑ i, |hH.eigenvalues i| :=
  (two_fracCover_ge G hG).trans (traceNorm_ge_two_fracCover G w hH)

/-- **If the vertex cover number is at most the number of edges of some matching `M` of `G`** (that is, if it equals the matching
number; a matching covers `2 |M|` vertices), **then `‖A - W‖_* ≥ 2 τ(G)` for every real diagonal `W`.** -/
theorem traceNorm_ge_two_tau_of_matching (M : G.Subgraph) (hM : M.IsMatching)
    (hτ : 2 * ((Fintype.card V : ℝ) - G.indepNum) ≤ M.verts.ncard) (w : V → ℝ) (hH : (G.adjMatrix ℝ - diagonal w).IsHermitian) :
    2 * ((Fintype.card V : ℝ) - G.indepNum) ≤ ∑ i, |hH.eigenvalues i| := by
  classical
  have hM' : ∀ v, v ∈ M.verts → ∃ w, M.Adj v w ∧ ∀ y, M.Adj v y → y = w := fun v hv => hM hv
  choose! f hf huniq using hM'
  refine hτ.trans ?_
  rw [Set.ncard_eq_toFinset_card']
  refine card_le_traceNorm w hH _ f (fun u hu => (hf u (by simpa using hu)).adj_sub) (fun u hu v hv huv => ?_)
  have hu : u ∈ M.verts := by simpa using hu
  have hv : v ∈ M.verts := by simpa using hv
  have h1 := (hf u hu).symm
  have h2 := (hf v hv).symm
  rw [← huv] at h2
  have hfu : f u ∈ M.verts := h1.fst_mem
  rw [huniq _ hfu u h1, huniq _ hfu v h2]

/-- **`‖A - W‖_* ≥ 2 τ(G)` for every bipartite graph and every real diagonal `W`.** -/
theorem traceNorm_ge_two_tau_of_bipartite (hG : G.IsBipartite) (w : V → ℝ) (hH : (G.adjMatrix ℝ - diagonal w).IsHermitian) :
    2 * ((Fintype.card V : ℝ) - G.indepNum) ≤ ∑ i, |hH.eigenvalues i| := by
  obtain ⟨S, T, f, hf, hinj, -, h, -⟩ := fracCover_data G
  refine le_trans ?_ (traceNorm_ge_two_fracCover G w hH)
  rw [← h, halfCover_sum]
  have adjS : ∀ a ∈ S, ∀ b, G.Adj a b → b ∈ nbs G S := fun a ha b hab => Finset.mem_biUnion.2 ⟨a, ha, by simpa using hab⟩
  obtain ⟨col⟩ := hG
  -- two independent sets: colour `i` in `S`, colour `1 - i` outside `N(S)`
  let I : Fin 2 → Finset V := fun i => univ.filter fun v => (col v = i ∧ v ∈ S) ∨ (col v ≠ i ∧ v ∉ nbs G S)
  have ind : ∀ i, G.IsIndepSet (I i : Set V) := by
    intro i a ha b hb _ hab
    have ha := (mem_filter.1 (Finset.mem_coe.1 ha)).2
    have hb := (mem_filter.1 (Finset.mem_coe.1 hb)).2
    have hc := col.valid hab
    rcases ha with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hb with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact hc (a1.trans b1.symm)
    · exact b2 (adjS a a2 b hab)
    · exact a2 (adjS b b2 a hab.symm)
    · exact hc ((by decide : ∀ i x y : Fin 2, x ≠ i → y ≠ i → x = y) i _ _ a1 b1)
  have cnt : ((I 0).card : ℝ) + (I 1).card = S.card + (Fintype.card V - (nbs G S).card) := by
    have e : ∀ i, ((I i).card : ℝ) = ∑ v, if (col v = i ∧ v ∈ S) ∨ (col v ≠ i ∧ v ∉ nbs G S) then (1:ℝ) else 0 := fun i => by
      rw [Finset.sum_boole]
    have e2 : (S.card : ℝ) + (Fintype.card V - (nbs G S).card) = ∑ v, ((if v ∈ S then (1:ℝ) else 0) + (1 - if v ∈ nbs G S then 1 else 0)) := by
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [e, e, e2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have : col v = 0 ∨ col v = 1 := by generalize col v = x; revert x; decide
    rcases this with h | h <;> by_cases a : v ∈ S <;> by_cases b : v ∈ nbs G S <;> simp [h, a, b]
  have a0 : ((I 0).card : ℝ) ≤ G.indepNum := by exact_mod_cast (ind 0).card_le_indepNum
  have a1 : ((I 1).card : ℝ) ≤ G.indepNum := by exact_mod_cast (ind 1).card_le_indepNum
  linarith

/-- the Laplacian energy as a trace norm `‖A - W‖_*` with `W = D - c I` -/
lemma lapEnergy_eq_traceNorm : ∃ (w : V → ℝ) (hH : (G.adjMatrix ℝ - diagonal w).IsHermitian), ∑ i, |hH.eigenvalues i| = lapEnergy G := by
  set c : ℝ := 2 * (G.edgeFinset.card : ℝ) / Fintype.card V with hc
  refine ⟨fun u => (G.degree u : ℝ) - c, adj_sub_diag_herm G _, ?_⟩
  have hL := G.isHermitian_lapMatrix ℝ
  have e : G.adjMatrix ℝ - diagonal (fun u => (G.degree u : ℝ) - c) = c • (1 : Matrix V V ℝ) - G.lapMatrix ℝ := by
    ext a b; by_cases h : a = b <;> simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, h]
  apply le_antisymm
  · obtain ⟨M, N, hM, hN, -, hX, tM, tN, -⟩ := parts hL c
    have := sum_abs_le (adj_sub_diag_herm G _) hN hM (by rw [← neg_sub, hX, e, neg_sub])
    refine this.trans (le_of_eq ?_)
    unfold lapEnergy
    rw [tM, tN, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [abs_split]; ring
  · obtain ⟨M, N, hM, hN, -, hX, tM, tN, -⟩ := parts (adj_sub_diag_herm G fun u => (G.degree u : ℝ) - c) 0
    rw [zero_smul, sub_zero] at hX
    have := sum_abs_sub_le hL c hN hM (by rw [← neg_sub, hX, e, neg_sub])
    refine this.trans (le_of_eq ?_)
    rw [tM, tN, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      have := abs_split ((adj_sub_diag_herm G fun u => (G.degree u : ℝ) - c).eigenvalues i) 0
      rw [sub_zero, zero_sub] at this
      simp only [sub_zero, zero_sub]; linarith

/-- **LE(G) ≥ 2 τ(G) if the vertex cover number equals the matching number.** -/
theorem lapEnergy_ge_two_tau_of_matching (M : G.Subgraph) (hM : M.IsMatching)
    (hτ : 2 * ((Fintype.card V : ℝ) - G.indepNum) ≤ M.verts.ncard) : 2 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  obtain ⟨w, hH, h⟩ := lapEnergy_eq_traceNorm G
  rw [← h]; exact traceNorm_ge_two_tau_of_matching G M hM hτ w hH

/-- **LE(G) ≥ 2 τ(G) for every bipartite graph.** -/
theorem lapEnergy_ge_two_tau_of_bipartite (hG : G.IsBipartite) : 2 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  obtain ⟨w, hH, h⟩ := lapEnergy_eq_traceNorm G
  rw [← h]; exact traceNorm_ge_two_tau_of_bipartite G hG w hH
end
end LapEnergy
#print axioms LapEnergy.traceNorm_ge_two_fracCover
#print axioms LapEnergy.two_fracCover_ge
#print axioms LapEnergy.lapEnergy_ge_two_tau_of_matching
#print axioms LapEnergy.lapEnergy_ge_two_tau_of_bipartite
