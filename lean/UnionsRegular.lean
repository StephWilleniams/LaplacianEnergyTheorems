/- Claim: disjoint unions of regular graphs with integer mean degree (appendix "Unions of regular graphs"). The numerical part is in RegularUnion.lean. -/
import RegularUnion
import CycInd

open Matrix Finset

universe u

namespace LapEnergy

section
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- the vertices of the component `K` -/
abbrev Cv (G : SimpleGraph V) (K : G.ConnectedComponent) : Type u := {v : V // G.connectedComponentMk v = K}
/-- the component `K` as a graph -/
abbrev Cg (G : SimpleGraph V) (K : G.ConnectedComponent) : SimpleGraph (Cv G K) := G.comap Subtype.val

lemma sum_indepNum_le [Fintype G.ConnectedComponent] [∀ K, Fintype (Cv G K)] : ∑ K, (Cg G K).indepNum ≤ G.indepNum := by
  classical
  choose I hI using fun K => (Cg G K).exists_isNIndepSet_indepNum
  let J : Finset V := univ.biUnion fun K => (I K).map (Function.Embedding.subtype _)
  have mJ : ∀ {K} {v : V}, v ∈ (I K).map (Function.Embedding.subtype _) → ∃ h : G.connectedComponentMk v = K, (⟨v, h⟩ : Cv G K) ∈ I K := by
    intro K v hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hv
    exact ⟨y.2, hy⟩
  have hJ : G.IsIndepSet (J : Set V) := by
    intro u hu v hv huv hadj
    obtain ⟨K, -, hK⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hu)
    obtain ⟨L, -, hL⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hv)
    obtain ⟨h1, h2⟩ := mJ hK
    obtain ⟨h3, h4⟩ := mJ hL
    have : K = L := by rw [← h1, ← h3]; exact SimpleGraph.ConnectedComponent.sound hadj.reachable
    subst this
    exact (hI K).isIndepSet h2 h4 (fun h => huv (congrArg Subtype.val h)) hadj
  have cJ : J.card = ∑ K, (Cg G K).indepNum := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun K _ => by rw [Finset.card_map, (hI K).card_eq]
    · intro K _ L _ hKL
      rw [Function.onFun, Finset.disjoint_left]; intro v hv hv'
      exact hKL ((mJ hv).1.symm.trans (mJ hv').1)
  rw [← cJ]; exact hJ.card_le_indepNum

lemma deg_comp (K : G.ConnectedComponent) [Fintype (Cv G K)] [DecidableRel (Cg G K).Adj] (x : Cv G K) : (Cg G K).degree x = G.degree x.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj, Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨y, h, rfl⟩; exact h
  · intro h; exact ⟨⟨v, (SimpleGraph.ConnectedComponent.sound h.reachable).symm.trans x.2⟩, h, rfl⟩

/-- **Disjoint unions of regular graphs.** Let every component of `G` be regular (all vertices of the component `K` have the same degree in `G`, which is
their degree in `K`), let the average degree `2 m / n` be an integer `c`, and let `LE(G) < (8/5) τ(G)`, where `τ(G) = |V| - α(G)` is the vertex cover number.
Then there is a component `K`
* that is regular of degree `c + 1` and has independence number less than `0.2226 |K|`, or
* that is regular of degree `c + 2` and has independence number less than `0.15 |K|`, and then `9 ≤ c ≤ 76`. -/
theorem unions_of_regular (hreg : ∀ K : G.ConnectedComponent, ∃ k : ℕ, ∀ v ∈ K.supp, G.degree v = k) {c : ℕ}
    (hc : 2 * (G.edgeFinset.card : ℝ) / Fintype.card V = c) (hLE : lapEnergy G < 8 / 5 * ((Fintype.card V : ℝ) - G.indepNum)) :
    ∃ K : G.ConnectedComponent,
      ((∀ v ∈ K.supp, G.degree v = c + 1) ∧ (K.toSimpleGraph.indepNum : ℝ) < 0.2226 * Nat.card K) ∨
      ((∀ v ∈ K.supp, G.degree v = c + 2) ∧ (K.toSimpleGraph.indepNum : ℝ) < 0.15 * Nat.card K ∧ 9 ≤ c ∧ c ≤ 76) := by
  classical
  by_contra hno
  push Not at hno
  refine absurd hLE (not_lt.2 ?_)
  have hs := sum_shift G
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  rw [lapEnergy_eq_tn]
  rw [hc] at hs ⊢
  choose k hk using hreg
  have hk' : ∀ K (x : Cv G K), (Cg G K).degree x = k K := fun K x => by rw [deg_comp]; exact hk K x.1 x.2
  have ne : ∀ K : G.ConnectedComponent, Nonempty (Cv G K) := fun K => by
    obtain ⟨v, hv⟩ := K.exists_rep; exact ⟨⟨v, hv⟩⟩
  rcases Nat.eq_zero_or_pos c with h0 | h0
  · -- no edges
    have d0 : ∀ v, (G.degree v : ℝ) = 0 := by
      have : ∑ v, (G.degree v : ℝ) = 0 := by rw [h0] at hs; simpa using hs
      intro v; exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.cast_nonneg _).1 this v (mem_univ v)
    have : G.IsIndepSet ((univ : Finset V) : Set V) := by
      intro u _ v _ _ h
      have : 0 < G.degree u := (G.degree_pos_iff_exists_adj u).2 ⟨v, h⟩
      have e : G.degree u = 0 := by exact_mod_cast d0 u
      omega
    have := this.card_le_indepNum
    rw [Finset.card_univ] at this
    have : (Fintype.card V : ℝ) ≤ G.indepNum := by exact_mod_cast this
    have := (abs_nonneg _).trans (abs_trace_le (lapS_herm G c))
    linarith
  · have cb : ∀ K : G.ConnectedComponent, 8 / 5 * ((Fintype.card (Cv G K) : ℝ) - (Cg G K).indepNum) ≤
        tn (lapS (Cg G K) c) + (1 - 8 * ((c : ℝ) - 1) / (5 * c)) * (((k K : ℝ) - c) * Fintype.card (Cv G K)) := by
      intro K
      haveI := ne K
      have cK : (Nat.card K : ℝ) = Fintype.card (Cv G K) := by exact_mod_cast (Nat.card_eq_fintype_card (α := Cv G K))
      refine component_bound h0 (hk' K) (fun h => ?_) (fun h h9 h76 => ?_)
      · have := (hno K).1 (fun v hv => (hk K v hv).trans h)
        rw [cK] at this; exact this
      · by_contra hlt
        push Not at hlt
        have := (hno K).2 (fun v hv => (hk K v hv).trans h) (by rw [cK]; exact hlt) h9
        omega
    have S := Finset.sum_le_sum fun K (_ : K ∈ (univ : Finset G.ConnectedComponent)) => cb K
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at S
    have a1 : (∑ K : G.ConnectedComponent, ((Cg G K).indepNum : ℝ)) ≤ G.indepNum := by exact_mod_cast sum_indepNum_le (G := G)
    have n1 : ∑ K : G.ConnectedComponent, (Fintype.card (Cv G K) : ℝ) = Fintype.card V := by
      have := Fintype.sum_fiberwise (fun v => G.connectedComponentMk v) (fun _ => (1 : ℝ))
      simpa using this
    have z : ∑ K : G.ConnectedComponent, ((k K : ℝ) - c) * Fintype.card (Cv G K) = 0 := by
      have := Fintype.sum_fiberwise (fun v => G.connectedComponentMk v) (fun v => (G.degree v : ℝ) - c)
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hs] at this
      rw [← this]
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [Finset.sum_congr rfl fun (x : Cv G K) _ => show (G.degree x.1 : ℝ) - c = k K - c by rw [hk K x.1 x.2], Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    have t : tn (lapS G c) = ∑ K : G.ConnectedComponent, tn (lapS (Cg G K) c) := by
      rw [tn_blocks (lapS_herm G c) (fun v => G.connectedComponentMk v)]
      · refine Finset.sum_congr rfl fun K _ => ?_
        congr 1
        ext x y
        rw [Matrix.submatrix_apply, lapS_apply, lapS_apply, deg_comp]
        simp only [SimpleGraph.comap_adj, Subtype.ext_iff]
      · intro u v huv
        have h1 : u ≠ v := fun h => huv (by rw [h])
        have h2 : ¬ G.Adj u v := fun h => huv (SimpleGraph.ConnectedComponent.sound h.reachable)
        rw [lapS_apply, if_neg h1, if_neg h2, sub_zero]
    rw [z, mul_zero, add_zero, n1, ← t] at S
    linarith
end
end LapEnergy
#print axioms LapEnergy.unions_of_regular
