/- LE(G) ≥ 2 τ(G) if every component of `G` is a split graph or a trivially perfect graph. -/
import SplitThm

open Matrix Finset

universe u

namespace LapEnergy

/-- **Split graph:** the vertices can be divided into a clique `K` and an independent set. -/
def IsSplitGraph {W : Type*} (H : SimpleGraph W) : Prop := ∃ K : Set W, H.IsClique K ∧ H.IsIndepSet Kᶜ
/-- **Cograph:** no induced path on four vertices. -/
def IsCograph {W : Type*} (H : SimpleGraph W) : Prop := IsEmpty (SimpleGraph.pathGraph 4 ↪g H)
/-- **Trivially perfect graph:** no induced path on four vertices and no induced 4-cycle. -/
def IsTriviallyPerfect {W : Type*} (H : SimpleGraph W) : Prop := IsCograph H ∧ IsEmpty (SimpleGraph.cycleGraph 4 ↪g H)

section
variable {W : Type*} {H : SimpleGraph W} {a b c d : W}

/-- four vertices with `a ~ b ~ c ~ d`, `a ≁ c`, `b ≁ d` -/
lemma emb4 (P : SimpleGraph (Fin 4)) (h1 : H.Adj a b) (h2 : H.Adj b c) (h3 : H.Adj c d) (nac : a ≠ c) (nbd : b ≠ d) (hac : ¬ H.Adj a c) (hbd : ¬ H.Adj b d)
    (p01 : P.Adj 0 1) (p12 : P.Adj 1 2) (p23 : P.Adj 2 3) (p02 : ¬ P.Adj 0 2) (p13 : ¬ P.Adj 1 3) (p03 : P.Adj 0 3 ↔ H.Adj a d) : Nonempty (P ↪g H) := by
  have nad : a ≠ d := fun h => hbd (h ▸ h1.symm)
  let f : Fin 4 → W := ![a, b, c, d]
  have inj : ∀ i j : Fin 4, f i = f j → i = j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f, h1.ne, h1.ne', h2.ne, h2.ne', h3.ne, h3.ne', nac, nac.symm, nbd, nbd.symm, nad, nad.symm]
  refine ⟨⟨⟨f, fun i j => inj i j⟩, fun {i j} => ?_⟩⟩
  show H.Adj (f i) (f j) ↔ P.Adj i j
  have hac' : ¬ H.Adj c a := fun h => hac h.symm
  have hbd' : ¬ H.Adj d b := fun h => hbd h.symm
  have p02' : ¬ P.Adj 2 0 := fun h => p02 h.symm
  have p13' : ¬ P.Adj 3 1 := fun h => p13 h.symm
  have p03' : P.Adj 3 0 ↔ H.Adj d a := by rw [P.adj_comm, p03, H.adj_comm]
  fin_cases i <;> fin_cases j <;> simp [f, h1, h1.symm, h2, h2.symm, h3, h3.symm, hac, hbd, hac', hbd', p01, p01.symm, p12, p12.symm, p23, p23.symm, p02, p13, p02', p13', p03, p03']

lemma IsCograph.no_P4 (h : IsCograph H) (h1 : H.Adj a b) (h2 : H.Adj b c) (h3 : H.Adj c d) (nac : a ≠ c) (nbd : b ≠ d) (hac : ¬ H.Adj a c) (hbd : ¬ H.Adj b d) : H.Adj a d := by
  by_contra had
  obtain ⟨e⟩ := emb4 (SimpleGraph.pathGraph 4) h1 h2 h3 nac nbd hac hbd (by rw [SimpleGraph.pathGraph_adj]; decide) (by rw [SimpleGraph.pathGraph_adj]; decide)
    (by rw [SimpleGraph.pathGraph_adj]; decide) (by rw [SimpleGraph.pathGraph_adj]; decide) (by rw [SimpleGraph.pathGraph_adj]; decide)
    (by rw [SimpleGraph.pathGraph_adj]; exact iff_of_false (by decide) had)
  exact h.false e

lemma IsTriviallyPerfect.no_path (h : IsTriviallyPerfect H) (h1 : H.Adj a b) (h2 : H.Adj b c) (h3 : H.Adj c d) (nac : a ≠ c) (nbd : b ≠ d) (hac : ¬ H.Adj a c) (hbd : ¬ H.Adj b d) : False := by
  have had := h.1.no_P4 h1 h2 h3 nac nbd hac hbd
  obtain ⟨e⟩ := emb4 (SimpleGraph.cycleGraph 4) h1 h2 h3 nac nbd hac hbd (by rw [SimpleGraph.cycleGraph_adj]; decide) (by rw [SimpleGraph.cycleGraph_adj]; decide)
    (by rw [SimpleGraph.cycleGraph_adj]; decide) (by rw [SimpleGraph.cycleGraph_adj]; decide) (by rw [SimpleGraph.cycleGraph_adj]; decide)
    (by rw [SimpleGraph.cycleGraph_adj]; exact iff_of_true (by decide) had)
  exact h.2.false e
end

section
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- a non-empty set of vertices without a vertex joined to all others splits into two parts without edges between them -/
lemma TPset_of_no_path {S : Finset V} (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, G.Adj a b → G.Adj b c → G.Adj c d → a ≠ c → b ≠ d → ¬ G.Adj a c → ¬ G.Adj b d → False) : TPset G S := by
  intro T hT hne
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image T (fun u => (T.filter (G.Adj u)).card) hne
  by_cases huniv : ∀ v ∈ T, v ≠ r → G.Adj r v
  · exact Or.inl ⟨r, hr, huniv⟩
  right
  by_contra hcon
  push Not at huniv hcon
  obtain ⟨x, hx, hxr, hxa⟩ := huniv
  obtain ⟨u, hu, z, hz, huz⟩ := hcon (T.filter fun v => v = r ∨ G.Adj r v) (T.filter fun v => ¬ (v = r ∨ G.Adj r v)) ⟨r, by simp [hr]⟩ ⟨x, by simp [hx, hxr, hxa]⟩
    (Finset.disjoint_filter_filter_not _ _ _) (Finset.filter_union_filter_not_eq _ _)
  obtain ⟨hzT, hz⟩ := Finset.mem_filter.1 hz
  push Not at hz
  obtain ⟨huT, hu⟩ := Finset.mem_filter.1 hu
  have hru : G.Adj r u := by
    rcases hu with rfl | hu
    · exact absurd huz hz.2
    · exact hu
  -- a neighbour `w` of `r` that is not a neighbour of `u`
  have hw : ∃ w ∈ T, G.Adj r w ∧ w ≠ u ∧ ¬ G.Adj w u := by
    by_contra hno
    push Not at hno
    have sub : insert z (insert r ((T.filter (G.Adj r)).erase u)) ⊆ T.filter (G.Adj u) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_filter] at hw ⊢
      rcases hw with rfl | rfl | ⟨h1, h2, h3⟩
      · exact ⟨hzT, huz⟩
      · exact ⟨hr, hru.symm⟩
      · exact ⟨h2, (hno w h2 h3 h1).symm⟩
    have c1 := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem (by simp [hz.1, hz.2]), Finset.card_insert_of_notMem (by simp), Finset.card_erase_of_mem (by simp [huT, hru])] at c1
    have c2 := hmax u huT
    have c3 : 0 < (T.filter (G.Adj r)).card := Finset.card_pos.2 ⟨u, by simp [huT, hru]⟩
    omega
  obtain ⟨w, hwT, hrw, hwu, hwu'⟩ := hw
  exact h w (hT hwT) r (hT hr) u (hT huT) z (hT hzT) hrw.symm hru huz hwu hz.1.symm hwu' hz.2

/-- the inequality for all components gives `LE ≥ 2 τ` -/
lemma two_tau_of_Wset [DecidableEq G.ConnectedComponent] (h : ∀ (m : ℕ) (c : ℝ), (m : ℝ) - 1 < c → c ≤ m → 1 ≤ m → ∀ K : G.ConnectedComponent, Wset G 1 (1 - 1 / m) c (Finset.univ.filter fun v => G.connectedComponentMk v = K)) :
    2 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  haveI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  by_cases hE : ∃ u v, G.Adj u v
  swap
  · push Not at hE
    have : (Fintype.card V : ℝ) ≤ G.indepNum := by
      have : G.IsIndepSet ((Finset.univ : Finset V) : Set V) := fun x _ y _ _ => hE x y
      exact_mod_cast this.card_le_indepNum
    have := tn_nonneg (lapS G (2 * (G.edgeFinset.card : ℝ) / Fintype.card V))
    rw [lapEnergy_eq_tn]; linarith
  obtain ⟨u, v, huv⟩ := hE
  have c0 : 0 < 2 * (G.edgeFinset.card : ℝ) / Fintype.card V := by
    have e : 0 < G.edgeFinset.card := Finset.card_pos.2 ⟨s(u, v), by simpa using huv⟩
    have n : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨u⟩
    positivity
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈2 * (G.edgeFinset.card : ℝ) / Fintype.card V⌉₊ := ⟨_, rfl⟩
  have m1 : 1 ≤ m := by rw [hm]; exact Nat.ceil_pos.2 c0
  have hm1 : (m : ℝ) - 1 < 2 * (G.edgeFinset.card : ℝ) / Fintype.card V := by have := Nat.ceil_lt_add_one c0.le; rw [← hm] at this; linarith
  have hm2 : 2 * (G.edgeFinset.card : ℝ) / Fintype.card V ≤ m := by rw [hm]; exact Nat.le_ceil _
  have := lapEnergy_ge_of_Wset (G := G) (a := 1) (b := 1 - 1 / m) zero_le_one ?_
  · simpa using this
  exact Wset.univ fun K => h m _ hm1 hm2 m1 K

/-- split and trivially perfect components satisfy the inequality -/
lemma Wset_split_or_tp [DecidableEq G.ConnectedComponent] {m : ℕ} {c : ℝ} (hm1 : (m : ℝ) - 1 < c) (hm2 : c ≤ m) (m1 : 1 ≤ m) (K : G.ConnectedComponent)
    (h : IsSplitGraph K.toSimpleGraph ∨ IsTriviallyPerfect K.toSimpleGraph) : Wset G 1 (1 - 1 / m) c (Finset.univ.filter fun v => G.connectedComponentMk v = K) := by
  classical
  set S := Finset.univ.filter fun v => G.connectedComponentMk v = K with hS
  have mS : ∀ v, v ∈ S ↔ v ∈ K.supp := fun v => by simp [hS, SimpleGraph.ConnectedComponent.mem_supp_iff]
  have Sne : S.Nonempty := by obtain ⟨v, hv⟩ := K.nonempty_supp; exact ⟨v, (mS v).2 hv⟩
  have adj : ∀ (x y : V) (hx : x ∈ S) (hy : y ∈ S), K.toSimpleGraph.Adj ⟨x, (mS x).1 hx⟩ ⟨y, (mS y).1 hy⟩ ↔ G.Adj x y := fun x y hx hy => Iff.rfl
  rcases h with hsp | htp
  · obtain ⟨A, hA, hB⟩ := hsp
    -- a largest clique with independent complement
    let good : Finset V → Prop := fun T => T ⊆ S ∧ G.IsClique (T : Set V) ∧ G.IsIndepSet ((S \ T : Finset V) : Set V)
    have ex : ∃ T, good T := by
      refine ⟨S.filter fun v => ∃ h : v ∈ K.supp, (⟨v, h⟩ : K.supp) ∈ A, Finset.filter_subset _ _, ?_, ?_⟩
      · intro x hx y hy hxy
        obtain ⟨-, hx', hxA⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
        obtain ⟨-, hy', hyA⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
        exact hA hxA hyA fun h => hxy (congrArg Subtype.val h)
      · intro x hx y hy hxy hadj
        obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 (Finset.mem_coe.1 hx)
        obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.1 (Finset.mem_coe.1 hy)
        refine hB (x := ⟨x, (mS x).1 hx1⟩) (fun h => hx2 (Finset.mem_filter.2 ⟨hx1, _, h⟩)) (y := ⟨y, (mS y).1 hy1⟩) (fun h => hy2 (Finset.mem_filter.2 ⟨hy1, _, h⟩)) (fun h => hxy (congrArg Subtype.val h)) hadj
    obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image (Finset.univ.filter good) Finset.card (by obtain ⟨T, hT⟩ := ex; exact ⟨T, by simpa using hT⟩)
    obtain ⟨-, hTS, hTc, hTi⟩ := Finset.mem_filter.1 hT
    have hSU : S = T ∪ (S \ T) := (Finset.union_sdiff_of_subset hTS).symm
    -- no vertex outside is joined to all of `T`
    have hI2 : ∀ i ∈ S \ T, ∃ v ∈ T, ¬ G.Adj i v := by
      intro i hi
      by_contra hno; push Not at hno
      obtain ⟨hi1, hi2⟩ := Finset.mem_sdiff.1 hi
      have : good (insert i T) := by
        refine ⟨Finset.insert_subset hi1 hTS, ?_, fun x hx y hy hxy => hTi (Finset.mem_coe.2 ?_) (Finset.mem_coe.2 ?_) hxy⟩
        · rw [Finset.coe_insert]
          exact hTc.insert fun b hb _ => hno b hb
        · have := Finset.mem_sdiff.1 (Finset.mem_coe.1 hx); exact Finset.mem_sdiff.2 ⟨this.1, fun h => this.2 (Finset.mem_insert_of_mem h)⟩
        · have := Finset.mem_sdiff.1 (Finset.mem_coe.1 hy); exact Finset.mem_sdiff.2 ⟨this.1, fun h => this.2 (Finset.mem_insert_of_mem h)⟩
      have := hmax _ (by simpa using this)
      rw [Finset.card_insert_of_notMem hi2] at this; omega
    have Tne : T.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      obtain ⟨v, hv⟩ := Sne
      obtain ⟨w, hw, -⟩ := hI2 v (by rw [h]; simpa using hv)
      rw [h] at hw; simp at hw
    -- every vertex outside has a neighbour in `T`
    have hI1 : ∀ i ∈ S \ T, ∃ v ∈ T, G.Adj i v := by
      intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_sdiff.1 hi
      obtain ⟨t, ht⟩ := Tne
      have r : G.Reachable i t := by
        have h1 := (Finset.mem_filter.1 hi1).2; have h2 := (Finset.mem_filter.1 (hTS ht)).2
        exact SimpleGraph.ConnectedComponent.exact (h1.trans h2.symm)
      obtain ⟨p⟩ := r
      cases p with
      | nil => exact absurd ht hi2
      | @cons _ w _ h p =>
        have hw : w ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 ⊢
          rw [← hi1]; exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h).symm
        refine ⟨w, ?_, h⟩
        by_contra hwT
        exact hTi hi (Finset.mem_sdiff.2 ⟨hw, hwT⟩) h.ne h
    rw [hSU]
    exact Wset_of_split hm1 hm2 m1 Finset.disjoint_sdiff Tne hTc hTi hI1 hI2
  · refine Wset_of_TP hm1 hm2 m1 Sne (TPset_of_no_path fun a ha b hb c hc d hd h1 h2 h3 nac nbd hac hbd => ?_)
    exact htp.no_path (H := K.toSimpleGraph) ((adj a b ha hb).2 h1) ((adj b c hb hc).2 h2) ((adj c d hc hd).2 h3)
      (fun h => nac (congrArg Subtype.val h)) (fun h => nbd (congrArg Subtype.val h)) (fun h => hac ((adj a c ha hc).1 h)) (fun h => hbd ((adj b d hb hd).1 h))
/-- **LE(G) ≥ 2 τ(G) if every component of `G` is a split graph or a trivially perfect graph.** -/
theorem lapEnergy_ge_two_tau_of_split_or_trivPerf (h : ∀ K : G.ConnectedComponent, IsSplitGraph K.toSimpleGraph ∨ IsTriviallyPerfect K.toSimpleGraph) :
    2 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  classical
  exact two_tau_of_Wset fun m c h1 h2 m1 K => Wset_split_or_tp h1 h2 m1 K (h K)
end
end LapEnergy
#print axioms LapEnergy.lapEnergy_ge_two_tau_of_split_or_trivPerf
