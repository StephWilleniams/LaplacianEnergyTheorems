import Mathlib
open SimpleGraph
/-- Gallai: for a finite graph, Mathlib's vertex cover number equals `card V - indepNum`. -/
theorem LapEnergy.vertexCoverNum_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.vertexCoverNum = ((Fintype.card V - G.indepNum : ℕ) : ℕ∞) := by
  classical
  apply le_antisymm
  · obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    have hc : G.IsVertexCover ((s : Set V)ᶜ) := isVertexCover_compl.2 hs.isIndepSet
    refine hc.vertexCoverNum_le.trans (le_of_eq ?_)
    rw [← Finset.coe_compl, Set.encard_coe_eq_coe_finsetCard, Finset.card_compl, hs.card_eq]
  · obtain ⟨c, hcard, hc⟩ := vertexCoverNum_exists G
    rw [← hcard]
    have hfin : c.Finite := Set.toFinite c
    have hi : G.IsIndepSet (((hfin.toFinset)ᶜ : Finset V) : Set V) := by
      rw [Finset.coe_compl, Set.Finite.coe_toFinset]; exact isIndepSet_compl_iff_isVertexCover.2 hc
    have h1 := hi.card_le_indepNum
    rw [Finset.card_compl] at h1
    have h2 : c.encard = (hfin.toFinset.card : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
    rw [h2]
    have h3 : hfin.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
    exact_mod_cast (by omega : Fintype.card V - G.indepNum ≤ hfin.toFinset.card)
#print axioms LapEnergy.vertexCoverNum_eq
