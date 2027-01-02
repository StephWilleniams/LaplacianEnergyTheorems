/- The number `|V| - α(G)` used in all statements is the vertex cover number. -/
import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

universe u
namespace LapEnergy
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- the complement of an independent set is a vertex cover, and conversely -/
lemma cover_iff (C : Finset V) : G.IsVertexCover (C : Set V) ↔ G.IsIndepSet ((Cᶜ : Finset V) : Set V) := by
  rw [Finset.coe_compl, SimpleGraph.isIndepSet_compl_iff_isVertexCover]

/-- **`|V| - α(G)` is the least number of vertices of a vertex cover of `G`.** -/
theorem card_sub_indepNum_isLeast :
    IsLeast {k : ℕ | ∃ C : Finset V, (∀ a b, G.Adj a b → a ∈ C ∨ b ∈ C) ∧ C.card = k} (Fintype.card V - G.indepNum) := by
  constructor
  · obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
    refine ⟨Iᶜ, fun a b hab => ?_, by rw [Finset.card_compl, hI.card_eq]⟩
    by_contra hc
    push Not at hc
    simp only [Finset.mem_compl, not_not] at hc
    exact hI.isIndepSet hc.1 hc.2 hab.ne hab
  · rintro k ⟨C, hC, rfl⟩
    have h : G.IsIndepSet ((Cᶜ : Finset V) : Set V) := (cover_iff G C).1 fun a b hab => by simpa using hC a b hab
    have := h.card_le_indepNum
    rw [Finset.card_compl] at this; omega

/-- The same with Mathlib's vertex cover number (which has values in `ℕ∞`). -/
theorem vertexCoverNum_eq : G.vertexCoverNum = ((Fintype.card V - G.indepNum : ℕ) : ℕ∞) := by
  obtain ⟨⟨C, hC, hcard⟩, hle⟩ := card_sub_indepNum_isLeast G
  refine le_antisymm ?_ ?_
  · have h : G.IsVertexCover (C : Set V) := fun a b hab => by simpa using hC a b hab
    have := h.vertexCoverNum_le
    rwa [Set.encard_coe_eq_coe_finsetCard, hcard] at this
  · obtain ⟨S, hS, hcov⟩ := G.vertexCoverNum_exists
    classical
    have e : (S.toFinset : Set V) = S := by simp
    rw [← hS, ← e, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast hle ⟨S.toFinset, fun a b hab => by simpa using hcov hab, rfl⟩
end LapEnergy
