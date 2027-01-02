/- If the vertex cover number equals the matching number, then the fractional vertex cover number has the same value. -/
import FracCover

open Matrix Finset

universe u

namespace LapEnergy
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `τ_f(G) ≤ τ(G) = |V| - α(G)`: weight 0 on a largest independent set and 1 elsewhere. -/
theorem fracCoverNum_le_tau : fracCoverNum G ≤ (Fintype.card V : ℝ) - G.indepNum := by
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  refine (fracCoverNum_isLeast G).2 ⟨fun v => if v ∈ I then 0 else 1, ⟨fun v => by dsimp only; split_ifs <;> norm_num, fun u v h => ?_⟩, ?_⟩
  · by_cases hu : u ∈ I <;> by_cases hv : v ∈ I
    · exact absurd h (hI.isIndepSet hu hv h.ne)
    all_goals simp [hu, hv]
  · have : ∀ v, (if v ∈ I then (0 : ℝ) else 1) = 1 - if v ∈ I then 1 else 0 := fun v => by split_ifs <;> norm_num
    simp only [this, Finset.sum_sub_distrib]
    simp [hI.card_eq]

/-- **If some matching `M` of `G` covers at least `2 τ(G)` vertices** (that is, if the vertex cover number `τ(G) = |V| - α(G)` equals the matching number), **then
`τ_f(G) = τ(G)`.** -/
theorem fracCoverNum_eq_tau_of_matching (M : G.Subgraph) (hM : M.IsMatching)
    (hτ : 2 * ((Fintype.card V : ℝ) - G.indepNum) ≤ M.verts.ncard) : fracCoverNum G = (Fintype.card V : ℝ) - G.indepNum := by
  classical
  refine le_antisymm (fracCoverNum_le_tau G) ?_
  obtain ⟨x, hx, hs⟩ := (fracCoverNum_isLeast G).1
  have hM' : ∀ v, v ∈ M.verts → ∃ w, M.Adj v w ∧ ∀ y, M.Adj v y → y = w := fun v hv => hM hv
  choose! f hf huniq using hM'
  have := card_le_two_cover G hx M.verts.toFinset f (fun u hu => (hf u (by simpa using hu)).adj_sub) (fun u hu v hv huv => by
    have hu : u ∈ M.verts := by simpa using hu
    have hv : v ∈ M.verts := by simpa using hv
    have h1 := (hf u hu).symm
    have h2 := (hf v hv).symm
    rw [← huv] at h2
    have hfu : f u ∈ M.verts := h1.fst_mem
    rw [huniq _ hfu u h1, huniq _ hfu v h2])
  rw [Set.ncard_eq_toFinset_card'] at hτ
  rw [hs] at this
  linarith
end LapEnergy
#print axioms LapEnergy.fracCoverNum_eq_tau_of_matching
