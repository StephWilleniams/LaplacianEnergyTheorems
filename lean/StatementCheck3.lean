/-
Third audit (Fable), 1 January 2027: the statements of SmallDegree, FractionalConst, BaseEquality, Examples3 and FracCoverEq,
restated with the definitions of `StatementCheck2.lean` (namespace `Audit2`: `tauN` is the least size of a vertex cover, `lapE`, `sigE`, `adjE`
are the energies, `tauF` is the fractional vertex cover number without the bound `x ≤ 1`) and derived from the project's theorems.
-/
import StatementCheck2
import SmallDegree
import FractionalConst
import BaseEquality
import Examples3
import FracCoverEq

universe uB
open Matrix Finset

namespace Audit3
open LapEnergy Audit2

section general
variable {V : Type uB} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]

/-! ### Theorem `thm:small` -/
theorem small (h : meanDeg G ≤ 59 / 10 ∨ (604 / 100 ≤ meanDeg G ∧ meanDeg G ≤ 682 / 100) ∨ (707 / 100 ≤ meanDeg G ∧ meanDeg G ≤ 777 / 100) ∨
    (809 / 100 ≤ meanDeg G ∧ meanDeg G ≤ 874 / 100) ∨ (91 / 10 ≤ meanDeg G ∧ meanDeg G ≤ 971 / 100) ∨
    (1011 / 100 ≤ meanDeg G ∧ meanDeg G ≤ 1068 / 100)) : 8 / 5 * (tauN G : ℝ) ≤ lapE G := by
  rw [← tau_eq]
  refine lapEnergy_ge_small_meanDegree G (c := meanDeg G) rfl ?_
  rcases h with h | h | h | h | h | h
  · left; exact h.trans (by norm_num)
  · right; left; exact ⟨le_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩
  · right; right; left; exact ⟨le_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩
  · right; right; right; left; exact ⟨le_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩
  · right; right; right; right; left; exact ⟨le_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩
  · right; right; right; right; right; exact ⟨le_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩

/-! ### The constants 41/25 and 3/2 after Theorem `thm:fractional` -/
/-- the fractional part of the average degree -/
noncomputable def frac : ℝ := meanDeg G - (⌊meanDeg G⌋ : ℝ)

theorem c4125 (h1 : 11 / 32 ≤ frac G) (h2 : frac G ≤ 13 / 32) : 41 / 25 * (tauN G : ℝ) ≤ lapE G := by
  rw [← tau_eq]; exact lapEnergy_ge_41_25_of_fract G h1 h2
theorem c32 (h1 : 9 / 32 ≤ frac G) (h2 : frac G ≤ 43 / 64) : 3 / 2 * (tauN G : ℝ) ≤ lapE G := by
  rw [← tau_eq]; exact lapEnergy_ge_3_2_of_fract G h1 h2
/-- the two statements for the signless Laplacian energy are in Lean too; the paper does not mention them -/
theorem c4125Q (h1 : 19 / 32 ≤ frac G) (h2 : frac G ≤ 21 / 32) : 41 / 25 * (tauN G : ℝ) ≤ sigE G := by
  rw [← tau_eq]; exact signlessEnergy_ge_41_25_of_fract G h1 h2
theorem c32Q (h1 : 21 / 64 ≤ frac G) (h2 : frac G ≤ 23 / 32) : 3 / 2 * (tauN G : ℝ) ≤ sigE G := by
  rw [← tau_eq]; exact signlessEnergy_ge_3_2_of_fract G h1 h2

/-! ### Equality in Lemma `lem:base` -/
/-- disjoint edges: every vertex has exactly one neighbour; `p = 1`, so the matrix is `I - A` -/
theorem base_eq (h1 : ∀ v, ∃ w, G.Adj v w ∧ ∀ w', G.Adj v w' → w' = w) (hH : ((1 : _root_.Matrix V V ℝ) - G.adjMatrix ℝ).IsHermitian) :
    (tauN G : ℝ) = (Fintype.card V : ℝ) / 6 + 1 / 3 * ∑ i, max (hH.eigenvalues i) 0 + 2 * ∑ i, max (-hH.eigenvalues i) 0 := by
  have hd : ∀ v, G.degree v = 1 := fun v => by
    obtain ⟨w, hw, hu⟩ := h1 v
    refine le_antisymm ((deg_le_one_iff G v).2 fun a b ha hb => (hu a ha).trans (hu b hb).symm) ((G.degree_pos_iff_exists_adj v).2 ⟨w, hw⟩)
  have e : (diagonal fun _ => (1 : ℝ)) - G.adjMatrix ℝ = (1 : _root_.Matrix V V ℝ) - G.adjMatrix ℝ := by rw [Matrix.diagonal_one]
  have key : ∀ (X : _root_.Matrix V V ℝ) (hX : X.IsHermitian), X = (1 : _root_.Matrix V V ℝ) - G.adjMatrix ℝ →
      (Fintype.card V : ℝ) - G.indepNum = (Fintype.card V : ℝ) / 6 + 1 / 3 * ∑ i, max (hX.eigenvalues i) 0 + 2 * ∑ i, max (-hX.eigenvalues i) 0 →
      (tauN G : ℝ) = (Fintype.card V : ℝ) / 6 + 1 / 3 * ∑ i, max (hH.eigenvalues i) 0 + 2 * ∑ i, max (-hH.eigenvalues i) 0 := by
    rintro X hX rfl h; rw [← tau_eq]; exact h
  exact key _ (e ▸ hH) e (lemmaB_eq G hd (e ▸ hH)).1

/-! ### `τ_f = τ` if the vertex cover number is the matching number -/
theorem tauF_eq_tau {S : Finset V} {σ : V → V} (hS : IsMatchingOn G S σ) (hτ : 2 * tauN G ≤ S.card) : tauF G = (tauN G : ℝ) := by
  obtain ⟨M, hM, hv⟩ := matching_subgraph G hS
  rw [← tauF_eq, ← tau_eq]
  refine fracCoverNum_eq_tau_of_matching G M hM ?_
  rw [hv, Set.ncard_coe_finset, tau_eq]; exact_mod_cast hτ
theorem tauF_le_tau : tauF G ≤ (tauN G : ℝ) := by
  rw [← tauF_eq, ← tau_eq]; exact fracCoverNum_le_tau G

/-! ### A graph with `LE < 2 τ` is a counterexample to `‖A‖_* ≤ LE` -/
theorem older_conjecture (h : lapE G < 2 * (tauN G : ℝ)) : lapE G < adjE G := by
  rw [← tau_eq] at h; exact energy_gt_of_lt G h
end general

/-! ### Examples -/
/-- four triangles and `C₁₂(2,3)`: maximum degree 4, `LE = 30`, `τ = 16`, ratio `15/8` -/
theorem exK3C12 : (∀ v, graphK3C12.degree v ≤ 4) ∧ lapE graphK3C12 = 30 ∧ (tauN graphK3C12 : ℝ) = 16 ∧ lapE graphK3C12 = 15 / 8 * (tauN graphK3C12 : ℝ) := by
  obtain ⟨h1, -, h3, h4⟩ := K3C12_example
  rw [tau_eq] at h4
  exact ⟨h1, h3, h4, by rw [h4]; exact h3.trans (by norm_num)⟩
/-- `circ12` is the circulant graph with jumps 2 and 3, and `wagner` the one on 8 vertices with jumps 1 and 4 -/
theorem circ12_adj : ∀ u v : Fin 12, circ12.Adj u v ↔ ((u.val + 2) % 12 = v.val ∨ (v.val + 2) % 12 = u.val ∨ (u.val + 3) % 12 = v.val ∨ (v.val + 3) % 12 = u.val) := by decide
theorem wagner_adj : ∀ u v : Fin 8, wagner.Adj u v ↔ ((u.val + 1) % 8 = v.val ∨ (v.val + 1) % 8 = u.val ∨ (u.val + 4) % 8 = v.val) := by decide

/-- maximum degree 3: ratios below `16 √15 - 60 + ε` -/
theorem maxdeg3 (ε : ℝ) (hε : 0 < ε) : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : _root_.SimpleGraph V) (_ : DecidableRel G.Adj),
    (∀ v, G.degree v ≤ 3) ∧ 0 < tauN G ∧ lapE G < (16 * Real.sqrt 15 - 60 + ε) * (tauN G : ℝ) := by
  obtain ⟨V, i1, i2, G, i3, h1, ⟨v, hv⟩, h3⟩ := maxDegree_three_limit ε hε
  refine ⟨V, i1, i2, G, i3, h1, ?_, by rw [← tau_eq]; exact h3⟩
  obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).1 (by omega)
  have := indepNum_lt_card hw
  have e := tau_eq G
  have : (0 : ℝ) < (tauN G : ℝ) := by rw [← e]; exact sub_pos.2 (by exact_mod_cast this)
  exact_mod_cast this

/-- after Theorem `thm:limit`, with `s = 2k`: average degree `s`, `LE = 6 s`, `τ = (7/2) s - 2` -/
theorem exH2Ks (k : ℕ) (hk : 0 < k) :
    meanDeg (graphH k ⊕g copies (Fin 2) (⊤ : _root_.SimpleGraph (Fin (2 * k)))) = 2 * k ∧
    lapE (graphH k ⊕g copies (Fin 2) (⊤ : _root_.SimpleGraph (Fin (2 * k)))) = 6 * (2 * k) ∧
    (tauN (graphH k ⊕g copies (Fin 2) (⊤ : _root_.SimpleGraph (Fin (2 * k)))) : ℝ) = 7 / 2 * (2 * k) - 2 := by
  obtain ⟨h1, h2, h3⟩ := H2Ks_example hk
  rw [tau_eq] at h3
  exact ⟨h1, h2, h3⟩
/-- `graphH k` is `K_{2k,2k}` with a perfect matching added in each side -/
theorem graphH_adj (k : ℕ) (u v : Bool × Fin k × Bool) :
    (graphH k).Adj u v ↔ (u.1 ≠ v.1 ∨ (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2 ≠ v.2.2)) := by
  change (u.1 ≠ v.1 ∨ (u.2.1 = v.2.1 ∧ u.2.2 ≠ v.2.2)) ↔ _
  by_cases h : u.1 = v.1 <;> simp [h]

/-- equality in Proposition `prop:cubic` for the graph of the 27 lines, `δ = 1` -/
theorem cubic_eq : (∀ v, gq24.degree v = 10) ∧
    (let s : ℝ := 1 / (Fintype.card Line : ℝ) * ∑ i, max ((Aherm gq24).eigenvalues i - 1) 0
     s ≤ 1 / 2 ∧ (10 : ℝ) * (1 - s) * (1 - 2 * s) = 1 * (1 + s) * (1 + 2 * s)) := by
  obtain ⟨s, hs, h1, h2, h3⟩ := regular_cubic_eq
  refine ⟨h2, ?_⟩
  intro s'
  have : s' = s := hs.symm
  rw [this]; exact ⟨h1, by exact_mod_cast h3⟩

/-- equality in Question 3 for `P = I`: `tr (I - A)^+ = (6/5) τ + (4/5) n - (2/5) n` -/
theorem q3_gq (hH : ((1 : _root_.Matrix Line Line ℝ) - gq24.adjMatrix ℝ).IsHermitian) :
    ∑ i, max (hH.eigenvalues i) 0 = 6 / 5 * (tauN gq24 : ℝ) + 4 / 5 * (Fintype.card Line : ℝ) - 2 / 5 * (Fintype.card Line : ℝ) := by
  have h := (question3_eq_gq hH).1
  rw [tau_eq, Matrix.trace_one] at h; exact h
theorem q3_K2 (hH : ((1 : _root_.Matrix (Fin 2) (Fin 2) ℝ) - (⊤ : _root_.SimpleGraph (Fin 2)).adjMatrix ℝ).IsHermitian) :
    ∑ i, max (hH.eigenvalues i) 0 = 6 / 5 * (tauN (⊤ : _root_.SimpleGraph (Fin 2)) : ℝ) + 4 / 5 * (Fintype.card (Fin 2) : ℝ) - 2 / 5 * (Fintype.card (Fin 2) : ℝ) := by
  have h := (question3_eq_K2 hH).1
  rw [tau_eq, Matrix.trace_one] at h; exact h

/-- complete graphs are split graphs with `LE = 2 τ`, and `τ = n - 1` -/
theorem split_two (n : ℕ) (hn : 0 < n) : Split (⊤ : _root_.SimpleGraph (Fin n)) ∧ lapE (⊤ : _root_.SimpleGraph (Fin n)) = 2 * (tauN (⊤ : _root_.SimpleGraph (Fin n)) : ℝ) ∧
    (tauN (⊤ : _root_.SimpleGraph (Fin n)) : ℝ) = n - 1 := by
  obtain ⟨h1, h2, h3⟩ := split_best n hn
  rw [tau_eq] at h2 h3
  exact ⟨split_iff.1 h1, h2, h3⟩
end Audit3

#print axioms Audit3.small
#print axioms Audit3.c4125
#print axioms Audit3.c32
#print axioms Audit3.c4125Q
#print axioms Audit3.c32Q
#print axioms Audit3.base_eq
#print axioms Audit3.tauF_eq_tau
#print axioms Audit3.tauF_le_tau
#print axioms Audit3.older_conjecture
#print axioms Audit3.exK3C12
#print axioms Audit3.maxdeg3
#print axioms Audit3.exH2Ks
#print axioms Audit3.cubic_eq
#print axioms Audit3.q3_gq
#print axioms Audit3.q3_K2
#print axioms Audit3.split_two
