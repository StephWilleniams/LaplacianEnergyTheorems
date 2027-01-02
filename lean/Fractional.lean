/-
LE(G) ≥ (8/5) τ(G) if the mean degree has fractional part in [9/32, 1/2],
QE(G) ≥ (8/5) τ(G) if the fractional part is in [1/2, 23/32].
-/
import Frac2
import Strips.S0
import Strips.S1
import Strips.S2
import Strips.S3
import Strips.S4
import Strips.S5
import Strips.S6

open Finset Matrix
open Edge2

universe u

namespace LapEnergy

/-- Every φ in [9/32, 1/2] lies in one of the seven certified strips. -/
lemma exists_strip {φ : ℝ} (h1 : 9 / 32 ≤ φ) (h2 : φ ≤ 1 / 2) : ∃ s : Strip, Good s ∧ InI φ s.phi := by
  have mk : ∀ (s : Strip), Good s → ∀ l u : ℤ, s.phi = ⟨l, u, 32⟩ → (l : ℝ) / 32 ≤ φ → φ ≤ (u : ℝ) / 32 →
      ∃ s : Strip, Good s ∧ InI φ s.phi := by
    intro s hs l u e a b
    refine ⟨s, hs, ?_⟩
    rw [e]
    constructor
    · show (l : ℝ) ≤ φ * ((32 : ℕ) : ℝ); push_cast; linarith
    · show φ * ((32 : ℕ) : ℝ) ≤ (u : ℝ); push_cast; linarith
  rcases le_total φ (10 / 32) with h | h
  · exact mk _ S0.good 9 10 rfl (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total φ (11 / 32) with h' | h'
  · exact mk _ S1.good 10 11 rfl (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total φ (12 / 32) with h | h
  · exact mk _ S2.good 11 12 rfl (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total φ (13 / 32) with h' | h'
  · exact mk _ S3.good 12 13 rfl (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total φ (14 / 32) with h | h
  · exact mk _ S4.good 13 14 rfl (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total φ (15 / 32) with h' | h'
  · exact mk _ S5.good 14 15 rfl (by push_cast; linarith) (by push_cast; linarith)
  · exact mk _ S6.good 15 16 rfl (by push_cast; linarith) (by push_cast; linarith)

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Fractional-part theorem, Laplacian energy.** Let `2m/n` be the mean degree of `G`. If its fractional part is
between `9/32` and `1/2`, then `LE(G) ≥ (8/5) (n - α(G)) = (8/5) τ(G)`. (`Int.fract x = x - ⌊x⌋`; `lapEnergy G` is
the sum of `|μ_i - 2m/n|` over the eigenvalues of Mathlib's Laplacian matrix; no other condition on `G`.) -/
theorem lapEnergy_ge_of_fract (h1 : 9 / 32 ≤ Int.fract (2 * (G.edgeFinset.card : ℝ) / Fintype.card V))
    (h2 : Int.fract (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) ≤ 1 / 2) :
    8 / 5 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  set c : ℝ := 2 * (G.edgeFinset.card : ℝ) / Fintype.card V with hc
  obtain ⟨M, N, hM, hN, hMN, hX, tM, tN, -⟩ := parts (G.isHermitian_lapMatrix ℝ) c
  have hX2 : M - N = diagonal (fun u => (G.degree u : ℝ) - c) - G.adjMatrix ℝ := by
    rw [hX]; ext a b
    by_cases h : a = b <;> simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, h]
  obtain ⟨s, hs, hφ⟩ := exists_strip h1 h2
  obtain ⟨I, hI, h⟩ := fracL hs hφ _ V G _ rfl (fun v => ⟨(G.degree v : ℤ) - ⌊c⌋, by
    rw [Int.fract]; push_cast; ring⟩) M N ⟨hM, hN, hMN, hX2⟩
  have hα : (I.card : ℝ) ≤ G.indepNum := by exact_mod_cast hI.card_le_indepNum
  have htr : M.trace - N.trace = 0 := by
    rw [← Matrix.trace_sub, hX2, Matrix.trace_sub, Matrix.trace_diagonal, sum_shift G]; simp
  rw [sum_shift G] at h
  have : lapEnergy G = M.trace + N.trace := by
    rw [tM, tN, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => abs_split _ _
  rw [this]; linarith

/-- **Fractional-part theorem, signless Laplacian energy.** If the fractional part of the mean degree `2m/n` is between
`1/2` and `23/32`, then `QE(G) ≥ (8/5) (n - α(G)) = (8/5) τ(G)`. -/
theorem signlessEnergy_ge_of_fract (h1 : 1 / 2 ≤ Int.fract (2 * (G.edgeFinset.card : ℝ) / Fintype.card V))
    (h2 : Int.fract (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) ≤ 23 / 32) :
    8 / 5 * ((Fintype.card V : ℝ) - G.indepNum) ≤ signlessEnergy G := by
  set c : ℝ := 2 * (G.edgeFinset.card : ℝ) / Fintype.card V with hc
  obtain ⟨M, N, hM, hN, hMN, hX, tM, tN, -⟩ := parts (signlessLap_herm G) c
  have hNM : N * M = 0 := by
    have := congrArg conjTranspose hMN
    rwa [conjTranspose_mul, hM.isHermitian.eq, hN.isHermitian.eq, conjTranspose_zero] at this
  have hX2 : N - M = diagonal (fun u => c - (G.degree u : ℝ)) - G.adjMatrix ℝ := by
    rw [← neg_sub M N, hX]; ext a b
    by_cases h : a = b <;> simp [signlessLap, SimpleGraph.degMatrix, h]
  have h0 : ∑ u, (c - (G.degree u : ℝ)) = 0 := by
    have := sum_shift G
    rw [← hc] at this
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← this]
    exact Finset.sum_congr rfl fun u _ => by ring
  obtain ⟨s, hs, hφ⟩ := exists_strip (φ := 1 - Int.fract c) (by linarith) (by linarith)
  obtain ⟨I, hI, h⟩ := fracL hs hφ _ V G _ rfl (fun v => ⟨⌊c⌋ + 1 - (G.degree v : ℤ), by
    rw [Int.fract]; push_cast; ring⟩) N M ⟨hN, hM, hNM, hX2⟩
  have hα : (I.card : ℝ) ≤ G.indepNum := by exact_mod_cast hI.card_le_indepNum
  have htr : N.trace - M.trace = 0 := by
    rw [← Matrix.trace_sub, hX2, Matrix.trace_sub, Matrix.trace_diagonal, h0]; simp
  rw [h0] at h
  have : signlessEnergy G = M.trace + N.trace := by
    rw [tM, tN, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => abs_split _ _
  rw [this]; linarith

/-- **The general inequality (L).** For φ ∈ [9/32, 1/2] there is `b ∈ (0,1)` such that for every finite graph `G` and all real
weights `p v ∈ ℤ - φ`, the sum of the positive eigenvalues of `diagonal p - A(G)` is at least `(4/5) τ(G) + b ∑ p`. -/
theorem posPart_ge_of_fract {φ : ℝ} (h1 : 9 / 32 ≤ φ) (h2 : φ ≤ 1 / 2) : ∃ b : ℝ, 0 < b ∧ b < 1 ∧
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ),
      (∀ v, ∃ j : ℤ, p v = j - φ) → ∀ hH : (diagonal p - G.adjMatrix ℝ).IsHermitian,
      4 / 5 * ((Fintype.card V : ℝ) - G.indepNum) + b * ∑ v, p v ≤ ∑ i, max (hH.eigenvalues i) 0 := by
  obtain ⟨s, hs, hφ⟩ := exists_strip h1 h2
  have sc := sc_of_static hs.st hφ
  refine ⟨s.B / 1000, by linarith [sc.b1], by linarith [sc.b2], ?_⟩
  intro V _ _ G _ p hp hH
  obtain ⟨M, N, hM, hN, hMN, hX, tM, -, -⟩ := parts hH 0
  rw [zero_smul, sub_zero] at hX
  obtain ⟨I, hI, h⟩ := fracL hs hφ _ V G p rfl hp M N ⟨hM, hN, hMN, hX⟩
  have hα : (I.card : ℝ) ≤ G.indepNum := by exact_mod_cast hI.card_le_indepNum
  simp only [sub_zero] at tM
  rw [← tM]; linarith

end LapEnergy
#print axioms LapEnergy.lapEnergy_ge_of_fract
#print axioms LapEnergy.signlessEnergy_ge_of_fract
#print axioms LapEnergy.posPart_ge_of_fract
