/-
The fractional-part theorem with other constants:
LE(G) ≥ (41/25) τ(G) if the mean degree has fractional part in [11/32, 13/32], and LE(G) ≥ (3/2) τ(G) if it is in [9/32, 43/64].
The same proof as in Fractional.lean, with other certificates.
-/
import FcL2
import Fractional
import FracC.S0
import FracC.S1
import FracC.S3
import FracC.S4
import FracC.S5
import FracC.S6
import FracC.S7
import FracC.S8

open Finset Matrix
open EdgeC
open Kron

universe u

namespace LapEnergy

/-- Every φ in [11/32, 13/32] lies in a certified strip for the constant 41/25. -/
lemma exists_strip_41 {φ : ℝ} (h1 : 11 / 32 ≤ φ) (h2 : φ ≤ 13 / 32) : ∃ s : Strip, Good s ∧ s.Ac = 820 ∧ InI φ s.phi := by
  rcases le_total φ (12 / 32) with h | h
  · exact ⟨_, S0.good, rfl, by show _ ≤ φ * _; push_cast [S0.s]; linarith, by show φ * _ ≤ _; push_cast [S0.s]; linarith⟩
  · exact ⟨_, S1.good, rfl, by show _ ≤ φ * _; push_cast [S1.s]; linarith, by show φ * _ ≤ _; push_cast [S1.s]; linarith⟩

/-- Every φ in [1/2, 43/64] lies in a certified strip for the constant 3/2. -/
lemma exists_strip_32 {φ : ℝ} (h1 : 1 / 2 ≤ φ) (h2 : φ ≤ 43 / 64) : ∃ s : Strip, Good s ∧ s.Ac = 750 ∧ InI φ s.phi := by
  rcases le_total φ (17 / 32) with h3 | h3
  · exact ⟨_, S3.good, rfl, by show _ ≤ φ * _; push_cast [S3.s]; linarith, by show φ * _ ≤ _; push_cast [S3.s]; linarith⟩
  rcases le_total φ (18 / 32) with h4 | h4
  · exact ⟨_, S4.good, rfl, by show _ ≤ φ * _; push_cast [S4.s]; linarith, by show φ * _ ≤ _; push_cast [S4.s]; linarith⟩
  rcases le_total φ (19 / 32) with h5 | h5
  · exact ⟨_, S5.good, rfl, by show _ ≤ φ * _; push_cast [S5.s]; linarith, by show φ * _ ≤ _; push_cast [S5.s]; linarith⟩
  rcases le_total φ (20 / 32) with h6 | h6
  · exact ⟨_, S6.good, rfl, by show _ ≤ φ * _; push_cast [S6.s]; linarith, by show φ * _ ≤ _; push_cast [S6.s]; linarith⟩
  rcases le_total φ (21 / 32) with h7 | h7
  · exact ⟨_, S7.good, rfl, by show _ ≤ φ * _; push_cast [S7.s]; linarith, by show φ * _ ≤ _; push_cast [S7.s]; linarith⟩
  · exact ⟨_, S8.good, rfl, by show _ ≤ φ * _; push_cast [S8.s]; linarith, by show φ * _ ≤ _; push_cast [S8.s]; linarith⟩

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- one certified strip, Laplacian energy -/
theorem lapEnergy_of_strip {s : Strip} (hs : Good s) (hA : 0 ≤ s.Ac) (hφ : InI (Int.fract (2 * (G.edgeFinset.card : ℝ) / Fintype.card V)) s.phi) :
    2 * (s.Ac / 1000) * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  set c : ℝ := 2 * (G.edgeFinset.card : ℝ) / Fintype.card V with hc
  obtain ⟨M, N, hM, hN, hMN, hX, tM, tN, -⟩ := parts (G.isHermitian_lapMatrix ℝ) c
  have hX2 : M - N = diagonal (fun u => (G.degree u : ℝ) - c) - G.adjMatrix ℝ := by
    rw [hX]; ext a b
    by_cases h : a = b <;> simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, h]
  obtain ⟨I, hI, h⟩ := fracL hs hφ _ V G _ rfl (fun v => ⟨(G.degree v : ℤ) - ⌊c⌋, by
    rw [Int.fract]; push_cast; ring⟩) M N ⟨hM, hN, hMN, hX2⟩
  have hα : (I.card : ℝ) ≤ G.indepNum := by exact_mod_cast hI.card_le_indepNum
  have htr : M.trace - N.trace = 0 := by
    rw [← Matrix.trace_sub, hX2, Matrix.trace_sub, Matrix.trace_diagonal, sum_shift G]; simp
  rw [sum_shift G] at h
  have hE : lapEnergy G = M.trace + N.trace := by
    rw [tM, tN, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => abs_split _ _
  have a0 : (0 : ℝ) ≤ s.Ac / 1000 := div_nonneg (by exact_mod_cast hA) (by norm_num)
  have := mul_le_mul_of_nonneg_left hα a0
  rw [hE]; linarith

/-- one certified strip, signless Laplacian energy -/
theorem signlessEnergy_of_strip {s : Strip} (hs : Good s) (hA : 0 ≤ s.Ac) (hφ : InI (1 - Int.fract (2 * (G.edgeFinset.card : ℝ) / Fintype.card V)) s.phi) :
    2 * (s.Ac / 1000) * ((Fintype.card V : ℝ) - G.indepNum) ≤ signlessEnergy G := by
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
  obtain ⟨I, hI, h⟩ := fracL hs hφ _ V G _ rfl (fun v => ⟨⌊c⌋ + 1 - (G.degree v : ℤ), by
    rw [Int.fract]; push_cast; ring⟩) N M ⟨hN, hM, hNM, hX2⟩
  have hα : (I.card : ℝ) ≤ G.indepNum := by exact_mod_cast hI.card_le_indepNum
  have htr : N.trace - M.trace = 0 := by
    rw [← Matrix.trace_sub, hX2, Matrix.trace_sub, Matrix.trace_diagonal, h0]; simp
  rw [h0] at h
  have hE : signlessEnergy G = M.trace + N.trace := by
    rw [tM, tN, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => abs_split _ _
  have a0 : (0 : ℝ) ≤ s.Ac / 1000 := div_nonneg (by exact_mod_cast hA) (by norm_num)
  have := mul_le_mul_of_nonneg_left hα a0
  rw [hE]; linarith

/-- `τ(G) = |V| - α(G)` is not negative -/
lemma tau_nn : 0 ≤ (Fintype.card V : ℝ) - G.indepNum := by
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have := hI.card_eq ▸ Finset.card_le_univ I
  have : (G.indepNum : ℝ) ≤ Fintype.card V := by exact_mod_cast this
  linarith

/-- **Constant 41/25.** Let `2m/n` be the mean degree of `G`. If its fractional part is between `11/32` and `13/32`, then
`LE(G) ≥ (41/25) (n - α(G)) = (41/25) τ(G)`. No other condition on `G`. -/
theorem lapEnergy_ge_41_25_of_fract (h1 : 11 / 32 ≤ Int.fract (2 * (G.edgeFinset.card : ℝ) / Fintype.card V))
    (h2 : Int.fract (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) ≤ 13 / 32) :
    41 / 25 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  obtain ⟨s, hs, e, hφ⟩ := exists_strip_41 h1 h2
  have := lapEnergy_of_strip G hs (by rw [e]; norm_num) hφ
  rw [e] at this; norm_num at this ⊢; linarith

/-- **Constant 3/2.** If the fractional part of the mean degree `2m/n` is between `9/32` and `43/64`, then
`LE(G) ≥ (3/2) (n - α(G)) = (3/2) τ(G)`. No other condition on `G`. (Up to `1/2` this follows from `lapEnergy_ge_of_fract`.) -/
theorem lapEnergy_ge_3_2_of_fract (h1 : 9 / 32 ≤ Int.fract (2 * (G.edgeFinset.card : ℝ) / Fintype.card V))
    (h2 : Int.fract (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) ≤ 43 / 64) :
    3 / 2 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  rcases le_total (Int.fract (2 * (G.edgeFinset.card : ℝ) / Fintype.card V)) (1 / 2) with h | h
  · have := lapEnergy_ge_of_fract G h1 h
    linarith [tau_nn G]
  · obtain ⟨s, hs, e, hφ⟩ := exists_strip_32 h h2
    have := lapEnergy_of_strip G hs (by rw [e]; norm_num) hφ
    rw [e] at this; norm_num at this ⊢; linarith

/-- The mirror statement for the signless Laplacian energy: constant 41/25 for fractional part in `[19/32, 21/32]`. -/
theorem signlessEnergy_ge_41_25_of_fract (h1 : 19 / 32 ≤ Int.fract (2 * (G.edgeFinset.card : ℝ) / Fintype.card V))
    (h2 : Int.fract (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) ≤ 21 / 32) :
    41 / 25 * ((Fintype.card V : ℝ) - G.indepNum) ≤ signlessEnergy G := by
  obtain ⟨s, hs, e, hφ⟩ := exists_strip_41 (φ := 1 - Int.fract (2 * (G.edgeFinset.card : ℝ) / Fintype.card V)) (by linarith) (by linarith)
  have := signlessEnergy_of_strip G hs (by rw [e]; norm_num) hφ
  rw [e] at this; norm_num at this ⊢; linarith

/-- The mirror statement for the signless Laplacian energy: constant 3/2 for fractional part in `[21/64, 23/32]`. -/
theorem signlessEnergy_ge_3_2_of_fract (h1 : 21 / 64 ≤ Int.fract (2 * (G.edgeFinset.card : ℝ) / Fintype.card V))
    (h2 : Int.fract (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) ≤ 23 / 32) :
    3 / 2 * ((Fintype.card V : ℝ) - G.indepNum) ≤ signlessEnergy G := by
  rcases le_total (Int.fract (2 * (G.edgeFinset.card : ℝ) / Fintype.card V)) (1 / 2) with h | h
  · obtain ⟨s, hs, e, hφ⟩ := exists_strip_32 (φ := 1 - Int.fract (2 * (G.edgeFinset.card : ℝ) / Fintype.card V)) (by linarith) (by linarith)
    have := signlessEnergy_of_strip G hs (by rw [e]; norm_num) hφ
    rw [e] at this; norm_num at this ⊢; linarith
  · have := signlessEnergy_ge_of_fract G h h2
    linarith [tau_nn G]

end LapEnergy
#print axioms LapEnergy.lapEnergy_ge_41_25_of_fract
#print axioms LapEnergy.lapEnergy_ge_3_2_of_fract
#print axioms LapEnergy.signlessEnergy_ge_41_25_of_fract
#print axioms LapEnergy.signlessEnergy_ge_3_2_of_fract
