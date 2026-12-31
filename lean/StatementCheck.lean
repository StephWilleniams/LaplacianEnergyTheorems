import Mathlib
import FourThirds
import Sharp
import Graph18
import Graph54
import Fractional
import Universal
import LimitSharp
import Limit
import Bounded
import BoundedThree
import BaseLemma2

/-! Independent restatements, written outside the namespace `LapEnergy`, with my own definitions. -/
universe u
open Matrix Finset

namespace Audit
variable {V : Type u} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]

noncomputable def meanDeg : ℝ := 2 * ((G.edgeFinset.card : ℕ) : ℝ) / ((Fintype.card V : ℕ) : ℝ)
/-- tau = n - alpha -/
noncomputable def tau : ℝ := ((Fintype.card V : ℕ) : ℝ) - ((G.indepNum : ℕ) : ℝ)
/-- trace norm of a symmetric real matrix -/
noncomputable def tn (X : _root_.Matrix V V ℝ) (h : X.IsHermitian) : ℝ := ∑ i, |h.eigenvalues i|
noncomputable def LE : ℝ := ∑ i, |(G.isHermitian_lapMatrix ℝ).eigenvalues i - meanDeg G|
theorem Qherm : (G.degMatrix ℝ + G.adjMatrix ℝ).IsHermitian :=
  (G.isHermitian_degMatrix ℝ).add (G.isHermitian_adjMatrix ℝ)
noncomputable def QE : ℝ := ∑ i, |(Qherm G).eigenvalues i - meanDeg G|

example : LapEnergy.lapEnergy G = LE G := rfl
example : LapEnergy.signlessEnergy G = QE G := rfl
example : LapEnergy.signlessLap G = G.degMatrix ℝ + G.adjMatrix ℝ := rfl
example : G.lapMatrix ℝ = G.degMatrix ℝ - G.adjMatrix ℝ := rfl
example : G.degMatrix ℝ = diagonal fun v => (G.degree v : ℝ) := rfl
example (v w : V) : G.adjMatrix ℝ v w = if G.Adj v w then 1 else 0 := rfl

-- tau is a genuine nonneg quantity: indepNum ≤ card
example : 0 ≤ tau G := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  have : G.indepNum ≤ Fintype.card V := by rw [← hs.card_eq]; exact Finset.card_le_univ s
  unfold tau; exact sub_nonneg.2 (by exact_mod_cast this)

theorem T1 (w : V → ℝ) (h : (G.adjMatrix ℝ - diagonal w).IsHermitian) :
    4 / 3 * tau G + 1 / 3 * (diagonal w).trace ≤ tn _ h := by
  simpa [tau, tn, Matrix.trace] using LapEnergy.traceNorm_ge G w h
theorem T2 : 4 / 3 * tau G ≤ LE G := LapEnergy.lapEnergy_ge G
theorem T3 : 4 / 3 * tau G ≤ QE G := LapEnergy.signlessEnergy_ge G
theorem T4 : 28 / 19 * tau G ≤ LE G := LapEnergy.lapEnergy_ge_universal G
theorem T5 (h1 : 9 / 32 ≤ meanDeg G - ⌊meanDeg G⌋) (h2 : meanDeg G - ⌊meanDeg G⌋ ≤ 1 / 2) : 8 / 5 * tau G ≤ LE G :=
  LapEnergy.lapEnergy_ge_of_fract G h1 h2
theorem T6 (h1 : 1 / 2 ≤ meanDeg G - ⌊meanDeg G⌋) (h2 : meanDeg G - ⌊meanDeg G⌋ ≤ 23 / 32) : 8 / 5 * tau G ≤ QE G :=
  LapEnergy.signlessEnergy_ge_of_fract G h1 h2
theorem B3 (h : meanDeg G ≤ 359 / 100) : 12 / 7 * tau G ≤ LE G := LapEnergy.lapEnergy_ge_meanDegree_3 G (le_trans h (by norm_num))
theorem B4 (h : meanDeg G ≤ 477 / 100) : 8 / 5 * tau G ≤ LE G := LapEnergy.lapEnergy_ge_meanDegree_4 G (le_trans h (by norm_num))
theorem B5 (h : meanDeg G ≤ 586 / 100) : 20 / 13 * tau G ≤ LE G := LapEnergy.lapEnergy_ge_meanDegree_5 G (le_trans h (by norm_num))
theorem B6 (h : meanDeg G ≤ 690 / 100) : 3 / 2 * tau G ≤ LE G := LapEnergy.lapEnergy_ge_meanDegree_6 G (le_trans h (by norm_num))
theorem B7 (h : meanDeg G ≤ 793 / 100) : 28 / 19 * tau G ≤ LE G := LapEnergy.lapEnergy_ge_meanDegree_7 G (le_trans h (by norm_num))
theorem B8 (h : meanDeg G ≤ 895 / 100) : 16 / 11 * tau G ≤ LE G := LapEnergy.lapEnergy_ge_meanDegree_8 G (le_trans h (by norm_num))
theorem B9 (h : meanDeg G ≤ 996 / 100) : 36 / 25 * tau G ≤ LE G := LapEnergy.lapEnergy_ge_meanDegree_9 G (le_trans h (by norm_num))
theorem B10 (h : meanDeg G ≤ 1097 / 100) : 10 / 7 * tau G ≤ LE G := LapEnergy.lapEnergy_ge_meanDegree_10 G (le_trans h (by norm_num))
theorem B11 (h : meanDeg G ≤ 1197 / 100) : 44 / 31 * tau G ≤ LE G := LapEnergy.lapEnergy_ge_meanDegree_11 G (le_trans h (by norm_num))
theorem B12 (h : meanDeg G ≤ 1298 / 100) : 24 / 17 * tau G ≤ LE G := LapEnergy.lapEnergy_ge_meanDegree_12 G (le_trans h (by norm_num))
theorem B13 (h : meanDeg G ≤ 1398 / 100) : 52 / 37 * tau G ≤ LE G := LapEnergy.lapEnergy_ge_meanDegree_13 G (le_trans h (by norm_num))

theorem LB (p : V → ℝ) (h : (diagonal p - G.adjMatrix ℝ).IsHermitian) :
    tau G ≤ Fintype.card V / 6 + 1 / 3 * ∑ i, max (h.eigenvalues i) 0 + 2 * ∑ i, max (-h.eigenvalues i) 0 :=
  LapEnergy.lemmaB G p h

theorem Lim1 (ε : ℝ) (hε : 0 < ε) : ∃ c₀ : ℝ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj],
    c₀ ≤ meanDeg G → (12 / 7 - ε) * tau G ≤ LE G := LapEnergy.limit_lap ε hε
theorem Lim2 (ε : ℝ) (hε : 0 < ε) : ∃ c₀ : ℝ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj],
    c₀ ≤ meanDeg G → (12 / 7 - ε) * tau G ≤ QE G := LapEnergy.limit_signless ε hε
theorem Sh1 (ε : ℝ) (hε : 0 < ε) (c₀ : ℝ) : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : _root_.SimpleGraph V) (_ : DecidableRel G.Adj),
    c₀ ≤ meanDeg G ∧ LE G < (12 / 7 + ε) * tau G := LapEnergy.limit_sharp_lap ε hε c₀
theorem Sh2 (ε : ℝ) (hε : 0 < ε) (c₀ : ℝ) : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : _root_.SimpleGraph V) (_ : DecidableRel G.Adj),
    c₀ ≤ meanDeg G ∧ QE G < (12 / 7 + ε) * tau G := LapEnergy.limit_sharp_signless ε hε c₀

theorem S1 (lam kap : ℝ) :
    (∀ (n : ℕ) (G : _root_.SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Fin n → ℝ) (h : (G.adjMatrix ℝ - diagonal w).IsHermitian),
      lam * tau G + kap * (diagonal w).trace ≤ tn _ h) ↔ |kap| ≤ 1 ∧ lam ≤ min (1 + kap) (2 - 2 * kap) := by
  have := LapEnergy.sharp_iff lam kap
  simpa [tau, tn, Matrix.trace, le_min_iff] using this
theorem S2 (ε : ℝ) (hε : 0 < ε) : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : _root_.SimpleGraph V) (_ : DecidableRel G.Adj)
    (w : V → ℝ) (h : (G.adjMatrix ℝ - diagonal w).IsHermitian), (diagonal w).trace = 0 ∧ 0 < tau G ∧ tn _ h < (4 / 3 + ε) * tau G := by
  simpa [tau, tn, Matrix.trace] using LapEnergy.sharp_trace_zero ε hε

theorem C18 : LapEnergy.graph18.Connected ∧ LE LapEnergy.graph18 < 2 * tau LapEnergy.graph18 := LapEnergy.graph18_counterexample
theorem C54 : LE LapEnergy.graph54 = 8 / 5 * tau LapEnergy.graph54 := LapEnergy.graph54_eight_fifths
-- facts not in the headline statements
example : Fintype.card LapEnergy.V54 = 54 := by simp [LapEnergy.G54.card_line]
example : LapEnergy.graph54.indepNum = 9 := LapEnergy.G54.indep
example : LapEnergy.graph18.indepNum ≤ 6 := LapEnergy.graph18_indepNum
example : LapEnergy.graph18.edgeFinset.card = 54 := LapEnergy.G18.edges
example : LapEnergy.graph54.edgeFinset.card = 243 := LapEnergy.G54.edges
end Audit


namespace Sanity
open Audit
/-- K₂: Laplacian eigenvalues 0, 2, mean degree 1, so LE = 2 (and τ = 1). -/
theorem K2 : LapEnergy.lapEnergy (⊤ : SimpleGraph (Fin 2)) = 2 := by
  have hm : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
  have hL : (⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ = !![1, -1; -1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
  set h := (⊤ : SimpleGraph (Fin 2)).isHermitian_lapMatrix ℝ
  have s1 : ∑ i, h.eigenvalues i = (!![1, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ).trace := by
    rw [LapEnergy.sum_eigenvalues h, hL]
  have s2 : ∑ i, h.eigenvalues i ^ 2 = ((!![1, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, -1; -1, 1]).trace := by
    rw [LapEnergy.sum_sq_eigenvalues h, hL]
  simp [Fin.sum_univ_two, Matrix.trace, Matrix.mul_apply] at s1 s2
  norm_num at s1 s2
  unfold LapEnergy.lapEnergy
  rw [hm, Fin.sum_univ_two]
  simp only [Fintype.card_fin]; norm_num
  have key : ∀ a b : ℝ, a + b = 2 → a ^ 2 + b ^ 2 = 4 → |a - 1| + |b - 1| = 2 := by
    intro a b h1 h2
    have hab : a * b = 0 := by nlinarith
    rcases mul_eq_zero.1 hab with h0 | h0
    · have : b = 2 := by linarith
      rw [h0, this]; norm_num
    · have : a = 2 := by linarith
      rw [h0, this]; norm_num
  exact key _ _ s1 s2
/-- the empty graph (no vertices): everything is 0 -/
theorem E0 : LapEnergy.lapEnergy (⊥ : SimpleGraph (Fin 0)) = 0 ∧ Audit.tau (⊥ : SimpleGraph (Fin 0)) = 0 := by
  constructor
  · simp [LapEnergy.lapEnergy]
  · have := Audit.T2 (⊥ : SimpleGraph (Fin 0))
    have h0 : 0 ≤ Audit.tau (⊥ : SimpleGraph (Fin 0)) := by
      obtain ⟨s, hs⟩ := (⊥ : SimpleGraph (Fin 0)).exists_isNIndepSet_indepNum
      have : (⊥ : SimpleGraph (Fin 0)).indepNum ≤ Fintype.card (Fin 0) := by rw [← hs.card_eq]; exact Finset.card_le_univ s
      unfold Audit.tau; exact sub_nonneg.2 (by exact_mod_cast this)
    have e : LapEnergy.lapEnergy (⊥ : SimpleGraph (Fin 0)) = 0 := by simp [LapEnergy.lapEnergy]
    change 4 / 3 * Audit.tau _ ≤ LapEnergy.lapEnergy _ at this
    rw [e] at this; linarith
end Sanity
#print axioms Sanity.K2
#print axioms Sanity.E0
#print axioms Audit.T1
#print axioms Audit.T4
#print axioms Audit.T5
#print axioms Audit.T6
#print axioms Audit.B3
#print axioms Audit.B13
#print axioms Audit.LB
#print axioms Audit.Lim1
#print axioms Audit.Lim2
#print axioms Audit.Sh1
#print axioms Audit.Sh2
#print axioms Audit.S1
#print axioms Audit.S2
#print axioms Audit.C18
#print axioms Audit.C54
#check @LapEnergy.limit_lap
#check @LapEnergy.lapEnergy_ge_universal
#print LapEnergy.graph18
#print LapEnergy.lapEnergy
