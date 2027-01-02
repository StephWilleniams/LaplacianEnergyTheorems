/- The statements of LowDegree and LoopEnergy with the definitions of `StatementCheck2.lean` (`tauN` is the least size of a vertex cover,
`lapE` the Laplacian energy, `meanDeg` the average degree). -/
import StatementCheck2
import LowDegree
import LoopEnergy

universe uB
open Matrix Finset
namespace Audit4
open LapEnergy Audit2
variable {V : Type uB} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]

theorem low (h : meanDeg G ≤ 2) : (4 - 2 * meanDeg G) * (tauN G : ℝ) ≤ lapE G := by
  rw [← tau_eq]; exact lapEnergy_ge_low (G := G) h
theorem loops (S : Finset V) (h : (G.adjMatrix ℝ + Matrix.diagonal fun u => if u ∈ S then (1 : ℝ) else 0).IsHermitian) :
    4 / 3 * (tauN G : ℝ) ≤ ∑ i, |h.eigenvalues i - (S.card : ℝ) / Fintype.card V| := by
  rw [← tau_eq]; exact loopEnergy_ge G S h
end Audit4
#print axioms Audit4.low
#print axioms Audit4.loops
