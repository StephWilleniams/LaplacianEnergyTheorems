/- The collinearity graph of the generalised quadrangle GQ(3,9), and the finite checks that are done by the kernel. -/
import GQ39Data
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000

namespace LapEnergy
namespace G39
open Finset

/-- coordinate `i` of the point number `u` (a number 0, 1 or 2, read modulo 3) -/
def pt (u : Fin 112) (i : Fin 6) : ℕ := pts.getD u 0 / 3 ^ i.val % 3

/-- **The graph.** The vertices are the 112 points `x` of the projective space `PG(5,3)` with `x_0² + … + x_5² = 0`; two different points are adjacent
if they are orthogonal, `∑ x_i y_i = 0`. This is the collinearity graph of the generalised quadrangle GQ(3,9). -/
def gq39 : SimpleGraph (Fin 112) where
  Adj u v := u ≠ v ∧ (∑ i, pt u i * pt v i) % 3 = 0
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [← h.2]; congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
instance : DecidableRel gq39.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v ∧ _))

/-- the 112 points are different and isotropic -/
lemma pts_ok : pts.length = 112 ∧ pts.Nodup ∧ ∀ u : Fin 112, (∑ i, pt u i * pt u i) % 3 = 0 := by decide +kernel

/-- scalar product of two points, given as numbers in base 3 -/
def dot (a b : ℕ) : ℕ := a % 3 * (b % 3) + a / 3 % 3 * (b / 3 % 3) + a / 9 % 3 * (b / 9 % 3) + a / 27 % 3 * (b / 27 % 3) + a / 81 % 3 * (b / 81 % 3) + a / 243 % 3 * (b / 243 % 3)

lemma dot_eq (u v : Fin 112) : ∑ i, pt u i * pt v i = dot (pts.getD u 0) (pts.getD v 0) := by
  rw [Fin.sum_univ_six]; simp [pt, dot]

/-- the sum of the entries of the list at the places of the bits of `m` -/
def go : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: l, m => m % 2 * a + go l (m / 2)
def J : ℕ := (32 ^ 112 - 1) / 31

/-- bit `i` of `m` says whether the `i`-th point of the list is orthogonal to `a`; the point number `u` itself is left out -/
def adjOk (a u : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | b :: l, i, m => ((Nat.beq (m % 2) 1) == (!(Nat.beq i u) && Nat.beq (dot a b % 3) 0)) && adjOk a u l (i + 1) (m / 2)

/-- checks for the vertex `u`: the mask is correct, there are 30 neighbours, and the numbers of common neighbours with all `z` (digits in base 32) -/
def row1 (u : ℕ) : Bool :=
  let m := nbl.getD u 0
  let s := spl.getD u 0
  adjOk (pts.getD u 0) u pts 0 m && (Nat.beq (go (List.replicate 112 1) m) 30 && (Nat.beq (go pwl m) s && Nat.beq (go spl m + 8 * s) (10 * J + 20 * 32 ^ u)))

/-- the numbers of common neighbours of `u`, `v`, `z`, for all `v` not adjacent to `u` and all `z` -/
def row4aux (u mu su : ℕ) : List ℕ → List ℕ → ℕ → ℕ → Bool
  | mv :: l, sv :: l', v, m => (Nat.beq u v || (Nat.beq (m % 2) 1 ||
      Nat.beq (go spl (Nat.land mu mv) + 3 * su + 3 * sv) (4 * J + 2 * go pwl (Nat.land mu mv) + 6 * (32 ^ u + 32 ^ v)))) && row4aux u mu su l l' (v + 1) (m / 2)
  | _, _, _, _ => true
def row4 (u : ℕ) : Bool := row4aux u (nbl.getD u 0) (spl.getD u 0) nbl spl 0 (nbl.getD u 0)
end G39
end LapEnergy
