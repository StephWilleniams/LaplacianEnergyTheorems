/-
A graph with 54 vertices and `LE(G) = (8/5) τ(G)`: the collinearity graph of the generalised quadrangle
GQ(2,4) (the 27 lines on a smooth cubic surface, joined when they meet) together with three `K₉`.
This file: definitions and finite checks; the theorem is in Graph54.lean.
-/
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic

open Finset

namespace LapEnergy

/-- The 27 lines on a cubic surface: `a i`, `b i` (`i < 6`) and `c i j` (`i < j < 6`). -/
inductive Line where
  | a (i : Fin 6) | b (i : Fin 6) | c (i j : Fin 6) (h : i < j)
deriving DecidableEq, Fintype

/-- When two lines meet: `a i` meets `b j` for `i ≠ j`; `a i` and `b i` meet `c i j` and `c j i`;
`c i j` meets `c k l` when `{i,j}` and `{k,l}` are disjoint. -/
def Line.meets : Line → Line → Prop
  | .a i, .b j => i ≠ j
  | .a i, .c j k _ => i = j ∨ i = k
  | .b i, .c j k _ => i = j ∨ i = k
  | .c i j _, .c k l _ => i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l
  | _, _ => False

instance : DecidableRel Line.meets := fun x y => by
  cases x <;> cases y <;> unfold Line.meets <;> infer_instance

/-- The graph of the 27 lines (`fromRel` symmetrises the relation). It is the collinearity graph of GQ(2,4). -/
def gq24 : SimpleGraph Line := SimpleGraph.fromRel Line.meets

instance : DecidableRel gq24.Adj := fun u v => by
  unfold gq24; rw [SimpleGraph.fromRel_adj]; infer_instance

abbrev V54 := Line ⊕ (Fin 3 × Fin 9)

/-- `gq24` and three disjoint copies of `K₉`: `(i,x)` and `(j,y)` are adjacent if `i = j` and `x ≠ y`. -/
def graph54 : SimpleGraph V54 where
  Adj
    | .inl x, .inl y => gq24.Adj x y
    | .inr p, .inr q => p.1 = q.1 ∧ p.2 ≠ q.2
    | _, _ => False
  symm := ⟨by rintro (x | p) (y | q) h
              · exact gq24.adj_symm h
              · exact h
              · exact h
              · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by rintro (x | p) h
                  · exact gq24.irrefl h
                  · exact h.2 rfl⟩

instance : DecidableRel graph54.Adj := fun u v => by
  rcases u with x | p <;> rcases v with y | q <;> unfold graph54 <;> dsimp only <;> infer_instance

namespace G54

lemma card_line : Fintype.card Line = 27 := by decide +kernel

/-- `L - 9` as an integer matrix, and its square. -/
def X (u v : V54) : ℤ := (if u = v then (graph54.degree u : ℤ) - 9 else 0) - if graph54.Adj u v then 1 else 0
def Y : V54 → V54 → ℤ
  | .inl x, .inl y => if x = y then 11 else if gq24.Adj x y then -1 else 5
  | .inr p, .inr q => if p.1 = q.1 then 9 else 0
  | _, _ => 0
/-- `X` written out. -/
def X' : V54 → V54 → ℤ
  | .inl x, .inl y => if x = y then 1 else if gq24.Adj x y then -1 else 0
  | .inr p, .inr q => if p.1 = q.1 then -1 else 0
  | _, _ => 0
/-- `X` on the lines and on the cliques -/
def XL (x y : Line) : ℤ := if x = y then 1 else if gq24.Adj x y then -1 else 0
def YL (x y : Line) : ℤ := if x = y then 11 else if gq24.Adj x y then -1 else 5
def XC (p q : Fin 3 × Fin 9) : ℤ := if p.1 = q.1 then -1 else 0
def YC (p q : Fin 3 × Fin 9) : ℤ := if p.1 = q.1 then 9 else 0

-- the finite checks (27 × 27 × 27 each)
lemma sqL : ∀ x y, ∑ w, XL x w * XL w y = YL x y := by decide +kernel
lemma cubeL : ∀ x y, ∑ w, YL x w * XL w y = 54 * XL x y - 3 * YL x y := by decide +kernel
lemma sqC : ∀ p q, ∑ w, XC p w * XC w q = YC p q := by decide +kernel
lemma cubeC : ∀ p q, ∑ w, YC p w * XC w q = 54 * XC p q - 3 * YC p q := by decide +kernel
lemma degL : ∀ x : Line, graph54.degree (.inl x) = 10 := by decide +kernel
lemma degC : ∀ p, graph54.degree (.inr p) = 8 := by decide +kernel

end G54
end LapEnergy
