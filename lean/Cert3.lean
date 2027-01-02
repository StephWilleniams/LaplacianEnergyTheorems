/- Pieces of the certificate for LE ≥ (28/19) τ: subtrees at a path below a root box. -/
import Check3
namespace Edge3
open Kron

structure Bx where (b0 b1 b2 b3 b4 b5 : Iv)
def rootBx (Cu Cv : Cell) : Bx :=
  ⟨⟨0, 1, 7⟩, ⟨-1, 4, 2⟩, ⟨0, Cu.mh, Cu.md⟩, ⟨Cu.pl, Cu.ph, Cu.pd⟩, ⟨0, Cv.mh, Cv.md⟩, ⟨Cv.pl, Cv.ph, Cv.pd⟩⟩
def half2 (u : Bool) (b : Iv) : Iv := bif u then hi b else lo b
/-- halve the interval of variable `k`; `u` = upper half -/
def cut (k : Nat) (u : Bool) (B : Bx) : Bx :=
  match k with
  | 0 => { B with b0 := half2 u B.b0 }
  | 1 => { B with b1 := half2 u B.b1 }
  | 2 => { B with b2 := half2 u B.b2 }
  | 3 => { B with b3 := half2 u B.b3 }
  | 4 => { B with b4 := half2 u B.b4 }
  | _ => { B with b5 := half2 u B.b5 }
/-- the box reached by a path (last cut first) -/
def boxAt (Cu Cv : Cell) : List (Nat × Bool) → Bx
  | [] => rootBx Cu Cv
  | x :: p => cut x.1 x.2 (boxAt Cu Cv p)
def okAt (W : Nat) (Cu Cv : Cell) (p : List (Nat × Bool)) (T : Tree) : Bool :=
  let B := boxAt Cu Cv p
  chk W Cu Cv T B.b0 B.b1 B.b2 B.b3 B.b4 B.b5
end Edge3
