/- The certificate checker for the fractional-part theorem. -/
import Edge2
namespace Edge2
open Kron

inductive Tree where
  | S (k : Nat) (a b : Tree)            -- bisect variable k (0 = φ, 1 = m_u, 2 = m_v, 3 = t)
  | L (y1 y2 y3 y4 : Nat)               -- multipliers, in units of 1/1024

def lo (b : Iv) : Iv := ⟨Int.mul 2 b.l, Int.add b.l b.u, Nat.mul 2 b.d⟩
def hi (b : Iv) : Iv := ⟨Int.add b.l b.u, Int.mul 2 b.u, Nat.mul 2 b.d⟩

/-- the polynomial, given numerators and denominators of φ, m_u, m_v, t -/
def Fall {α : Type _} (o : Ops α) (Cu Cv : Cell) (B Xu Xv : Int) (Phi hf Mu hu Mv hv T ht y1 y2 y3 y4 : α) : α :=
  F o Cu Cv Xu Xv (side o Cu B Xu Phi hf Mu hu T ht) (side o Cv B Xv Phi hf Mv hv T ht) hf Mu hu Mv hv T ht y1 y2 y3 y4

/-- declared degrees in t, φ, m_u, m_v -/
def degs : List Nat := [3, 5, 5, 5]

/-- test of one box; the shifts of t, φ, m_u, m_v are W, 4W·…, see `degs` -/
def leaf (W msk : Nat) (Cu Cv : Cell) (B Xu Xv : Int) (bf bu bv bt : Iv) (y1 y2 y3 y4 : Nat) : Bool :=
  ok W msk
    (Fall zops Cu Cv B Xu Xv (bf.num (Nat.mul W 4)) (bf.den (Nat.mul W 4)) (bu.num (Nat.mul W 24)) (bu.den (Nat.mul W 24))
      (bv.num (Nat.mul W 144)) (bv.den (Nat.mul W 144)) (bt.num (Nat.mul W 1)) (bt.den (Nat.mul W 1)) ⟨y1, 0⟩ ⟨y2, 0⟩ ⟨y3, 0⟩ ⟨y4, 0⟩)
    (Fall bops Cu Cv B Xu Xv bf.bnum bf.bden bu.bnum bu.bden bv.bnum bv.bden bt.bnum bt.bden y1 y2 y3 y4)

def chk (W msk : Nat) (Cu Cv : Cell) (B Xu Xv : Int) : Tree → Iv → Iv → Iv → Iv → Bool
  | .L y1 y2 y3 y4, bf, bu, bv, bt => leaf W msk Cu Cv B Xu Xv bf bu bv bt y1 y2 y3 y4
  | .S 0 a b, bf, bu, bv, bt => chk W msk Cu Cv B Xu Xv a (lo bf) bu bv bt && chk W msk Cu Cv B Xu Xv b (hi bf) bu bv bt
  | .S 1 a b, bf, bu, bv, bt => chk W msk Cu Cv B Xu Xv a bf (lo bu) bv bt && chk W msk Cu Cv B Xu Xv b bf (hi bu) bv bt
  | .S 2 a b, bf, bu, bv, bt => chk W msk Cu Cv B Xu Xv a bf bu (lo bv) bt && chk W msk Cu Cv B Xu Xv b bf bu (hi bv) bt
  | .S _ a b, bf, bu, bv, bt => chk W msk Cu Cv B Xu Xv a bf bu bv (lo bt) && chk W msk Cu Cv B Xu Xv b bf bu bv (hi bt)

/-- a strip `φ ∈ [fl/fd, fu/fd]` with `b = B/1000`; the cell borders are in units of 1/U; `W` = slot width -/
structure Strip where (phi : Iv) (B : Int) (U W : Nat) (cells : List Cell)

/-- values of 6/degree for a degree class -/
def Xs : Nat → List Int | 0 => [3] | _ => [2, 0]
def okPair (s : Strip) (Cu Cv : Cell) (Xu Xv : Int) (t : Tree) : Bool :=
  chk s.W (mask s.W 864) Cu Cv s.B Xu Xv t s.phi ⟨Cu.x0, Cu.x1, s.U⟩ ⟨Cv.x0, Cv.x1, s.U⟩ ⟨-2, 2, 1⟩
end Edge2
