/- The certificate checker for LE ≥ (28/19) τ. -/
import Edge3
namespace Edge3
open Kron

inductive Tree where
  | S (k : Nat) (a b : Tree)            -- bisect variable k (0 = y, 1 = t, 2 = m_u, 3 = p_u, 4 = m_v, 5 = p_v)
  | L (zu zv : Nat) (Y : List Nat)      -- z_u, z_v in units of 1/64; the multipliers Y in units of 1/4096, option after option

def lo (b : Iv) : Iv := ⟨Int.mul 2 b.l, Int.add b.l b.u, Nat.mul 2 b.d⟩
def hi (b : Iv) : Iv := ⟨Int.add b.l b.u, Int.mul 2 b.u, Nat.mul 2 b.d⟩

/-- `hy` for a full end, 1 for the others -/
def fac {α : Type _} (o : Ops α) (full : Bool) (hy : α) : α := bif full then hy else o.int 1

/-- the polynomial for one choice of the end points of the degree classes -/
def Fall {α : Type _} (o : Ops α) (Cu Cv : Cell) (fu : Bool) (du : Nat) (fv : Bool) (dv : Nat)
    (Yy hy T ht Mu hu P hp Mv hv Q hq zu zv : α) (Y : Nat → α) : α :=
  F o Cu Cv (side o Cu fu du P hp Mu hu Yy hy) (side o Cv fv dv Q hq Mv hv Yy hy) T ht hy
    (o.int (Int.ofNat (Nat.mul du dv))) (o.mul (fac o fu hy) (fac o fv hy)) zu zv Y

/-- declared degrees in y, t, m_u, p_u, m_v, p_v, if `f` of the ends are full -/
def degs (f : Nat) : List Nat := [Nat.add 2 f, 3, 3, 4, 3, 4]
def cnt (fu fv : Bool) : Nat := bif fu then (bif fv then 2 else 1) else (bif fv then 1 else 0)

/-- test of one box for one option; `W3 = W * (3 + f)` -/
def leaf1 (W W3 msk : Nat) (Cu Cv : Cell) (fu : Bool) (du : Nat) (fv : Bool) (dv : Nat)
    (b0 b1 b2 b3 b4 b5 : Iv) (zu zv : Nat) (Y : Nat → Nat) : Bool :=
  ok W msk
    (Fall zops Cu Cv fu du fv dv (b0.num W) (b0.den W) (b1.num W3) (b1.den W3)
      (b2.num (Nat.mul W3 4)) (b2.den (Nat.mul W3 4)) (b3.num (Nat.mul W3 16)) (b3.den (Nat.mul W3 16))
      (b4.num (Nat.mul W3 80)) (b4.den (Nat.mul W3 80)) (b5.num (Nat.mul W3 320)) (b5.den (Nat.mul W3 320))
      ⟨zu, 0⟩ ⟨zv, 0⟩ (fun i => ⟨Y i, 0⟩))
    (Fall bops Cu Cv fu du fv dv b0.bnum b0.bden b1.bnum b1.bden b2.bnum b2.bden b3.bnum b3.bden b4.bnum b4.bden
      b5.bnum b5.bden zu zv Y)

/-- the end points of a degree class: 1; 2 and 6; 7 and c + p (`true`) -/
def opts : Nat → List (Bool × Nat)
  | 0 => [(false, 1)]
  | 1 => [(false, 2), (false, 6)]
  | _ => [(false, 7), (true, 1)]

def leafV (W ny : Nat) (Cu Cv : Cell) (ou : Bool × Nat) (b0 b1 b2 b3 b4 b5 : Iv) (zu zv : Nat) (Y : List Nat) :
    List (Bool × Nat) → Nat → Bool
  | [], _ => true
  | ov :: l, i =>
    let W3 := Nat.mul W (Nat.add 3 (cnt ou.1 ov.1))
    leaf1 W W3 (mask W (Nat.mul 1600 (Nat.add 3 (cnt ou.1 ov.1)))) Cu Cv ou.1 ou.2 ov.1 ov.2 b0 b1 b2 b3 b4 b5 zu zv
      (fun j => Y.getD (Nat.add (Nat.mul ny i) j) 0) && leafV W ny Cu Cv ou b0 b1 b2 b3 b4 b5 zu zv Y l (Nat.add i 1)
def leafU (W ny : Nat) (Cu Cv : Cell) (b0 b1 b2 b3 b4 b5 : Iv) (zu zv : Nat) (Y : List Nat) (ovs : List (Bool × Nat)) :
    List (Bool × Nat) → Nat → Bool
  | [], _ => true
  | ou :: l, i => leafV W ny Cu Cv ou b0 b1 b2 b3 b4 b5 zu zv Y ovs i &&
      leafU W ny Cu Cv b0 b1 b2 b3 b4 b5 zu zv Y ovs l (Nat.add i ovs.length)
def leaf (W : Nat) (Cu Cv : Cell) (b0 b1 b2 b3 b4 b5 : Iv) (zu zv : Nat) (Y : List Nat) : Bool :=
  leafU W (bif Nat.beq Cu.cl 0 then 10 else 8) Cu Cv b0 b1 b2 b3 b4 b5 zu zv Y (opts Cv.cl) (opts Cu.cl) 0

def chk (W : Nat) (Cu Cv : Cell) : Tree → Iv → Iv → Iv → Iv → Iv → Iv → Bool
  | .L zu zv Y, b0, b1, b2, b3, b4, b5 => leaf W Cu Cv b0 b1 b2 b3 b4 b5 zu zv Y
  | .S 0 a b, b0, b1, b2, b3, b4, b5 => chk W Cu Cv a (lo b0) b1 b2 b3 b4 b5 && chk W Cu Cv b (hi b0) b1 b2 b3 b4 b5
  | .S 1 a b, b0, b1, b2, b3, b4, b5 => chk W Cu Cv a b0 (lo b1) b2 b3 b4 b5 && chk W Cu Cv b b0 (hi b1) b2 b3 b4 b5
  | .S 2 a b, b0, b1, b2, b3, b4, b5 => chk W Cu Cv a b0 b1 (lo b2) b3 b4 b5 && chk W Cu Cv b b0 b1 (hi b2) b3 b4 b5
  | .S 3 a b, b0, b1, b2, b3, b4, b5 => chk W Cu Cv a b0 b1 b2 (lo b3) b4 b5 && chk W Cu Cv b b0 b1 b2 (hi b3) b4 b5
  | .S 4 a b, b0, b1, b2, b3, b4, b5 => chk W Cu Cv a b0 b1 b2 b3 (lo b4) b5 && chk W Cu Cv b b0 b1 b2 b3 (hi b4) b5
  | .S _ a b, b0, b1, b2, b3, b4, b5 => chk W Cu Cv a b0 b1 b2 b3 b4 (lo b5) && chk W Cu Cv b b0 b1 b2 b3 b4 (hi b5)

/-- the root box of a pair of cells: y ∈ [0, 1/7], t ∈ [-1/2, 2] -/
def okRoot (W : Nat) (Cu Cv : Cell) (t : Tree) : Bool :=
  chk W Cu Cv t ⟨0, 1, 7⟩ ⟨-1, 4, 2⟩ ⟨0, Cu.mh, Cu.md⟩ ⟨Cu.pl, Cu.ph, Cu.pd⟩ ⟨0, Cv.mh, Cv.md⟩ ⟨Cv.pl, Cv.ph, Cv.pd⟩
end Edge3
