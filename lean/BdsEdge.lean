/-
The edge certificate for n = 3 (mean degree at most 3.59, constant 12/7): the polynomial of BdEdge.lean minus the terms of the
Schur inequality (S), with a rank-one kernel `K_uv = (th/thD) w(u) w(v)`, `w` constant on each cell.
-/
import BdEdge
namespace Bds
open Kron Bdg

/-- `rk K_uu`, `rk K_vv`, `rk K_uv`, and `rk` -/
structure Ks where (uu vv uv rk : Int)

variable {α : Type _}

/-- Numerator of the polynomial of BdEdge.lean with `E - C_K` in place of `E`, where
`C_K = V_u/d_u + V_v/d_v + (K_uu ν_u + K_vv ν_v) t (1-t) - 2 K_uv t³`, `V = K_uu μ p (μ + ν)`. -/
def F3 (o : Ops α) (n Q d d' : Int) (ks : Ks) (u v : Sd α) (Pu Hu Ju Pv Hv Jv T I y1 y2 y3 y4 y5 y6 : α) : α :=
  let c := fun (n : Int) => o.int n
  let hu := o.mul Hu Ju
  let hv := o.mul Hv Jv
  let pu := o.mul Hu hu
  let pv := o.mul Hv hv
  let I2 := o.mul I I
  let Du := o.mul u.D (o.mul pu hu)
  let Dv := o.mul v.D (o.mul pv hv)
  let vu := o.mul (o.mul (c (ks.uu * d')) u.D) (o.mul (o.mul u.mu Pu) (o.add u.mu u.nu))
  let vv := o.mul (o.mul (c (ks.vv * d)) v.D) (o.mul (o.mul v.mu Pv) (o.add v.mu v.nu))
  let au := o.mul (o.mul (c ks.uu) (o.mul u.D u.nu)) pu
  let av := o.mul (o.mul (c ks.vv) (o.mul v.D v.nu)) pv
  let x1 := o.mul (o.add (o.mul vu Dv) (o.mul vv Du)) (o.mul I2 I)
  let x2 := o.mul (o.mul (c (d * d')) (o.add (o.mul au Dv) (o.mul av Du))) (o.mul (o.mul T (o.sub I T)) I)
  let x3 := o.mul (o.mul (c (2 * d * d' * ks.uv)) (o.mul Du Dv)) (o.mul (o.mul T T) T)
  o.sub (o.mul (o.mul (o.mul (c ks.rk) (o.mul pu pv)) I) (F o n Q d d' u v hu hv T I y1 y2 y3 y4 y5 y6))
    (o.mul (c (4096 * (3 * n - 2) * (Q * Q * Q))) (o.sub (o.add x1 x2) x3))

def Fall (o : Ops α) (Cu Cv : Cell) (ks : Ks) (n Q d d' : Int) (Pu Hu Mu Ju Pv Hv Mv Jv T I y1 y2 y3 y4 y5 y6 : α) : α :=
  F3 o n Q d d' ks (side o Cu n Q d Pu Hu Mu Ju T I) (side o Cv n Q d' Pv Hv Mv Jv T I) Pu Hu Ju Pv Hv Jv T I y1 y2 y3 y4 y5 y6

/-- declared degrees in t, p_u, m_u, p_v, m_v -/
def degs : List Nat := [3, 4, 3, 4, 3]

/-- test of one box -/
def leaf (W msk : Nat) (Cu Cv : Cell) (ks : Ks) (n Q d d' : Int) (b0 b1 b2 b3 b4 : Iv) (y1 y2 y3 y4 y5 y6 : Nat) : Bool :=
  ok W msk
    (Fall zops Cu Cv ks n Q d d' (b0.num (Nat.mul W 4)) (b0.den (Nat.mul W 4)) (b1.num (Nat.mul W 20)) (b1.den (Nat.mul W 20))
      (b2.num (Nat.mul W 80)) (b2.den (Nat.mul W 80)) (b3.num (Nat.mul W 400)) (b3.den (Nat.mul W 400))
      (b4.num (Nat.mul W 1)) (b4.den (Nat.mul W 1)) ⟨y1, 0⟩ ⟨y2, 0⟩ ⟨y3, 0⟩ ⟨y4, 0⟩ ⟨y5, 0⟩ ⟨y6, 0⟩)
    (Fall bops Cu Cv ks n Q d d' b0.bnum b0.bden b1.bnum b1.bden b2.bnum b2.bden b3.bnum b3.bden b4.bnum b4.bden y1 y2 y3 y4 y5 y6)

def chk (W msk : Nat) (Cu Cv : Cell) (ks : Ks) (n Q d d' : Int) : Tree → Iv → Iv → Iv → Iv → Iv → Bool
  | .L y1 y2 y3 y4 y5 y6, b0, b1, b2, b3, b4 => leaf W msk Cu Cv ks n Q d d' b0 b1 b2 b3 b4 y1 y2 y3 y4 y5 y6
  | .S 0 a b, b0, b1, b2, b3, b4 => chk W msk Cu Cv ks n Q d d' a (lo b0) b1 b2 b3 b4 && chk W msk Cu Cv ks n Q d d' b (hi b0) b1 b2 b3 b4
  | .S 1 a b, b0, b1, b2, b3, b4 => chk W msk Cu Cv ks n Q d d' a b0 (lo b1) b2 b3 b4 && chk W msk Cu Cv ks n Q d d' b b0 (hi b1) b2 b3 b4
  | .S 2 a b, b0, b1, b2, b3, b4 => chk W msk Cu Cv ks n Q d d' a b0 b1 (lo b2) b3 b4 && chk W msk Cu Cv ks n Q d d' b b0 b1 (hi b2) b3 b4
  | .S 3 a b, b0, b1, b2, b3, b4 => chk W msk Cu Cv ks n Q d d' a b0 b1 b2 (lo b3) b4 && chk W msk Cu Cv ks n Q d d' b b0 b1 b2 (hi b3) b4
  | .S _ a b, b0, b1, b2, b3, b4 => chk W msk Cu Cv ks n Q d d' a b0 b1 b2 b3 (lo b4) && chk W msk Cu Cv ks n Q d d' b b0 b1 b2 b3 (hi b4)

/-- Certificate data: `s` as in BdEdge.lean, `ws` the values of `w` (in units of `1/Qw`) on the cells, `K_uv = (th/thD) w(u) w(v)`. -/
structure Par3 where (s : Par) (ws : List Int) (th thD Qw : Nat)

/-- a cell with its `w`, and an extreme degree -/
abbrev St3 := (Cell × Int) × Nat
def Par3.wcells (r : Par3) : List (Cell × Int) := r.s.cells.zip r.ws
def Par3.states (r : Par3) : List St3 := r.wcells.flatMap fun c => [(c, c.1.d2), (c, c.1.d1)]
def Par3.ks (r : Par3) (w w' : Int) : Ks := ⟨r.th * (w * w), r.th * (w' * w'), r.th * (w * w'), r.thD * (r.Qw * r.Qw)⟩

def okPair (r : Par3) (x y : St3) (t : Tree) : Bool :=
  chk r.s.W (mask r.s.W 1600) x.1.1 y.1.1 (r.ks x.1.2 y.1.2) (Int.ofNat r.s.n) (Int.ofNat r.s.Q) (Int.ofNat x.2) (Int.ofNat y.2) t
    ⟨x.1.1.p0, x.1.1.p1, r.s.Pd⟩ ⟨x.1.1.m0, x.1.1.m1, r.s.U⟩
    ⟨y.1.1.p0, y.1.1.p1, r.s.Pd⟩ ⟨y.1.1.m0, y.1.1.m1, r.s.U⟩ ⟨-1, Int.mul 2 (Int.sub (Int.ofNat r.s.n) 1), Nat.sub r.s.n 1⟩

/-- trees for the pairs `(x, y)`, `y ∈ l`; pairs of two hand cells are left out -/
def okRowAux (r : Par3) (x : St3) : List St3 → List Tree → Bool
  | [], _ => true
  | y :: l, ts => match x.1.1.hand && y.1.1.hand with
    | true => okRowAux r x l ts
    | false => match ts with
      | [] => false
      | t :: ts => okPair r x y t && okRowAux r x l ts
def okRow (r : Par3) : List St3 → List Tree → Bool
  | [], _ => false
  | x :: l, ts => okRowAux r x (x :: l) ts

/-- the certificate is complete and correct -/
structure Good3 (r : Par3) : Prop where
  st : static r.s = true
  pos : 0 < r.thD ∧ 0 < r.Qw
  len : r.ws.length = r.s.cells.length
  hand : (r.wcells.all fun c => !c.1.hand || decide (c.2 = 0)) = true
  rows : ∀ a < r.states.length, ∃ ts, okRow r (r.states.drop a) ts = true
end Bds
