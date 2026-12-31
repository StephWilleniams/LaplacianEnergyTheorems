/-
The edge inequality for triangle-free graphs: polynomial (for arbitrary operations, `Kron.Ops`) and certificate checker.
The state of an end is (d, p, m): degree, diagonal entry, `m = min(μ, ν)`. Numerators: p = P/H, m = M/J, t = T/I.
-/
import BdEdge
namespace Tf
open Kron
open Bdg (lo hi)

/-- Constants: `a`, `b`, `PM = a/(1-b)`, `PN = a/b` in units of `1/Q`. -/
structure Par where (Q : Nat) (a b PM PN : Int)
/-- A cell of states: degrees `ds` (`inf` = all degrees at least `ds.head`), `p ∈ [p0/Pd, p1/Pd]`, `m ∈ [0, m1/U]`, and the multipliers in units of `1/Q`:
κ = k0 + k1 p, λ = l0 + l1 p + l2 m, q = q0 + q1 p + q2 m, r = r0 + r1 p, s, L, M, Y, Z, w. `pos` says that `p ≥ 0` in the cell. -/
structure Cell where (pos inf : Bool) (ds : List Nat) (p0 p1 m1 : Int) (k0 k1 l0 l1 l2 q0 q1 q2 r0 r1 s L M Y Z w : Int)
/-- multipliers at a leaf: `y1..y6` and `θ1..θ4` for each direction in units of `1/4096`, `y`, `z` for each direction in units of `1/256` -/
structure Lf where (y1 y2 y3 y4 y5 y6 : Nat) (a1 a2 a3 a4 b1 b2 b3 b4 : Nat) (ay az by' bz : Int)
inductive Tree where
  | S (k : Nat) (a b : Tree)
  | L (y : Lf)

variable {α : Type _}
/-- numerators at one end -/
structure Sd (α : Type _) where (mu nu D G P PJ M H J hu k l q r : α)

def side (o : Ops α) (R : Par) (C : Cell) (P H M J : α) : Sd α :=
  let c := fun (n : Int) => o.int n
  let MH := o.mul M H
  let PJ := o.mul P J
  let hu := o.mul H J
  let mu := bif C.pos then o.add MH PJ else MH
  let nu := bif C.pos then MH else o.sub MH PJ
  { mu := mu, nu := nu, D := bif C.pos then mu else nu
    G := o.sub (o.mul (c (Int.ofNat R.Q)) mu) (o.mul (c R.b) PJ)
    P := P, PJ := PJ, M := M, H := H, J := J, hu := hu
    k := o.add (o.mul (c C.k0) H) (o.mul (c C.k1) P)
    l := o.add (o.add (o.mul (c C.l0) hu) (o.mul (c C.l1) PJ)) (o.mul (c C.l2) MH)
    q := o.add (o.add (o.mul (c C.q0) hu) (o.mul (c C.q1) PJ)) (o.mul (c C.q2) MH)
    r := o.add (o.mul (c C.r0) H) (o.mul (c C.r1) P) }

/-- Numerator of the lower bound of `D_u D_v e(u;v)`, times `2^28 Q³ xd`; the degree is `d = xd` with `1/d = xn/xd`, and `dm = d - 1`. -/
def half (o : Ops α) (R : Par) (C : Cell) (xn xd dm : Int) (th1 th2 th3 th4 : Nat) (y z : Int) (u v : Sd α) (T I : α) : α :=
  let c := fun (n : Int) => o.int n
  let Q := Int.ofNat R.Q
  let I2 := o.mul I I
  let N := o.sub I T
  let T2 := o.mul T T
  let N2 := o.mul N N
  let hh := o.mul u.hu v.hu
  let DD := o.mul u.D v.D
  let nv := o.add (o.mul (c xd) v.nu) (o.mul (c xn) v.PJ)
  let mv := o.sub (o.mul (c xd) v.mu) (o.mul (c xn) v.PJ)
  let rr := bif C.pos then mv else nv
  let r2 := bif C.pos then N2 else T2
  let r1 := bif C.pos then o.mul N I else o.mul T I
  let g1 := o.mul (o.mul (c (C.w * Q)) DD) (o.sub (o.add (o.mul (c xn) (o.mul u.G v.hu)) (o.mul (c xd) (o.mul v.G u.hu))) (o.mul (c (xd * R.a)) hh))
  let g2 := o.mul (o.mul (c (xn * (C.L * R.PM + C.M * R.PN) * Q)) DD) hh
  let g3 := o.mul (o.mul (c (Q * Q * xn)) (o.mul u.k u.M)) (o.mul DD v.hu)
  let g4 := o.mul (c (Q * Q)) (o.mul DD (o.add (o.mul u.l nv) (o.mul u.q mv)))
  let g5 := o.mul (c (Q * Q)) (o.mul (o.mul u.r u.M) (o.mul DD rr))
  let g6 := o.mul (c (Q * Q * xn)) (o.mul (o.mul DD v.hu) (o.add (o.mul (c C.Y) u.nu) (o.mul (c C.Z) u.mu)))
  let g7 := o.mul (o.mul (c (C.s * C.s)) (o.mul u.r (bif C.pos then u.P else o.sub (c 0) u.P))) (o.mul v.D (o.mul (o.mul u.J u.J) v.hu))
  let A0 := o.mul (o.add (o.sub (o.sub (o.sub (o.sub (o.sub g1 g2) g3) g4) g5) g6) (o.mul (c (-xd)) g7)) I2
  let h1 := o.mul (o.mul (o.mul u.k (o.mul T N)) (o.mul u.J u.hu)) (o.mul v.D v.hu)
  let h2 := o.mul (o.mul (o.add (o.mul u.l T2) (o.add (o.mul u.q N2) (o.mul (o.mul u.r u.M) r2))) v.D) hh
  let h3 := o.mul (o.mul (c (2 * C.s)) (o.mul (o.mul u.r (bif C.pos then u.P else o.sub (c 0) u.P)) r1)) (o.mul v.D (o.mul (o.mul u.J u.J) v.hu))
  let A1 := o.mul (c (xd * Q)) (o.add (o.mul (c Q) (o.add h1 h2)) h3)
  let k1 := o.mul (c (Int.ofNat th1 * C.L)) (o.sub (o.mul (o.mul v.D T2) (o.mul u.hu hh)) (o.mul (o.mul DD v.nu) (o.mul u.hu I2)))
  let k2 := o.mul (c (Int.ofNat th2 * C.M)) (o.sub (o.mul (o.mul v.D N2) (o.mul u.hu hh)) (o.mul (o.mul DD v.mu) (o.mul u.hu I2)))
  let k3 := o.mul (o.mul (c (Int.ofNat th3 * C.Y)) DD) (o.sub (o.mul (o.mul (c (512 * y)) (o.mul N I)) hh) (o.mul (o.mul (c (y * y)) (o.add v.nu (o.mul (c dm) v.mu))) (o.mul u.hu I2)))
  let k4 := o.mul (o.mul (c (Int.ofNat th4 * C.Z)) DD) (o.sub (o.mul (o.mul (c (512 * z)) (o.mul T I)) hh) (o.mul (o.mul (c (z * z)) (o.add v.mu (o.mul (c dm) v.nu))) (o.mul u.hu I2)))
  o.add (o.mul (c 268435456) (o.add A0 A1)) (o.mul (c (xd * Q * Q)) (o.add (o.mul (c 65536) (o.add k1 k2)) (o.add k3 k4)))

def xn (d : Nat) : Int := match d with | 0 => 0 | _ + 1 => 1
def xd (d : Nat) : Int := match d with | 0 => 1 | d + 1 => Int.ofNat (d + 1)

/-- `half` in both directions minus the constraint terms; `d = 0` stands for `1/d = 0` -/
def Fall (o : Ops α) (R : Par) (Cu Cv : Cell) (d e : Nat) (y : Lf) (P H M J P' H' M' J' T I : α) : α :=
  let c := fun (n : Int) => o.int n
  let Q := Int.ofNat R.Q
  let u := side o R Cu P H M J
  let v := side o R Cv P' H' M' J'
  let hh := o.mul u.hu v.hu
  let DD := o.mul u.D v.D
  let I2 := o.mul I I
  let N := o.sub I T
  let w := o.add (o.mul (o.add (o.mul (c (Int.ofNat y.y1)) hh) (o.mul (c (Int.ofNat y.y5)) DD)) (o.sub (o.mul (o.mul u.mu v.mu) I2) (o.mul (o.mul T T) hh)))
    (o.mul (o.add (o.mul (c (Int.ofNat y.y2)) hh) (o.mul (c (Int.ofNat y.y6)) DD)) (o.sub (o.mul (o.mul u.nu v.nu) I2) (o.mul (o.mul N N) hh)))
  let s := o.mul (o.add (o.mul (c (Int.ofNat y.y3)) (o.mul (o.sub (o.mul (c R.a) u.hu) u.G) v.hu)) (o.mul (c (Int.ofNat y.y4)) (o.mul (o.sub (o.mul (c R.a) v.hu) v.G) u.hu))) (o.mul hh I2)
  o.sub (o.add (o.mul (c (xd e)) (half o R Cu (xn d) (xd d) (Int.ofNat (d - 1)) y.a1 y.a2 y.a3 y.a4 y.ay y.az u v T I))
      (o.mul (c (xd d)) (half o R Cv (xn e) (xd e) (Int.ofNat (e - 1)) y.b1 y.b2 y.b3 y.b4 y.by' y.bz v u T I)))
    (o.mul (c (65536 * (xd d * xd e) * (Q * Q))) (o.add (o.mul (c Q) w) s))

/-- declared degrees in t, p_u, m_u, p_v, m_v -/
def degs : List Nat := [2, 2, 2, 2, 2]

def thOK (y : Lf) : Bool := (Nat.ble y.a1 4096 && (Nat.ble y.a2 4096 && (Nat.ble y.a3 4096 && Nat.ble y.a4 4096))) &&
  (Nat.ble y.b1 4096 && (Nat.ble y.b2 4096 && (Nat.ble y.b3 4096 && Nat.ble y.b4 4096)))

def leaf (W msk : Nat) (R : Par) (Cu Cv : Cell) (d e : Nat) (b0 b1 b2 b3 b4 : Iv) (y : Lf) : Bool :=
  thOK y && ok W msk
    (Fall zops R Cu Cv d e y (b0.num (Nat.mul W 3)) (b0.den (Nat.mul W 3)) (b1.num (Nat.mul W 9)) (b1.den (Nat.mul W 9))
      (b2.num (Nat.mul W 27)) (b2.den (Nat.mul W 27)) (b3.num (Nat.mul W 81)) (b3.den (Nat.mul W 81)) (b4.num (Nat.mul W 1)) (b4.den (Nat.mul W 1)))
    (Fall bops R Cu Cv d e y b0.bnum b0.bden b1.bnum b1.bden b2.bnum b2.bden b3.bnum b3.bden b4.bnum b4.bden)

/-- variables 0 = p_u, 1 = m_u, 2 = p_v, 3 = m_v, 4 = t -/
def chk (W msk : Nat) (R : Par) (Cu Cv : Cell) (d e : Nat) : Tree → Iv → Iv → Iv → Iv → Iv → Bool
  | .L y, b0, b1, b2, b3, b4 => leaf W msk R Cu Cv d e b0 b1 b2 b3 b4 y
  | .S 0 a b, b0, b1, b2, b3, b4 => chk W msk R Cu Cv d e a (lo b0) b1 b2 b3 b4 && chk W msk R Cu Cv d e b (hi b0) b1 b2 b3 b4
  | .S 1 a b, b0, b1, b2, b3, b4 => chk W msk R Cu Cv d e a b0 (lo b1) b2 b3 b4 && chk W msk R Cu Cv d e b b0 (hi b1) b2 b3 b4
  | .S 2 a b, b0, b1, b2, b3, b4 => chk W msk R Cu Cv d e a b0 b1 (lo b2) b3 b4 && chk W msk R Cu Cv d e b b0 b1 (hi b2) b3 b4
  | .S 3 a b, b0, b1, b2, b3, b4 => chk W msk R Cu Cv d e a b0 b1 b2 (lo b3) b4 && chk W msk R Cu Cv d e b b0 b1 b2 (hi b3) b4
  | .S _ a b, b0, b1, b2, b3, b4 => chk W msk R Cu Cv d e a b0 b1 b2 b3 (lo b4) && chk W msk R Cu Cv d e b b0 b1 b2 b3 (hi b4)

/-- Certificate data: constants, units `1/Pd`, `1/U`, slot width `W`, the range `[-1, tN/tD]` of `t`, bound `c` of the mean degree (`none`: no restriction), cells. -/
structure Cert where (R : Par) (Pd U W : Nat) (tN : Int) (tD : Nat) (c : Option Nat) (cells : List Cell)

abbrev St := Cell × Nat
/-- cells together with a degree; for `inf` the two values `ds.head` and 0 -/
def Cert.states (S : Cert) : List St := S.cells.flatMap fun C => C.ds.map fun d => (C, d)

def okPair (S : Cert) (x y : St) (T : Tree) : Bool :=
  chk S.W (mask S.W 243) S.R x.1 y.1 x.2 y.2 T ⟨x.1.p0, x.1.p1, S.Pd⟩ ⟨0, x.1.m1, S.U⟩ ⟨y.1.p0, y.1.p1, S.Pd⟩ ⟨0, y.1.m1, S.U⟩ ⟨Int.neg (Int.ofNat S.tD), S.tN, S.tD⟩
def okRow (S : Cert) (x : St) : List St → List Tree → Bool
  | [], _ => true
  | _ :: _, [] => false
  | y :: l, t :: ts => okPair S x y t && okRow S x l ts
end Tf
