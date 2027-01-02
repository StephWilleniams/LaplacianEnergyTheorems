/-
The edge inequality for graphs of bounded maximum degree, for a mean degree `c` in a cell `[c0, c1]`: polynomial (for arbitrary operations,
`Kron.Ops`) and certificate checker. A vertex has a type `(k, d)`: label `k` (its degree in the original graph) and degree `d` in the current graph; its
diagonal entry is `p = k - c`. Variables: c = C/H, m_u = M_u/J_u, m_v = M_v/J_v, t = T/I.
-/
import BdEdge
namespace Md
open Kron
open Bdg (Tree lo hi)

/-- A type of vertices with its multipliers: `m ≤ cap/U`, `κ = ka/Q`, `λ = (l0 + l1 m)/Q`, `ω_i = om_i/Qw`. -/
structure Ty where (k d : Nat) (cap ka l0 l1 : Int) (om : List Int)

/-- A cell: `c ∈ [c0/Cd, c1/Cd]`, the constants `a/Q` and `b(c) = (B0 + B1 c)/Q`, units with `Q = kq Qw²`, slot width `W`, types. -/
structure Cell where (c0 c1 : Int) (Cd : Nat) (a B0 B1 : Int) (Q U Qw W : Nat) (kq : Int) (ty : List Ty)

/-- the sign of `p = k - c` on the cell: `true` if `p ≥ 0` -/
def Cell.pos (S : Cell) (t : Ty) : Bool := decide (S.c1 ≤ t.k * S.Cd)

def dot : List Int → List Int → Int
  | a :: l, b :: m => Int.add (Int.mul a b) (dot l m)
  | _, _ => 0
/-- the kernel `K_uv = Σ ω_i(u) ω_i(v)` in units of `1/Q` -/
def Cell.K (S : Cell) (x y : Ty) : Int := Int.mul S.kq (dot x.om y.om)

/-- numerators at one end -/
structure Sd (α : Type _) where (mu nu th G P V la m : α)
variable {α : Type _}

def side (o : Ops α) (pos : Bool) (k Q B0 B1 l0 l1 : Int) (C H M J : α) : Sd α :=
  let c := fun (n : Int) => o.int n
  let P := o.sub (o.mul (c k) H) C
  let MH := o.mul M H
  let PJ := o.mul P J
  let mu := bif pos then o.add MH PJ else MH
  let nu := bif pos then MH else o.sub MH PJ
  let th := bif pos then mu else nu
  { mu := mu, nu := nu, th := th
    G := o.sub (o.mul (c Q) (o.mul mu H)) (o.mul (o.add (o.mul (c B0) H) (o.mul (c B1) C)) PJ)
    P := P
    V := o.mul (o.mul mu P) (o.add mu nu)
    la := o.add (o.mul (c l0) J) (o.mul (c l1) M)
    m := M }

/-- Numerator of `Θ_u Θ_v (E - C_K) - (y1 + y5 Θ_u Θ_v)(μμ' - t²) - (y2 + y6 Θ_u Θ_v)(νν' - (1-t)²) - y3 (a - G_u) - y4 (a - G_v)`. -/
def F (o : Ops α) (a Q d d' ka ka' kuu kvv kuv : Int) (u v : Sd α) (H J J' T I y1 y2 y3 y4 y5 y6 : α) : α :=
  let c := fun (n : Int) => o.int n
  let I2 := o.mul I I
  let I3 := o.mul I2 I
  let R := o.sub I T
  let HJJ := o.mul H (o.mul J J')
  let hh := o.mul H HJJ
  let D := o.mul u.th v.th
  let x1 := o.mul (o.mul D (o.sub (o.add (o.mul (c (d' * (d + 1))) (o.mul u.G J')) (o.mul (c (d * (d' + 1))) (o.mul v.G J))) (o.mul (c (2 * a * d * d')) hh))) (o.mul HJJ I3)
  let x2 := o.mul (o.mul D (o.add (o.mul (c (ka * d')) (o.mul u.m J')) (o.mul (c (ka' * d)) (o.mul v.m J)))) (o.mul (o.mul H hh) I3)
  let x3 := o.mul (o.mul D (o.add (o.mul (c d') (o.mul u.la (o.add (o.mul (c d) v.nu) (o.mul v.P J')))) (o.mul (c d) (o.mul v.la (o.add (o.mul (c d') u.nu) (o.mul u.P J)))))) (o.mul hh I3)
  let x4 := o.mul (o.mul D (o.add (o.mul (c (d' * kuu)) (o.mul u.V (o.mul J' J'))) (o.mul (c (d * kvv)) (o.mul v.V (o.mul J J))))) I3
  let x5 := o.mul (o.mul (o.mul T R) I) (o.sub (o.mul (o.add (o.mul (c ka) (o.mul v.th J)) (o.mul (c ka') (o.mul u.th J'))) (o.mul hh hh))
    (o.mul (o.add (o.mul (c kuu) (o.mul u.nu J')) (o.mul (c kvv) (o.mul v.nu J))) (o.mul D hh)))
  let x6 := o.mul (o.mul (o.mul T T) I) (o.mul (o.add (o.mul u.la v.th) (o.mul v.la u.th)) (o.mul hh hh))
  let x7 := o.mul (o.mul (o.mul (c (2 * kuv)) D) (o.mul T (o.mul T T))) (o.mul hh HJJ)
  let w := o.mul (o.add (o.mul (o.add (o.mul y1 hh) (o.mul y5 D)) (o.sub (o.mul (o.mul u.mu v.mu) I2) (o.mul (o.mul T T) hh)))
    (o.mul (o.add (o.mul y2 hh) (o.mul y6 D)) (o.sub (o.mul (o.mul u.nu v.nu) I2) (o.mul (o.mul R R) hh)))) (o.mul HJJ I)
  let s := o.mul (o.add (o.mul (o.mul y3 (o.sub (o.mul (c a) (o.mul H (o.mul H J))) u.G)) J') (o.mul (o.mul y4 (o.sub (o.mul (c a) (o.mul H (o.mul H J'))) v.G)) J)) (o.mul (o.mul hh HJJ) I3)
  o.sub (o.mul (c 4096) (o.add (o.sub (o.sub (o.sub x1 x2) x3) x4) (o.mul (c (d * d')) (o.add (o.add x5 x6) x7))))
    (o.add (o.mul (c (d * d' * Q)) w) (o.mul (c (d * d')) s))

def Fall (o : Ops α) (pu pv : Bool) (ku kv a Q B0 B1 d d' ka l0 l1 ka' l0' l1' kuu kvv kuv : Int) (C H M J M' J' T I y1 y2 y3 y4 y5 y6 : α) : α :=
  F o a Q d d' ka ka' kuu kvv kuv (side o pu ku Q B0 B1 l0 l1 C H M J) (side o pv kv Q B0 B1 l0' l1' C H M' J') H J J' T I y1 y2 y3 y4 y5 y6

/-- `Fall` for a cell and two of its types -/
def Fty (o : Ops α) (S : Cell) (x y : Ty) (C H M J M' J' T I y1 y2 y3 y4 y5 y6 : α) : α :=
  Fall o (S.pos x) (S.pos y) (Int.ofNat x.k) (Int.ofNat y.k) S.a (Int.ofNat S.Q) S.B0 S.B1 (Int.ofNat x.d) (Int.ofNat y.d) x.ka x.l0 x.l1 y.ka y.l0 y.l1
    (S.K x x) (S.K y y) (S.K x y) C H M J M' J' T I y1 y2 y3 y4 y5 y6

/-- declared degrees in t, c, m_u, m_v -/
def degs : List Nat := [3, 5, 3, 3]

/-- test of one box -/
def leaf (S : Cell) (msk : Nat) (x y : Ty) (b0 b1 b2 b3 : Iv) (y1 y2 y3 y4 y5 y6 : Nat) : Bool :=
  ok S.W msk
    (Fty zops S x y (b0.num (Nat.mul S.W 4)) (b0.den (Nat.mul S.W 4)) (b1.num (Nat.mul S.W 24)) (b1.den (Nat.mul S.W 24))
      (b2.num (Nat.mul S.W 96)) (b2.den (Nat.mul S.W 96)) (b3.num (Nat.mul S.W 1)) (b3.den (Nat.mul S.W 1)) ⟨y1, 0⟩ ⟨y2, 0⟩ ⟨y3, 0⟩ ⟨y4, 0⟩ ⟨y5, 0⟩ ⟨y6, 0⟩)
    (Fty bops S x y b0.bnum b0.bden b1.bnum b1.bden b2.bnum b2.bden b3.bnum b3.bden y1 y2 y3 y4 y5 y6)

/-- a tree of bisections; variables 0 = c, 1 = m_u, 2 = m_v, 3 = t -/
def chk (S : Cell) (msk : Nat) (x y : Ty) : Tree → Iv → Iv → Iv → Iv → Bool
  | .L y1 y2 y3 y4 y5 y6, b0, b1, b2, b3 => leaf S msk x y b0 b1 b2 b3 y1 y2 y3 y4 y5 y6
  | .S 0 a b, b0, b1, b2, b3 => chk S msk x y a (lo b0) b1 b2 b3 && chk S msk x y b (hi b0) b1 b2 b3
  | .S 1 a b, b0, b1, b2, b3 => chk S msk x y a b0 (lo b1) b2 b3 && chk S msk x y b b0 (hi b1) b2 b3
  | .S 2 a b, b0, b1, b2, b3 => chk S msk x y a b0 b1 (lo b2) b3 && chk S msk x y b b0 b1 (hi b2) b3
  | .S _ a b, b0, b1, b2, b3 => chk S msk x y a b0 b1 b2 (lo b3) && chk S msk x y b b0 b1 b2 (hi b3)

/-- the root box of a pair of types; `t ∈ [-1/2, 2]` -/
def okPair (S : Cell) (x y : Ty) (T : Tree) : Bool :=
  chk S (mask S.W 384) x y T ⟨S.c0, S.c1, S.Cd⟩ ⟨0, x.cap, S.U⟩ ⟨0, y.cap, S.U⟩ ⟨-1, 4, 2⟩

/-- one tree for each unordered pair of types with positive cap -/
def okRow (S : Cell) (x : Ty) : List Ty → List Tree → Bool
  | [], _ => true
  | _ :: _, [] => false
  | y :: l, t :: ts => okPair S x y t && okRow S x l ts
def okAll (S : Cell) : List Ty → List (List Tree) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: l, ts :: r => okRow S x (x :: l) ts && okAll S l r
def Cell.act (S : Cell) : List Ty := S.ty.filter fun t => decide (0 < t.cap)

/-! The static conditions, over the rational numbers. -/

/-- `f0 + f1 c + f2 c² ≥ 0` on `[l, h]`, by the Bernstein coefficients -/
def qn (f0 f1 f2 l h : Rat) : Bool :=
  decide (0 ≤ f0 + f1 * l + f2 * l * l) && (decide (0 ≤ 2 * f0 + f1 * (l + h) + 2 * f2 * l * h) && decide (0 ≤ f0 + f1 * h + f2 * h * h))

/-- rational lower bounds of `√(4 + j²)/2` -/
def root : Nat → Rat
  | 0 => 1 | 1 => 1118033/1000000 | 2 => 1414213/1000000 | _ => 1802775/1000000

/-- `max(0, s - 2c, s/2 - c + root) ≥ a + b(c)(s - 2c)` on `[l, h]`, `s = k + k'`, by subdivision -/
def k2 (a β0 β1 : Rat) (s j : Nat) : Nat → Rat → Rat → Bool
  | 0, _, _ => false
  | n + 1, l, h => qn (-(a + β0 * s)) (2 * β0 - β1 * s) (2 * β1) l h || (qn (s - (a + β0 * s)) (2 * β0 - β1 * s - 2) (2 * β1) l h ||
      (qn (s / 2 + root j - (a + β0 * s)) (2 * β0 - β1 * s - 1) (2 * β1) l h || (k2 a β0 β1 s j n l ((l + h) / 2) && k2 a β0 β1 s j n ((l + h) / 2) h)))

def Cell.a' (S : Cell) : Rat := S.a / S.Q
def Cell.β0 (S : Cell) : Rat := S.B0 / S.Q
def Cell.β1 (S : Cell) : Rat := S.B1 / S.Q
def Cell.l (S : Cell) : Rat := S.c0 / S.Cd
def Cell.h (S : Cell) : Rat := S.c1 / S.Cd

/-- conditions on one type: sign of `p`, `G < a → m < cap`, multipliers, range of `t` -/
def tyOK (S : Cell) (t : Ty) : Bool :=
  let a := S.a'; let β0 := S.β0; let β1 := S.β1; let l := S.l; let h := S.h; let m : Rat := t.cap / S.U; let k : Rat := t.k
  (S.pos t || decide (t.k * S.Cd ≤ S.c0)) && (decide (0 ≤ t.cap) && (decide (2 ≤ t.d) && (decide (t.ka ≤ S.Q) && (decide (0 ≤ t.l0) && (decide (0 ≤ t.l0 * S.U + t.l1 * t.cap) &&
  ((bif S.pos t then qn (m + (1 - β0) * k - a) (-(1 - β0) - β1 * k) β1 l h else qn (m - β0 * k - a) (β0 - β1 * k) β1 l h) &&
  (decide (t.cap ≤ 0) || (qn (3 / 2 - a + (1 - β0) * k) (-(1 - β0) - β1 * k) β1 l h &&
    (qn (2 - a - β0 * k) (β0 - β1 * k) β1 l h || (S.pos t && qn (2 * (1 - β0) - a) (-(2 * β1)) 0 l h))))))))))

def static (S : Cell) (Δ : Nat) : Bool :=
  (decide (0 < S.Cd ∧ 0 < S.Q ∧ 0 < S.U ∧ 0 < S.W ∧ 0 < S.kq ∧ S.kq * (S.Qw * S.Qw) = S.Q ∧ S.c0 < S.c1 ∧ 0 < S.a)) &&
  (qn S.β0 S.β1 0 S.l S.h && (qn (1 - S.β0) (-S.β1) 0 S.l S.h && (S.ty.all (tyOK S) &&
  (((List.range (Δ + 1)).all fun k => (List.range (k + 1)).all fun d => decide (d < 2) || S.ty.any fun t => decide (t.k = k ∧ t.d = d)) &&
  ((List.range (Δ + 1)).all fun k => (List.range (Δ + 1 - k)).all fun j => decide (k = 0) || k2 S.a' S.β0 S.β1 (k + (k + j)) j 26 S.l S.h)))))

/-- the certificate of a cell is complete and correct, for maximum degree `Δ ≤ 4` -/
structure Good (S : Cell) (Δ : Nat) : Prop where
  Δ4 : Δ ≤ 4
  st : static S Δ = true
  ok : ∃ ts, okAll S S.act ts = true
end Md
