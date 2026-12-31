/-
The polynomial of the edge certificate for graphs of bounded mean degree (LE ≥ 4n/(3n-2) τ if 2m/|V| ≤ c), written for arbitrary
operations (`Kron.Ops`), and the certificate checker. Here `a = 2n/(3n-2)`, `b = 2(n-1)/(3n-2)`.
The state of an end is (d, p, m): degree, diagonal entry, `m = min(μ, ν)`. Numerators: p = P/H, m = M/J, t = T/I.
-/
import Kron
namespace Bdg
open Kron

/-- A cell of states: degrees `d1..d2`, `p ∈ [p0/Pd, p1/Pd]`, `m ∈ [m0/U, m1/U]`, and the multipliers in units of `1/Q`:
κ = k0 + k1 p, λ = l0 + l1 p + l2 m, q = q0 + q1 p + q2 m, r = r0 + r1 p, s. `pos` says that `p ≥ 0` in the cell (otherwise `p ≤ 0`);
`hand` marks the cells for which the pairs are treated by Lemma H. -/
structure Cell where
  (hand pos : Bool) (d1 d2 : Nat) (p0 p1 m0 m1 : Int) (k0 k1 l0 l1 l2 q0 q1 q2 r0 r1 s : Int)

/-- numerators at one end -/
structure Sd (α : Type _) where
  (al be ga D nx mx px hx mu nu G : α)

variable {α : Type _}

/-- `n`, `Q` as above, `d` the degree -/
def side (o : Ops α) (C : Cell) (n Q d : Int) (P H M J T I : α) : Sd α :=
  let c := fun (n : Int) => o.int n
  let ap := bif C.pos then P else o.sub (c 0) P
  let MH := o.mul M H
  let HJ := o.mul H J
  let aJ := o.mul ap J
  let D := o.add MH aJ
  let mu := bif C.pos then D else MH
  let nu := bif C.pos then MH else D
  let G := o.add (o.mul (c (3 * n - 2)) MH) (o.mul (c (bif C.pos then n else 2 * n - 2)) aJ)
  let k := o.add (o.mul (c C.k0) H) (o.mul (c C.k1) P)
  let PJ := o.mul P J
  let l := o.add (o.add (o.mul (c C.l0) HJ) (o.mul (c C.l1) PJ)) (o.mul (c C.l2) MH)
  let q := o.add (o.add (o.mul (c C.q0) HJ) (o.mul (c C.q1) PJ)) (o.mul (c C.q2) MH)
  let r := o.add (o.mul (c C.r0) H) (o.mul (c C.r1) P)
  let I2 := o.mul I I
  let T2 := o.mul T T
  let R := o.sub I T
  let rM := o.mul r M
  let a1 := o.sub (o.mul (c (Q * Q * Q)) (o.sub (o.mul (c (d + 1)) G) (o.mul (c (2 * n * d)) HJ))) (o.mul (c ((3 * n - 2) * (Q * Q))) (o.mul k M))
  let a2 := o.mul HJ (o.add (o.mul (o.mul k J) (o.mul T R)) (o.add (o.mul (o.add l rM) T2) (o.mul q (o.mul R R))))
  let a3 := o.mul (o.mul r (o.mul ap (o.mul J J))) (o.sub (o.mul (c (2 * Q * C.s)) (o.mul T I)) (o.mul (c (C.s * C.s)) I2))
  { al := o.add (o.mul (o.mul D a1) I2) (o.add (o.mul (c (d * (3 * n - 2) * (Q * Q))) a2) (o.mul (c (d * (3 * n - 2))) a3))
    be := o.mul D (o.add l rM)
    ga := o.mul D q
    D := D
    nx := o.mul D nu
    mx := o.mul D mu
    px := o.mul D PJ
    hx := o.mul D HJ
    mu := mu
    nu := nu
    G := G }

/-- Numerator of `D_u D_v E - (y1 + y5 D_u D_v)(μμ' - t²) - (y2 + y6 D_u D_v)(νν' - (1-t)²) - y3 (a - G_u) - y4 (a - G_v)`. -/
def F (o : Ops α) (n Q d d' : Int) (u v : Sd α) (hu hv T I y1 y2 y3 y4 y5 y6 : α) : α :=
  let c := fun (n : Int) => o.int n
  let I2 := o.mul I I
  let R := o.sub I T
  let hh := o.mul hu hv
  let DD := o.mul u.D v.D
  let t1 := o.add (o.mul (c d') (o.mul u.al (o.mul v.D hv))) (o.mul (c d) (o.mul v.al (o.mul u.D hu)))
  let b1 := o.mul (c d') (o.add (o.mul u.be (o.add (o.mul (c d) v.nx) v.px)) (o.mul u.ga (o.sub (o.add (o.mul (c d) v.mx) (o.mul (c (d' - 1)) v.hx)) v.px)))
  let b2 := o.mul (c d) (o.add (o.mul v.be (o.add (o.mul (c d') u.nx) u.px)) (o.mul v.ga (o.sub (o.add (o.mul (c d') u.mx) (o.mul (c (d - 1)) u.hx)) u.px)))
  let g1 := o.sub (o.mul (o.mul u.mu v.mu) I2) (o.mul (o.mul T T) hh)
  let g2 := o.sub (o.mul (o.mul u.nu v.nu) I2) (o.mul (o.mul R R) hh)
  let w1 := o.add (o.mul (o.add (o.mul y1 hh) (o.mul y5 DD)) g1) (o.mul (o.add (o.mul y2 hh) (o.mul y6 DD)) g2)
  let s1 := o.mul (o.mul y3 (o.sub (o.mul (c (2 * n)) hu) u.G)) hv
  let s2 := o.mul (o.mul y4 (o.sub (o.mul (c (2 * n)) hv) v.G)) hu
  o.sub (o.mul (c 4096) (o.sub t1 (o.mul (o.mul (c ((3 * n - 2) * (Q * Q))) (o.add b1 b2)) I2)))
    (o.add (o.mul (c (d * d' * (3 * n - 2) * (Q * Q * Q))) w1) (o.mul (c (d * d' * (Q * Q * Q))) (o.mul (o.mul hh I2) (o.add s1 s2))))

def Fall (o : Ops α) (Cu Cv : Cell) (n Q d d' : Int) (Pu Hu Mu Ju Pv Hv Mv Jv T I y1 y2 y3 y4 y5 y6 : α) : α :=
  F o n Q d d' (side o Cu n Q d Pu Hu Mu Ju T I) (side o Cv n Q d' Pv Hv Mv Jv T I) (o.mul Hu Ju) (o.mul Hv Jv) T I y1 y2 y3 y4 y5 y6

inductive Tree where
  | S (k : Nat) (a b : Tree)            -- bisect variable k (0 = p_u, 1 = m_u, 2 = p_v, 3 = m_v, 4 = t)
  | L (y1 y2 y3 y4 y5 y6 : Nat)         -- multipliers, in units of 1/4096

def lo (b : Iv) : Iv := ⟨Int.mul 2 b.l, Int.add b.l b.u, Nat.mul 2 b.d⟩
def hi (b : Iv) : Iv := ⟨Int.add b.l b.u, Int.mul 2 b.u, Nat.mul 2 b.d⟩

/-- declared degrees in t, p_u, m_u, p_v, m_v -/
def degs : List Nat := [2, 2, 2, 2, 2]

/-- test of one box -/
def leaf (W msk : Nat) (Cu Cv : Cell) (n Q d d' : Int) (b0 b1 b2 b3 b4 : Iv) (y1 y2 y3 y4 y5 y6 : Nat) : Bool :=
  ok W msk
    (Fall zops Cu Cv n Q d d' (b0.num (Nat.mul W 3)) (b0.den (Nat.mul W 3)) (b1.num (Nat.mul W 9)) (b1.den (Nat.mul W 9))
      (b2.num (Nat.mul W 27)) (b2.den (Nat.mul W 27)) (b3.num (Nat.mul W 81)) (b3.den (Nat.mul W 81))
      (b4.num (Nat.mul W 1)) (b4.den (Nat.mul W 1)) ⟨y1, 0⟩ ⟨y2, 0⟩ ⟨y3, 0⟩ ⟨y4, 0⟩ ⟨y5, 0⟩ ⟨y6, 0⟩)
    (Fall bops Cu Cv n Q d d' b0.bnum b0.bden b1.bnum b1.bden b2.bnum b2.bden b3.bnum b3.bden b4.bnum b4.bden y1 y2 y3 y4 y5 y6)

def chk (W msk : Nat) (Cu Cv : Cell) (n Q d d' : Int) : Tree → Iv → Iv → Iv → Iv → Iv → Bool
  | .L y1 y2 y3 y4 y5 y6, b0, b1, b2, b3, b4 => leaf W msk Cu Cv n Q d d' b0 b1 b2 b3 b4 y1 y2 y3 y4 y5 y6
  | .S 0 a b, b0, b1, b2, b3, b4 => chk W msk Cu Cv n Q d d' a (lo b0) b1 b2 b3 b4 && chk W msk Cu Cv n Q d d' b (hi b0) b1 b2 b3 b4
  | .S 1 a b, b0, b1, b2, b3, b4 => chk W msk Cu Cv n Q d d' a b0 (lo b1) b2 b3 b4 && chk W msk Cu Cv n Q d d' b b0 (hi b1) b2 b3 b4
  | .S 2 a b, b0, b1, b2, b3, b4 => chk W msk Cu Cv n Q d d' a b0 b1 (lo b2) b3 b4 && chk W msk Cu Cv n Q d d' b b0 b1 (hi b2) b3 b4
  | .S 3 a b, b0, b1, b2, b3, b4 => chk W msk Cu Cv n Q d d' a b0 b1 b2 (lo b3) b4 && chk W msk Cu Cv n Q d d' b b0 b1 b2 (hi b3) b4
  | .S _ a b, b0, b1, b2, b3, b4 => chk W msk Cu Cv n Q d d' a b0 b1 b2 b3 (lo b4) && chk W msk Cu Cv n Q d d' b b0 b1 b2 b3 (hi b4)

/-- Certificate data: `n`, the mean degree bound `c = cN/cD`, units `1/Pd`, `1/U`, `1/Q`, slot width `W`, and the cells, grouped into
strips of equal degree range and equal `p`-interval. -/
structure Par where (n cN cD Pd U Q W : Nat) (strips : List (List Cell))

def Par.cells (s : Par) : List Cell := s.strips.flatMap id
/-- a cell together with an extreme degree -/
abbrev St := Cell × Nat
def Par.states (s : Par) : List St := s.cells.flatMap fun c => [(c, c.d2), (c, c.d1)]

def okPair (s : Par) (x y : St) (t : Tree) : Bool :=
  chk s.W (mask s.W 243) x.1 y.1 (Int.ofNat s.n) (Int.ofNat s.Q) (Int.ofNat x.2) (Int.ofNat y.2) t ⟨x.1.p0, x.1.p1, s.Pd⟩ ⟨x.1.m0, x.1.m1, s.U⟩
    ⟨y.1.p0, y.1.p1, s.Pd⟩ ⟨y.1.m0, y.1.m1, s.U⟩ ⟨-1, Int.mul 2 (Int.sub (Int.ofNat s.n) 1), Nat.sub s.n 1⟩

/-- trees for the pairs `(x, y)`, `y ∈ l`; pairs of two hand cells are left out -/
def okRowAux (s : Par) (x : St) : List St → List Tree → Bool
  | [], _ => true
  | y :: l, ts => match x.1.hand && y.1.hand with
    | true => okRowAux s x l ts
    | false => match ts with
      | [] => false
      | t :: ts => okPair s x y t && okRowAux s x l ts
def okRow (s : Par) : List St → List Tree → Bool
  | [], _ => false
  | x :: l, ts => okRowAux s x (x :: l) ts

/-- `f0 + f1 p + f2 m ≥ 0` at the corners of the cell -/
def nn (s : Par) (c : Cell) (f0 f1 f2 : Int) : Bool :=
  let v := fun (p m : Int) => decide (0 ≤ f0 * (s.Pd * s.U) + f1 * (p * s.U) + f2 * (m * s.Pd))
  v c.p0 c.m0 && (v c.p0 c.m1 && (v c.p1 c.m0 && v c.p1 c.m1))

def cellOK (s : Par) (c : Cell) : Bool :=
  decide (2 ≤ c.d1 ∧ c.d1 ≤ c.d2 ∧ c.p0 < c.p1 ∧ c.m0 < c.m1) && ((bif c.pos then decide (0 ≤ c.p0 ∧ c.r0 = 0 ∧ c.r1 = 0) else decide (c.p1 ≤ 0)) &&
  (nn s c c.k0 c.k1 0 && (nn s c (s.Q - c.k0) (-c.k1) 0 && (nn s c c.l0 c.l1 c.l2 && (nn s c c.q0 c.q1 c.q2 && (nn s c c.r0 c.r1 0 &&
  (bif c.hand then !c.pos && decide (c.d2 + 1 ≤ s.n ∧ c.k0 = s.Q ∧ c.k1 = 0 ∧ c.l0 = 0 ∧ c.l1 = 0 ∧ c.l2 = 0 ∧ c.q0 = 0 ∧ c.q1 = 0 ∧ c.q2 = 0
    ∧ c.r0 = 0 ∧ c.r1 = 0) else true)))))))

/-- the cells of the list have the header of `h` and their `m`-intervals cover `[cur, tN/tD]` -/
def covM (h : Cell) (tN tD : Int) : Int → List Cell → Bool
  | _, [] => false
  | cur, c :: l => decide (c.pos = h.pos ∧ c.d1 = h.d1 ∧ c.d2 = h.d2 ∧ c.p0 = h.p0 ∧ c.p1 = h.p1 ∧ c.m0 ≤ cur) &&
      (decide (tN ≤ c.m1 * tD) || covM h tN tD c.m1 l)

/-- upper bound of `m` (from `G ≤ a`) on the strip of `h`: `(target)/(3n-2)/Pd` in units of `1/U` -/
def target (s : Par) (h : Cell) : Int :=
  s.U * (bif h.pos then 2 * s.n * s.Pd - s.n * h.p0 else 2 * s.n * s.Pd + (2 * s.n - 2) * h.p1)

/-- the strips that contain the degree `d` cover the states with `p ∈ [cur/Pd, 2]` -/
def covP (s : Par) (d : Nat) : Int → List (List Cell) → Bool
  | _, [] => false
  | cur, [] :: l => covP s d cur l
  | cur, (h :: t) :: l => match decide (h.d1 ≤ d ∧ d ≤ h.d2) with
    | false => covP s d cur l
    | true => (decide (h.p0 ≤ cur) && covM h (target s h) ((3 * s.n - 2) * s.Pd) 0 (h :: t)) && (decide (2 * s.Pd ≤ h.p1) || covP s d h.p1 l)

/-- where the covering for the degree `d` has to begin: `max (d - c, -n/(n-1))`, rounded down -/
def start (s : Par) (d : Nat) : Int := max ((d * s.cD - s.cN) * s.Pd / s.cD) (-(s.n * s.Pd) / (s.n - 1))

def static (s : Par) : Bool :=
  decide (3 ≤ s.n ∧ 0 < s.cD ∧ 0 < s.Pd ∧ 0 < s.U ∧ 0 < s.Q ∧ 0 < s.W ∧ s.cN < (s.n + 1) * s.cD) && (s.cells.all (cellOK s) &&
  (List.range (s.n + 3)).all fun d => decide (d < 2) || covP s d (start s d) s.strips)

/-- the certificate is complete and correct -/
structure Good (s : Par) : Prop where
  st : static s = true
  rows : ∀ a < s.states.length, ∃ ts, okRow s (s.states.drop a) ts = true
end Bdg
