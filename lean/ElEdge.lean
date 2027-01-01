/-
Edge certificate for LE ≥ (8/5) τ on a slice `[cl, ch]` of mean degrees (elementary induction with a penalty for lost edges):
the polynomial, written for arbitrary operations (`Kron.Ops`), the checker and the side conditions.
Here `a = 4/5`, `b = B/Q`; the state of a vertex is (j, d, m), `p = j - c`, `m = min(μ, ν)`. Numerators: c = Cn/H, m = M/J, t = T/I.
-/
import Kron
namespace El
open Kron

/-- A cell of states: the number `j`, degrees `d1..d2`, `m ∈ [m0/U, m1/U]`; `pos`: `p ≥ 0`, otherwise `p ≤ 0`. In units of `1/Q`: the penalty `de` of `j`,
the bound `bd` for `G` in the cell, and the multipliers κ = k0 + k1 m, λ = l0 + l1 m, r = r0 + r1 m, ζ = z0 + z1 m. `w`: the values of the kernels.
`hand` marks the cells whose pairs are treated by Lemma H. -/
structure Cell where
  (hand pos : Bool) (j d1 d2 : Nat) (m0 m1 : Int) (de bd : Int) (k0 k1 l0 l1 r0 r1 z0 z1 : Int) (w : List Int)

/-- numerators at one end -/
structure Sd (α : Type _) where
  (al be D nx px zn mu nu G : α)

/-- `∑ th_g w_g w'_g` -/
def dot : List Int → List Int → List Int → Int
  | t :: l, x :: u, y :: v => Int.add (Int.mul t (Int.mul x y)) (dot l u v)
  | _, _, _ => 0

/-- constants of a slice, in units of `1/Q`: `A = a Q`, `B = b Q`, and the weights of the kernels -/
structure Con where (Q A B : Int) (th : List Int)

variable {α : Type _}

/-- `d` the degree, `de'` the penalty at the other end, `z` the number `z_uv` in units of 1/64 -/
def side (o : Ops α) (k : Con) (C : Cell) (d de' z : Int) (Cn H M J T I : α) : Sd α :=
  let c := fun (n : Int) => o.int n
  let P := o.sub (o.mul (c C.j) H) Cn
  let ap := bif C.pos then P else o.sub Cn (o.mul (c C.j) H)
  let HJ := o.mul H J
  let MH := o.mul M H
  let D := o.add MH (o.mul ap J)
  let mu := bif C.pos then D else MH
  let nu := bif C.pos then MH else D
  let PJ := o.mul P J
  let G := o.sub (o.mul (c k.Q) mu) (o.mul (c k.B) PJ)
  let g := o.add (o.mul (c (d + 1)) G) (o.mul (c ((d + 1) * (C.j - d) * C.de - d * k.A - d * (d - 1) * de')) HJ)
  let kn := o.add (o.mul (c C.k0) J) (o.mul (c C.k1) M)
  let ln := o.add (o.mul (c C.l0) J) (o.mul (c C.l1) M)
  let rn := o.add (o.mul (c C.r0) J) (o.mul (c C.r1) M)
  let zn := o.add (o.mul (c C.z0) J) (o.mul (c C.z1) M)
  let K := c (dot k.th C.w C.w)
  let H2 := o.mul H H
  let I2 := o.mul I I
  let T2 := o.mul T T
  let TT := o.mul T (o.sub I T)
  let rM := o.mul rn M
  let a0 := o.sub (o.sub (o.mul J g) (o.mul H (o.mul kn M))) (o.mul (c d) (o.mul zn mu))
  let a1 := o.sub (o.mul I2 (o.sub (o.mul H2 a0) (o.mul K (o.mul mu (o.mul P (o.add mu nu)))))) (o.mul (o.mul K (o.mul (c d) nu)) (o.mul TT (o.mul H2 J)))
  let a2 := o.mul (o.mul H (o.mul H2 J)) (o.add (o.mul (o.mul (c 4) H) (o.add (o.mul J (o.add (o.mul kn TT) (o.mul ln T2))) (o.mul rM T2)))
    (o.mul (o.mul J (o.mul rn ap)) (o.mul (o.sub (o.mul (c 4) T) I) I)))
  { al := o.add (o.mul (o.mul (c 4) D) a1) (o.mul (c d) a2)
    be := o.mul D (o.add (o.mul (c 4096) (o.add (o.mul ln J) rM)) (o.mul (c (z * z)) (o.mul zn J)))
    D := D
    nx := o.mul D nu
    px := o.mul D PJ
    zn := zn
    mu := mu
    nu := nu
    G := G }

/-- Numerator of `D_u D_v E' - (y1 + y5 D_u D_v)(μμ' - t²) - (y2 + y6 D_u D_v)(νν' - (1-t)²) - y3 (B_u - G_u) - y4 (B_v - G_v)`. -/
def F (o : Ops α) (k : Con) (Cu Cv : Cell) (d d' zu zv : Int) (u v : Sd α) (H Ju Jv T I y1 y2 y3 y4 y5 y6 : α) : α :=
  let c := fun (n : Int) => o.int n
  let H2 := o.mul H H
  let H3 := o.mul H2 H
  let I2 := o.mul I I
  let I3 := o.mul I2 I
  let JJ := o.mul Ju Jv
  let HJ := o.mul H2 JJ
  let DD := o.mul u.D v.D
  let R := o.sub I T
  let t1 := o.mul (o.mul (c 4096) I) (o.add (o.mul (o.mul (c d') u.al) (o.mul v.D (o.mul Jv Jv))) (o.mul (o.mul (c d) v.al) (o.mul u.D (o.mul Ju Ju))))
  let b1 := o.mul (o.mul (o.mul (c 4) H2) I3) (o.add (o.mul (o.mul (c d') u.be) (o.mul Jv (o.add (o.mul (c d) v.nx) v.px)))
    (o.mul (o.mul (c d) v.be) (o.mul Ju (o.add (o.mul (c d') u.nx) u.px))))
  let c1 := o.mul (o.mul (o.mul (c (512 * (d * d'))) DD) (o.mul (o.mul T I2) (o.mul H3 JJ))) (o.add (o.mul (o.mul (c zu) u.zn) Jv) (o.mul (o.mul (c zv) v.zn) Ju))
  let k1 := o.mul (o.mul (c (32768 * (d * d') * dot k.th Cu.w Cv.w)) (o.mul T (o.mul T T))) (o.mul DD (o.mul H3 (o.mul JJ JJ)))
  let g1 := o.sub (o.mul (o.mul u.mu v.mu) I2) (o.mul (o.mul T T) HJ)
  let g2 := o.sub (o.mul (o.mul u.nu v.nu) I2) (o.mul (o.mul R R) HJ)
  let w1 := o.mul (o.mul (o.mul (c (k.Q * (d * d'))) H) (o.mul JJ I)) (o.add (o.mul (o.add (o.mul y1 HJ) (o.mul y5 DD)) g1) (o.mul (o.add (o.mul y2 HJ) (o.mul y6 DD)) g2))
  let s1 := o.mul (o.mul y3 (o.sub (o.mul (c Cu.bd) (o.mul H Ju)) u.G)) Jv
  let s2 := o.mul (o.mul y4 (o.sub (o.mul (c Cv.bd) (o.mul H Jv)) v.G)) Ju
  let w2 := o.mul (o.mul (c (d * d')) (o.mul I3 (o.mul (o.mul H2 H2) (o.mul JJ JJ)))) (o.add s1 s2)
  o.sub (o.add t1 (o.add c1 k1)) (o.add b1 (o.mul (c 4) (o.add w1 w2)))

def Fall (o : Ops α) (k : Con) (Cu Cv : Cell) (d d' zu zv : Int) (Cn H Mu Ju Mv Jv T I y1 y2 y3 y4 y5 y6 : α) : α :=
  F o k Cu Cv d d' zu zv (side o k Cu d Cv.de zu Cn H Mu Ju T I) (side o k Cv d' Cu.de zv Cn H Mv Jv T I) H Ju Jv T I y1 y2 y3 y4 y5 y6

structure Ys where (y1 y2 y3 y4 y5 y6 : Nat)
inductive Tree where
  | S (k : Nat) (a b : Tree)               -- bisect variable k (0 = c, 1 = m_u, 2 = m_v, 3 = t)
  | L (zu zv : Nat) (ys : List Ys)         -- z in units 1/64; for each pair of end degrees six multipliers in units of 1/4096

def lo (b : Iv) : Iv := ⟨Int.mul 2 b.l, Int.add b.l b.u, Nat.mul 2 b.d⟩
def hi (b : Iv) : Iv := ⟨Int.add b.l b.u, Int.mul 2 b.u, Nat.mul 2 b.d⟩

/-- declared degrees in t, c, m_u, m_v -/
def degs : List Nat := [3, 5, 3, 3]

/-- test of one box for one pair of degrees; the shifts of t, c, m_u, m_v are W, 4W, 24W, 96W -/
def leaf (W msk : Nat) (k : Con) (Cu Cv : Cell) (d d' : Int) (zu zv : Nat) (bc bu bv bt : Iv) (y : Ys) : Bool :=
  ok W msk
    (Fall zops k Cu Cv d d' (Int.ofNat zu) (Int.ofNat zv) (bc.num (Nat.mul W 4)) (bc.den (Nat.mul W 4)) (bu.num (Nat.mul W 24)) (bu.den (Nat.mul W 24))
      (bv.num (Nat.mul W 96)) (bv.den (Nat.mul W 96)) (bt.num (Nat.mul W 1)) (bt.den (Nat.mul W 1)) ⟨y.y1, 0⟩ ⟨y.y2, 0⟩ ⟨y.y3, 0⟩ ⟨y.y4, 0⟩ ⟨y.y5, 0⟩ ⟨y.y6, 0⟩)
    (Fall bops k Cu Cv d d' (Int.ofNat zu) (Int.ofNat zv) bc.bnum bc.bden bu.bnum bu.bden bv.bnum bv.bden bt.bnum bt.bden y.y1 y.y2 y.y3 y.y4 y.y5 y.y6)

/-- the same box for all pairs of end degrees, with the same `z` -/
def leaves (W msk : Nat) (k : Con) (Cu Cv : Cell) (zu zv : Nat) (bc bu bv bt : Iv) : List (Nat × Nat) → List Ys → Bool
  | [], _ => true
  | _ :: _, [] => false
  | e :: l, y :: ys => leaf W msk k Cu Cv (Int.ofNat e.1) (Int.ofNat e.2) zu zv bc bu bv bt y && leaves W msk k Cu Cv zu zv bc bu bv bt l ys

def chk (W msk : Nat) (k : Con) (Cu Cv : Cell) (es : List (Nat × Nat)) : Tree → Iv → Iv → Iv → Iv → Bool
  | .L zu zv ys, bc, bu, bv, bt => leaves W msk k Cu Cv zu zv bc bu bv bt es ys
  | .S 0 a b, bc, bu, bv, bt => chk W msk k Cu Cv es a (lo bc) bu bv bt && chk W msk k Cu Cv es b (hi bc) bu bv bt
  | .S 1 a b, bc, bu, bv, bt => chk W msk k Cu Cv es a bc (lo bu) bv bt && chk W msk k Cu Cv es b bc (hi bu) bv bt
  | .S 2 a b, bc, bu, bv, bt => chk W msk k Cu Cv es a bc bu (lo bv) bt && chk W msk k Cu Cv es b bc bu (hi bv) bt
  | .S _ a b, bc, bu, bv, bt => chk W msk k Cu Cv es a bc bu bv (lo bt) && chk W msk k Cu Cv es b bc bu bv (hi bt)

/-- A certificate: the slice `[cl/cD, ch/cD]` lies in `[n, n+1]`; units `1/Q` and `1/U`; `Db` = largest penalty; slot width `W`;
the penalties of `j0, j0+1, …` (all others are 0); the cells. -/
structure Par where (n : Nat) (cl ch : Int) (cD : Nat) (k : Con) (Db : Int) (U W j0 : Nat) (del : List Int) (cells : List Cell)

/-- the end degrees of a cell -/
def ends (c : Cell) : List Nat := match Nat.beq c.d1 c.d2 with | true => [c.d2] | false => [c.d2, c.d1]
def pairs (x y : Cell) : List (Nat × Nat) := (ends x).flatMap fun d => (ends y).map fun e => (d, e)

def okPair (s : Par) (x y : Cell) (t : Tree) : Bool :=
  chk s.W (mask s.W 384) s.k x y (pairs x y) t ⟨s.cl, s.ch, s.cD⟩ ⟨x.m0, x.m1, s.U⟩ ⟨y.m0, y.m1, s.U⟩ ⟨-1, 2, 1⟩

/-- trees for the pairs `(x, y)`, `y ∈ l`; pairs of two hand cells are left out -/
def okRowAux (s : Par) (x : Cell) : List Cell → List Tree → Bool
  | [], _ => true
  | y :: l, ts => match x.hand && y.hand with
    | true => okRowAux s x l ts
    | false => match ts with
      | [] => false
      | t :: ts => okPair s x y t && okRowAux s x l ts
/-- part of the row that starts at the cell number `x`: second cells number `sk, …, sk + n - 1` of the cells from `x` on -/
def part (s : Par) (x sk n : Nat) (ts : List Tree) : Bool :=
  match s.cells.drop x with
  | [] => false
  | y :: l => okRowAux s y (((y :: l).drop sk).take n) ts

/-- penalty of `j`, in units of `1/Q` -/
def Par.de (s : Par) (j : Nat) : Int := if j < s.j0 then 0 else s.del.getD (j - s.j0) 0

/-- `Q · D · h(j - c)` at `c = e/cD`, where `h(p) = (1-b) p` for `p ≥ 0` and `-b p` for `p ≤ 0` -/
def hh (s : Par) (j : Nat) (e : Int) : Int := if s.n < j then (s.k.Q - s.k.B) * (j * s.cD - e) else s.k.B * (e - j * s.cD)

def nn (s : Par) (c : Cell) (f0 f1 : Int) : Bool := decide (0 ≤ f0 * s.U + f1 * c.m0) && decide (0 ≤ f0 * s.U + f1 * c.m1)

def cellOK (s : Par) (c : Cell) : Bool :=
  decide (1 ≤ c.d1 ∧ c.d1 ≤ c.d2 ∧ c.d2 ≤ c.j ∧ c.m0 < c.m1 ∧ c.de = s.de c.j ∧ c.bd = s.k.A + c.d2 * s.Db - (c.j - c.d2) * c.de) &&
  (bif c.pos then decide (s.n < c.j ∧ c.r0 = 0 ∧ c.r1 = 0) else decide (c.j ≤ s.n)) &&
  nn s c c.k0 c.k1 && nn s c (s.k.Q - c.k0) (-c.k1) && nn s c c.l0 c.l1 && nn s c c.r0 c.r1 && nn s c c.z0 c.z1 && decide (c.w.length ≤ 8) &&
  (bif c.hand then !c.pos && decide (c.de = 0 ∧ s.k.A * c.d2 ≤ (c.d2 + 1) * s.k.B ∧ c.k0 = s.k.Q ∧ c.k1 = 0 ∧ c.l0 = 0 ∧ c.l1 = 0 ∧ c.r0 = 0 ∧ c.r1 = 0 ∧
    c.z0 = 0 ∧ c.z1 = 0 ∧ 5 * c.m1 ≤ 4 * s.U) && c.w.all (fun x => decide (x = 0)) else true)

/-- the cells for (j, d) cover `[0, cov/U]` -/
def cov (j d : Nat) : Int → List Cell → Int
  | cur, [] => cur
  | cur, c :: l => if c.j = j ∧ c.d1 ≤ d ∧ d ≤ c.d2 ∧ (c.m0 ≤ 0 ∨ c.m0 ≤ cur) then cov j d (max cur c.m1) l else cov j d cur l

/-- the largest `m` of a state (j, d) at `c = e/cD`, times `Q cD` -/
def top (s : Par) (j d : Nat) (e : Int) : Int := (s.k.A + d * s.Db - (j - d) * s.de j) * s.cD - hh s j e

def static (s : Par) : Bool :=
  let j1 := s.j0 + s.del.length
  decide (0 < s.cD ∧ 0 < s.U ∧ 0 < s.W ∧ 0 < s.k.Q ∧ 0 < s.k.B ∧ s.k.B < s.k.Q ∧ 5 * s.k.A = 4 * s.k.Q ∧ 0 ≤ s.Db ∧ s.Db ≤ s.k.Q - s.k.B) &&
  decide (s.cl < s.ch ∧ s.n * s.cD ≤ s.cl ∧ s.ch ≤ (s.n + 1) * s.cD) &&
  decide (1 ≤ s.j0 ∧ s.j0 ≤ s.n + 1 ∧ s.n + 1 < j1) &&
  s.del.all (fun x => decide (0 ≤ x ∧ x ≤ s.Db)) && s.k.th.all (fun x => decide (0 ≤ x)) && decide (s.k.th.length ≤ 8) &&
  decide (0 ≤ hh s (s.j0 - 1) s.cl - (s.k.A + (s.j0 - 1) * s.Db) * s.cD) && decide (0 ≤ hh s j1 s.ch - (s.k.A + j1 * s.Db) * s.cD) &&
  decide ((s.k.A + j1 * s.Db) ^ 2 ≤ 8 * s.k.B * (s.k.Q - s.k.B)) &&
  s.cells.all (cellOK s) &&
  (List.range s.del.length).all fun i => let j := s.j0 + i; (List.range (j + 1)).all fun d => decide (d = 0) ||
    (let v := cov j d (-1) s.cells * (s.k.Q * s.cD); decide (s.U * top s j d s.cl ≤ v) && decide (s.U * top s j d s.ch ≤ v))

/-- the pair of cells number `x` and `x + y` is accepted (or both are hand cells) -/
def Acc (s : Par) (x y : Nat) : Prop := ∀ c c', s.cells[x]? = some c → s.cells[x + y]? = some c' → (c.hand && c'.hand) = false → ∃ T, okPair s c c' T = true

/-- the certificate is complete and correct -/
structure Good (s : Par) : Prop where
  st : static s = true
  acc : ∀ x y, x + y < s.cells.length → Acc s x y
end El
