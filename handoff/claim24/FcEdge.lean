/- Fractional-part theorem with a general constant `a = Ac/1000`: the polynomial of the edge inequality, the checker and the side conditions. This is a copy of Edge2.lean, Check2.lean and Cert2.lean with `a` in place of 4/5. -/
import Kron
namespace EdgeC
open Kron


/-- Multipliers on the cell `m ∈ [x0/U, x1/U]` for a vertex with `p = k - φ` and degree class `cl`
(0: degree 2, 1: degree ≥ 3). In units of 1/1024: κ = ka0 + ka1 m, λ = la0 + la1 m, the pairs `r1, …, r4` for the four
multipliers r_l (used if k = 0) and the pairs `w` for the functions w_g. -/
structure Cell where
  (k : Nat) (cl : Nat) (x0 x1 : Int) (ka0 ka1 la0 la1 : Int) (r1 r2 r3 r4 : Int × Int) (w : List (Int × Int))

/-- numerators at one end; degrees in (hf, hm, ht) -/
structure Sd (α : Type _) where
  (al : α)  -- [4,5,2]
  (be : α)  -- [1,3,0]
  (D : α)   -- [1,1]
  (nx : α)  -- D * ν [2,2]
  (px : α)  -- D * p * hm [2,2]
  (mu nu G : α) -- [1,1]

variable {α : Type _}

def dotW : List (Int × Int) → List (Int × Int) → (Int × Int → Int) → (Int × Int → Int) → Int
  | a :: l, b :: l', f, g => f a * g b + dotW l l' f g
  | _, _, _, _ => 0

/-- `r (40 s t - s²)`, numerators; `s` in units of 1/20 -/
def tR (o : Ops α) (M hm Tt t2 : α) (r : Int × Int) (s : Int) : α :=
  o.mul (o.add (o.mul (o.int r.1) hm) (o.mul (o.int r.2) M))
      (o.sub (o.mul (o.int (40 * s)) Tt) (o.mul (o.int (s * s)) t2))

/-- `b = B/1000`; `X = 6/d` -/
def side (o : Ops α) (C : Cell) (B Ac X : Int) (Phi hf M hm T ht : α) : Sd α :=
  let c := fun (n : Int) => o.int n
  let p := o.sub (o.mul (c C.k) hf) Phi
  let ap := bif Nat.beq C.k 0 then Phi else p
  let mf := o.mul M hf
  let D := o.add mf (o.mul ap hm)
  let mu := bif Nat.beq C.k 0 then mf else D
  let nu := bif Nat.beq C.k 0 then D else mf
  let G := o.add (o.mul (c 1000) mf) (o.mul (c (bif Nat.beq C.k 0 then B else 1000 - B)) (o.mul ap hm))
  let hf2 := o.mul hf hf
  let hm2 := o.mul hm hm
  let ht2 := o.mul ht ht
  let hh := o.mul hf hm
  let ka := o.add (o.mul (c C.ka0) hm) (o.mul (c C.ka1) M)
  let la := o.add (o.mul (c C.la0) hm) (o.mul (c C.la1) M)
  let K := o.add (o.mul (c (dotW C.w C.w Prod.fst Prod.fst)) hm2)
    (o.mul M (o.add (o.mul (c (2 * dotW C.w C.w Prod.fst Prod.snd)) hm) (o.mul (c (dotW C.w C.w Prod.snd Prod.snd)) M)))
  let tt := o.mul T (o.sub ht T)
  let T2 := o.mul T T
  let rs := bif Nat.beq C.k 0 then o.add (o.mul (c (C.r1.1 + C.r2.1 + C.r3.1 + C.r4.1)) hm) (o.mul (c (C.r1.2 + C.r2.2 + C.r3.2 + C.r4.2)) M) else c 0
  let hq := o.mul hf2 hm2
  let hhq := o.mul hh hq       -- [3,3]
  let a1 := o.sub (o.mul (c (1048576 * (6 + X))) G) (o.mul (c (6291456 * Ac)) hh)
  let a1 := o.sub (o.mul hm a1) (o.mul (c (1024000 * X)) (o.mul ka mf))   -- [1,2]
  let a2 := o.mul K (o.add (o.mul (o.mul (c (1000 * X)) (o.mul mu (o.mul p (o.add mu nu)))) ht2) (o.mul (o.mul (c 6000) nu) (o.mul tt (o.mul hf hh))))
  let a3 := o.mul (o.mul hh hq) (o.mul hf (o.mul hm (o.add (o.mul ka tt) (o.mul la T2))))
  let Tt := o.mul T ht
  let a4 := bif Nat.beq C.k 0 then
      o.add (o.mul (c 6144000) (o.mul (o.mul hf hhq) (o.mul (o.mul rs M) T2)))
        (o.mul (c 15360) (o.mul (o.mul hhq hm) (o.mul ap (o.add (tR o M hm Tt ht2 C.r1 0) (o.add (tR o M hm Tt ht2 C.r2 3) (o.add (tR o M hm Tt ht2 C.r3 6) (tR o M hm Tt ht2 C.r4 10))))))) else c 0
  { al := o.add (o.mul D (o.sub (o.mul (o.mul hq ht2) a1) a2)) (o.add (o.mul (c 6144000) a3) a4)
    be := o.mul (o.add (o.mul la hm) (o.mul rs M)) D
    D := D
    nx := o.mul D nu
    px := o.mul D (o.mul p hm)
    mu := mu
    nu := nu
    G := G }

/-- Numerator of `D_u D_v E - y_1 (μμ' - t²) - y_2 (νν' - (1-t)²) - y_3 (a - G_u) - y_4 (a - G_v)`. -/
def F (o : Ops α) (Cu Cv : Cell) (Ac Xu Xv : Int) (u v : Sd α) (hf Mu hu Mv hv T ht y1 y2 y3 y4 : α) : α :=
  let c := fun (n : Int) => o.int n
  let hu2 := o.mul hu hu
  let hv2 := o.mul hv hv
  let hf2 := o.mul hf hf
  let ht3 := o.mul ht (o.mul ht ht)
  let T2 := o.mul T T
  let r := o.sub ht T
  let huv := o.mul hu hv
  let hq := o.mul hu2 hv2
  let hfq := o.mul hf hq
  let t1 := o.mul (o.mul u.al v.D) (o.mul hv2 hv2)
  let t2 := o.mul (o.mul v.al u.D) (o.mul hu2 hu2)
  let b1 := o.mul (o.mul u.be (o.add (o.mul (c 6) v.nx) (o.mul (c Xu) v.px))) hv
  let b2 := o.mul (o.mul v.be (o.add (o.mul (c 6) u.nx) (o.mul (c Xv) u.px))) hu
  let K := o.add (o.add (o.mul (c (dotW Cu.w Cv.w Prod.fst Prod.fst)) huv) (o.mul (c (dotW Cu.w Cv.w Prod.snd Prod.fst)) (o.mul Mu hv)))
    (o.add (o.mul (c (dotW Cu.w Cv.w Prod.fst Prod.snd)) (o.mul hu Mv)) (o.mul (c (dotW Cu.w Cv.w Prod.snd Prod.snd)) (o.mul Mu Mv)))
  let DD := o.mul u.D v.D
  let k1 := o.mul (o.mul (c 12000) (o.mul K (o.mul T2 T))) (o.mul DD (o.mul huv hq))
  let g1 := o.sub (o.mul (o.mul u.mu v.mu) (o.mul ht ht)) (o.mul T2 (o.mul hf2 huv))
  let g2 := o.sub (o.mul (o.mul u.nu v.nu) (o.mul ht ht)) (o.mul (o.mul r r) (o.mul hf2 huv))
  let q := o.mul (o.mul hf2 hq) hf
  let w1 := o.mul (o.mul (o.mul (c 6144000) q) hq) (o.mul ht (o.add (o.mul y1 g1) (o.mul y2 g2)))
  let s1 := o.mul (o.mul y3 hv) (o.sub (o.mul (c Ac) (o.mul hf hu)) u.G)
  let s2 := o.mul (o.mul y4 hu) (o.sub (o.mul (c Ac) (o.mul hf hv)) v.G)
  let w2 := o.mul (o.mul (o.mul (c 6144) (o.mul q hf)) (o.mul hq ht3)) (o.add s1 s2)
  o.sub (o.add (o.mul ht (o.add t1 t2)) (o.mul (o.mul hf2 hf) k1))
    (o.add (o.mul (o.mul (o.mul (c 1024000) (o.mul hf hfq)) ht3) (o.add b1 b2)) (o.add w1 w2))


inductive Tree where
  | S (k : Nat) (a b : Tree)            -- bisect variable k (0 = φ, 1 = m_u, 2 = m_v, 3 = t)
  | L (y1 y2 y3 y4 : Nat)               -- multipliers, in units of 1/1024

def lo (b : Iv) : Iv := ⟨Int.mul 2 b.l, Int.add b.l b.u, Nat.mul 2 b.d⟩
def hi (b : Iv) : Iv := ⟨Int.add b.l b.u, Int.mul 2 b.u, Nat.mul 2 b.d⟩

/-- the polynomial, given numerators and denominators of φ, m_u, m_v, t -/
def Fall {α : Type _} (o : Ops α) (Cu Cv : Cell) (B Ac Xu Xv : Int) (Phi hf Mu hu Mv hv T ht y1 y2 y3 y4 : α) : α :=
  F o Cu Cv Ac Xu Xv (side o Cu B Ac Xu Phi hf Mu hu T ht) (side o Cv B Ac Xv Phi hf Mv hv T ht) hf Mu hu Mv hv T ht y1 y2 y3 y4

/-- declared degrees in t, φ, m_u, m_v -/
def degs : List Nat := [3, 5, 5, 5]

/-- test of one box; the shifts of t, φ, m_u, m_v are W, 4W·…, see `degs` -/
def leaf (W msk : Nat) (Cu Cv : Cell) (B Ac Xu Xv : Int) (bf bu bv bt : Iv) (y1 y2 y3 y4 : Nat) : Bool :=
  ok W msk
    (Fall zops Cu Cv B Ac Xu Xv (bf.num (Nat.mul W 4)) (bf.den (Nat.mul W 4)) (bu.num (Nat.mul W 24)) (bu.den (Nat.mul W 24))
      (bv.num (Nat.mul W 144)) (bv.den (Nat.mul W 144)) (bt.num (Nat.mul W 1)) (bt.den (Nat.mul W 1)) ⟨y1, 0⟩ ⟨y2, 0⟩ ⟨y3, 0⟩ ⟨y4, 0⟩)
    (Fall bops Cu Cv B Ac Xu Xv bf.bnum bf.bden bu.bnum bu.bden bv.bnum bv.bden bt.bnum bt.bden y1 y2 y3 y4)

def chk (W msk : Nat) (Cu Cv : Cell) (B Ac Xu Xv : Int) : Tree → Iv → Iv → Iv → Iv → Bool
  | .L y1 y2 y3 y4, bf, bu, bv, bt => leaf W msk Cu Cv B Ac Xu Xv bf bu bv bt y1 y2 y3 y4
  | .S 0 a b, bf, bu, bv, bt => chk W msk Cu Cv B Ac Xu Xv a (lo bf) bu bv bt && chk W msk Cu Cv B Ac Xu Xv b (hi bf) bu bv bt
  | .S 1 a b, bf, bu, bv, bt => chk W msk Cu Cv B Ac Xu Xv a bf (lo bu) bv bt && chk W msk Cu Cv B Ac Xu Xv b bf (hi bu) bv bt
  | .S 2 a b, bf, bu, bv, bt => chk W msk Cu Cv B Ac Xu Xv a bf bu (lo bv) bt && chk W msk Cu Cv B Ac Xu Xv b bf bu (hi bv) bt
  | .S _ a b, bf, bu, bv, bt => chk W msk Cu Cv B Ac Xu Xv a bf bu bv (lo bt) && chk W msk Cu Cv B Ac Xu Xv b bf bu bv (hi bt)

/-- a strip `φ ∈ [fl/fd, fu/fd]` with `b = B/1000`; the cell borders are in units of 1/U; `W` = slot width -/
structure Strip where (phi : Iv) (B Ac : Int) (U W : Nat) (cells : List Cell)

/-- values of 6/degree for a degree class -/
def Xs : Nat → List Int | 0 => [3] | _ => [2, 0]
def okPair (s : Strip) (Cu Cv : Cell) (Xu Xv : Int) (t : Tree) : Bool :=
  chk s.W (mask s.W 864) Cu Cv s.B s.Ac Xu Xv t s.phi ⟨Cu.x0, Cu.x1, s.U⟩ ⟨Cv.x0, Cv.x1, s.U⟩ ⟨-2, 2, 1⟩


/-- a state: a cell of `m`, and 6/degree -/
abbrev St := Cell × Int
def states (s : Strip) : List St := s.cells.flatMap fun c => (Xs c.cl).map fun x => (c, x)

/-- the first state of the list against all states of the list -/
def okRowAux (s : Strip) (x : St) : List St → List Tree → Bool
  | [], _ => true
  | y :: l, t :: ts => okPair s x.1 y.1 x.2 y.2 t && okRowAux s x l ts
  | _ :: _, [] => false
def okRow (s : Strip) : List St → List Tree → Bool
  | [], _ => true
  | x :: l, ts => okRowAux s x (x :: l) ts

/-- the cells for (k, cl) cover `[cur/U, cov/U]` -/
def cov (k cl : Nat) : Int → List Cell → Int
  | cur, [] => cur
  | cur, c :: l => if c.k = k ∧ c.cl = cl ∧ c.x0 ≤ cur then cov k cl (max cur c.x1) l else cov k cl cur l

def nnAt (s : Strip) (c : Cell) (f : Int × Int) : Bool :=
  decide (0 ≤ f.1 * s.U + f.2 * c.x0) && decide (0 ≤ f.1 * s.U + f.2 * c.x1)
def cellOK (s : Strip) (c : Cell) : Bool :=
  decide (c.x0 < c.x1) && decide (c.k ≤ 2) && decide (c.w.length ≤ 20) &&
  nnAt s c (c.ka0, c.ka1) && nnAt s c (1024 - c.ka0, -c.ka1) && nnAt s c (c.la0, c.la1) &&
  nnAt s c c.r1 && nnAt s c c.r2 && nnAt s c c.r3 && nnAt s c c.r4

/-- one of the two lower bounds for the two eigenvalues of an edge is large enough at both ends of the strip; the sum of the two numbers `k` is `n`,
and `rn/rd ≤ √(1 + δ²)`, where `δ` is half of the difference -/
def c2ok (s : Strip) (n rn rd : Int) : Bool :=
  let l := s.phi.l; let u := s.phi.u; let d : Int := s.phi.d
  let g := fun f : Int => n * d - 2 * f
  (decide (s.Ac * d + s.B * g l ≤ 1000 * g l) && decide (s.Ac * d + s.B * g u ≤ 1000 * g u)) ||
  (decide (2 * rd * (s.Ac * d + s.B * g l) ≤ 1000 * (rd * g l + 2 * rn * d)) && decide (2 * rd * (s.Ac * d + s.B * g u) ≤ 1000 * (rd * g u + 2 * rn * d)))

def static (s : Strip) : Bool :=
  let l := s.phi.l; let u := s.phi.u; let d : Int := s.phi.d; let B := s.B; let U : Int := s.U; let Ac := s.Ac
  decide (0 < s.phi.d) && decide (l < u) && decide (0 < l) && decide (u < d) && decide (0 < s.U) && decide (0 < s.W) &&
  decide (0 < B) && decide (B < 1000) &&
  decide (Ac * d ≤ B * (d + l)) && decide (Ac * d ≤ (1000 - B) * (3 * d - u)) &&
  (c2ok s 0 1 1 && c2ok s 1 19 17 && c2ok s 2 1 1 && c2ok s 2 41 29 && c2ok s 3 19 17 && c2ok s 4 1 1) && decide (Ac * d + B * (2 * d - l) ≤ 2000 * d) &&
  s.cells.all (cellOK s) &&
  [0, 1].all fun cl =>
    (s.cells.any fun c => decide (c.k = 0 ∧ c.cl = cl ∧ c.x0 ≤ 0 ∧ 0 ≤ c.x1)) && (s.cells.any fun c => decide (c.k = 1 ∧ c.cl = cl ∧ c.x0 ≤ 0 ∧ 0 ≤ c.x1)) &&
    (s.cells.any fun c => decide (c.k = 2 ∧ c.cl = cl ∧ c.x0 ≤ 0 ∧ 0 ≤ c.x1)) &&
    decide (U * (Ac * d - B * l) ≤ cov 0 cl 0 s.cells * (1000 * d)) &&
    decide (U * (Ac * d - (1000 - B) * (d - u)) ≤ cov 1 cl 0 s.cells * (1000 * d)) &&
    decide (U * (Ac * d - (1000 - B) * (2 * d - u)) ≤ cov 2 cl 0 s.cells * (1000 * d))

/-- The certificate for one strip is accepted. -/
structure Good (s : Strip) : Prop where
  st : static s = true
  rows : ∀ a < (states s).length, ∃ ts, okRow s ((states s).drop a) ts = true
end EdgeC
