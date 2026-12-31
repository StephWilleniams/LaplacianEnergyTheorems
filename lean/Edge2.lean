/-
The polynomial of the edge certificate for the fractional-part theorem (LE ≥ (8/5) τ), written for arbitrary
operations (`Kron.Ops`). A quantity is replaced by its numerator. The mean degree has fractional part `φ = Φ/hf`,
the state of an end is (k, m), p = k - φ, m = M/hm; t = T/ht. `x = X/6` stands for 1/degree.
-/
import Kron
namespace Edge2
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
def side (o : Ops α) (C : Cell) (B : Int) (X : Int) (Phi hf M hm T ht : α) : Sd α :=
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
  let a1 := o.sub (o.mul (c (1048576 * (6 + X))) G) (o.mul (c 5033164800) hh)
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
def F (o : Ops α) (Cu Cv : Cell) (Xu Xv : Int) (u v : Sd α) (hf Mu hu Mv hv T ht y1 y2 y3 y4 : α) : α :=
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
  let s1 := o.mul (o.mul y3 hv) (o.sub (o.mul (c 800) (o.mul hf hu)) u.G)
  let s2 := o.mul (o.mul y4 hu) (o.sub (o.mul (c 800) (o.mul hf hv)) v.G)
  let w2 := o.mul (o.mul (o.mul (c 6144) (o.mul q hf)) (o.mul hq ht3)) (o.add s1 s2)
  o.sub (o.add (o.mul ht (o.add t1 t2)) (o.mul (o.mul hf2 hf) k1))
    (o.add (o.mul (o.mul (o.mul (c 1024000) (o.mul hf hfq)) ht3) (o.add b1 b2)) (o.add w1 w2))
end Edge2
