/-
The polynomial of the edge certificate for LE ≥ (28/19) τ, written for arbitrary operations (`Kron.Ops`).
A quantity `q` of the proof is replaced by its numerator: `q * (product of denominators)`.
The state (p, m) of an end is p = P/hp, m = M/hm; y = Y/hy, t = T/ht.
-/
import Kron
namespace Edge3
open Kron

/-- Data of a cell: class of the degree, sign of p (`pos` : p ≥ 0), "hand" cell (Lemma H'), p ∈ [pl/pd, ph/pd],
0 ≤ m ≤ mh/md, and in units of 1/200: κ, ζ = z0 + z1 p + z2 m, w, B = b0 + b1 p. -/
structure Cell where
  (cl : Nat) (pos : Bool) (hand : Bool) (pl ph : Int) (pd : Nat) (mh : Int) (md : Nat)
  (k z0 z1 z2 w b0 b1 : Int)

/-- numerators of the quantities at one end; in brackets the degrees in (hp, hm, hy) -/
structure Sd (α : Type _) where
  (A0 At ZE ZX cost : α)  -- [4,3,2+f]
  (De pDe nDe : α)        -- [4,3,f]
  (one mu nu D Dmu Dnu : α) -- [4,3,0]
  (peel low lf lv : α)    -- [4,3,2]

variable {α : Type _}

/-- One end: `full` is the degree d = c + p, otherwise d is the given number. -/
def side (o : Ops α) (C : Cell) (full : Bool) (d : Nat) (P hp M hm Y hy : α) : Sd α :=
  let c := fun (n : Int) => o.int n
  let mp := o.mul M hp
  let pm := o.mul P hm
  let mu := bif C.pos then o.add mp pm else mp
  let nu := bif C.pos then mp else o.sub mp pm
  let D := bif C.pos then mu else nu
  let s := o.sub hy (o.mul (c 7) Y)
  let hph := o.mul hp hy
  let hpY := o.mul hp Y
  let f := o.add hph (o.mul P Y)
  let hp2 := o.mul hp hp
  let hm2 := o.mul hm hm
  let hy2 := o.mul hy hy
  let pp := o.mul hp hm
  let E := bif full then f else o.mul (c d) hp
  let X := bif full then Y else c 1
  let B := o.add (o.mul (c C.b0) hp) (o.mul (c C.b1) P)
  let G := o.mul hph (o.sub (o.mul (c 3800) (o.mul hy mu)) (o.mul (c 2800) (o.mul (o.sub hy Y) pm)))
  let sB := o.mul (c 19) (o.mul hm (o.mul s B))
  let g := bif full then G else o.add G (o.mul sB (o.sub f (o.mul (c d) hpY)))
  let dU := bif Nat.beq C.cl 2 then f else bif Nat.beq C.cl 1 then o.mul (c 6) hpY else hpY
  let gU := bif Nat.beq C.cl 2 then G else o.add G (o.mul sB (o.sub f dU))
  let zt := o.add (o.mul (c C.z0) pp) (o.add (o.mul (c C.z1) pm) (o.mul (c C.z2) mp))
  let w2 := o.mul (c C.w) (c C.w)
  let dy := bif full then o.sub f hpY else o.mul (c (d - 1 : Nat)) hpY
  let DE := o.mul D E
  let ph2 := o.mul pp hm      -- hp hm²
  let q := o.mul hp2 hm2
  let ppy := o.mul pp hy2
  let zz := o.mul (o.mul (c 3800) (o.mul D zt)) ppy
  let one := o.mul q (o.mul hp2 hm)
  let r32 := o.mul hp2 pp      -- raises [1,1] to [4,3]
  let hh := o.mul hp2 hy2
  { A0 := o.mul D (o.sub (o.sub (o.mul (c 200) (o.mul (o.add E (o.mul hp X)) (o.mul g hm)))
            (o.mul E (o.mul hy2 (o.add (o.mul (c 560000) q) (o.mul (c 3800) (o.mul zt mu))))))
            (o.mul (o.mul X hy2) (o.add (o.mul (c (3800 * C.k)) (o.mul M (o.mul hp2 pp)))
              (o.mul (o.mul (c 19) w2) (o.mul P (o.mul mu (o.add mu nu)))))))
    At := o.mul (o.mul (c 19) E) (o.mul ppy (o.sub (o.mul (c (200 * C.k)) q) (o.mul w2 (o.mul nu D))))
    ZE := o.mul zz E
    ZX := o.mul zz (o.mul X hp)
    cost := o.mul (o.mul s dy) (o.mul DE ph2)
    De := o.mul DE (o.mul hp ph2)
    pDe := o.mul DE (o.mul P ph2)
    nDe := o.mul DE (o.mul nu pp)
    one := one
    mu := o.mul mu (o.mul r32 hm)
    nu := o.mul nu (o.mul r32 hm)
    D := o.mul D (o.mul r32 hm)
    Dmu := o.mul (o.mul D mu) (o.mul hp pp)
    Dnu := o.mul (o.mul D nu) (o.mul hp pp)
    peel := o.mul q (o.sub (o.add (o.mul (c 2800) (o.mul hm hh)) (o.mul (c 532) (o.mul (o.mul s dU) pp))) gU)
    low := o.mul (o.sub f (o.mul (c (bif Nat.beq C.cl 2 then 7 else bif Nat.beq C.cl 1 then 2 else 1)) hpY)) (o.mul hy (o.mul r32 hm2))
    lf := o.mul (o.mul D pp) (o.sub (o.add (o.mul (c 2800) (o.mul hm hh)) (o.mul (c 3800) (o.mul M hh))) gU)
    lv := o.mul q (o.sub (o.mul (c 532) (o.mul (o.mul s (o.sub dU hpY)) pp)) gU) }

/-- the terms of `e(u;v)`; `z` is 64 z_u, `T1 = 128 z T ht²`, `TT = 4096 T (ht - T) ht`, `H = 4096 ht³`, `h3 = ht³` -/
def half (o : Ops α) (Cv : Cell) (u v : Sd α) (H TT T1 h3 z : α) : α :=
  let c := fun (n : Int) => o.int n
  let z2 := o.mul (o.mul z z) h3
  let k := o.mul H u.cost
  o.sub (o.mul (o.sub (o.add (o.mul H u.A0) (o.add (o.mul TT u.At) (o.mul T1 u.ZE))) (o.mul (c (3800 * Cv.b0)) k)) v.De)
    (o.add (o.mul (o.add (o.mul z2 u.ZX) (o.mul (c (3800 * Cv.b1)) k)) v.pDe) (o.mul (o.mul z2 u.ZE) v.nDe))

/-- Numerator of `D_u D_v E_u E_v E' - ∑ Y_i constraint_i`; `d` is the product of the finite degrees, `he` the
product of the factors `hy` for the full ends. -/
def F (o : Ops α) (Cu Cv : Cell) (u v : Sd α) (T ht hy d he zu zv : α) (Y : Nat → α) : α :=
  let c := fun (n : Int) => o.int n
  let T2 := o.mul T T
  let r := o.sub ht T
  let ht2 := o.mul ht ht
  let h3 := o.mul ht2 ht
  let hy2 := o.mul hy hy
  let H := o.mul (c 4096) h3
  let tr := o.mul (o.mul T r) ht
  let TT := o.mul (c 4096) tr
  let T1 := o.mul (o.mul (c 128) T) ht2
  let main := o.add (o.add (half o Cv u v H TT (o.mul T1 zu) h3 zu) (half o Cu v u H TT (o.mul T1 zv) h3 zv))
      (o.mul (o.mul (o.mul (c (155648 * (Cu.w * Cv.w))) (o.mul T2 T)) (o.mul hy2 u.De)) v.De)
  let R := o.mul r r
  let cc := fun a b => o.mul (o.add (o.mul a T2) (o.mul b R)) ht
  let q := o.mul (o.mul (c 200) (o.mul d he)) h3
  let r1 := o.sub (o.mul q (o.add (o.mul (Y 4) u.peel) (o.mul (o.mul (c 3800) (Y 6)) u.low))) (o.mul (o.mul (c 3800) (o.mul d he)) (o.mul hy2 (o.mul (o.mul (c 200) (cc (Y 0) (Y 1))) u.one)))
  let r1 := bif Nat.beq Cu.cl 0 then
      o.add r1 (o.add (o.mul q (o.mul (Y 9) u.lf)) (o.mul (o.mul (o.mul (c 760000) (o.mul d he)) hy2)
        (o.sub (o.mul (o.sub (Y 8) (Y 9)) (o.mul tr u.one)) (o.mul (Y 8) (o.mul h3 (bif Cu.pos then u.Dnu else u.Dmu)))))) else r1
  let qy := o.mul (o.mul (c 3800) q) hy2
  let q2 := o.mul (o.mul (o.mul (c 760000) (o.mul d he)) hy2) (cc (Y 2) (Y 3))
  let v1 := o.mul q (o.add (o.mul (Y 5) v.peel) (o.mul (o.mul (c 3800) (Y 7)) v.low))
  let r2 := o.add (o.mul (o.mul (o.mul qy (Y 0)) u.mu) v.mu) (o.mul (o.mul (o.mul qy (Y 1)) u.nu) v.nu)
  let r3 := o.sub (o.add (o.mul (o.mul (o.mul qy (Y 2)) u.Dmu) v.Dmu) (o.mul (o.mul (o.mul qy (Y 3)) u.Dnu) v.Dnu)) (o.mul (o.mul q2 u.D) v.D)
  let rest := o.add (o.add (o.mul r1 v.one) (o.mul v1 u.one)) (o.add r2 r3)
  let rest := bif Nat.beq Cu.cl 0 then o.add rest (o.mul (o.mul (o.mul q (Y 9)) u.D) v.lv) else rest
  o.sub main rest
end Edge3
