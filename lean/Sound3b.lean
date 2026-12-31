/- Soundness of Check3.lean, continued: from one leaf to the whole root box. -/
import Sound3

open Finset
open Kron

namespace Edge3

/-- the final test, also for the useless slot width 0 -/
lemma _root_.Kron.nonneg_of_ok' {z : ℕ → ℝ} {x : Z} {b : ℕ} {g : ℕ → ℕ} {r : ℝ} {W : ℕ} {G : List ℕ} (hz : ∀ i, 0 ≤ z i)
    (h : Rep G.length (fun i => W * stride G i) z x b g r) (hg : ∀ i < G.length, g i ≤ G.getD i 0)
    (hok : ok W (mask W (slots G)) x b = true) : 0 ≤ r := by
  rcases Nat.eq_zero_or_pos W with rfl | hW
  · obtain ⟨l, -, h2, h3, -⟩ := h
    simp only [ok, Bool.and_eq_true] at hok
    have := Nat.le_of_ble_eq_true hok.1
    have e : Nat.pow 2 (Nat.sub 0 1) = 1 := rfl
    rw [e] at this
    have h0 : nrm l = 0 := by omega
    rw [h2]
    refine le_of_eq (Eq.symm ?_)
    have : ∀ t ∈ l, t.2 = 0 := by
      intro t ht
      have := List.sum_eq_zero_iff.1 h0 _ (List.mem_map_of_mem ht)
      simpa using this
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
    simp [this t ht]
  · exact nonneg_of_ok hW hz h hg hok

/-- the polynomial at a real point -/
def F1 (Cu Cv : Cell) (fu : Bool) (du : ℕ) (fv : Bool) (dv : ℕ) (y t mu p mv q zu zv : ℝ) (Y : ℕ → ℝ) : ℝ :=
  Fall rops Cu Cv fu du fv dv y 1 t 1 mu 1 p 1 mv 1 q 1 zu zv Y

set_option maxHeartbeats 4000000 in
lemma Fall_hom (Cu Cv : Cell) (fu : Bool) (du : ℕ) (fv : Bool) (dv : ℕ) (y hy t ht mu hu p hp mv hv q hq zu zv : ℝ) (Y : ℕ → ℝ) :
    Fall rops Cu Cv fu du fv dv (y * hy) hy (t * ht) ht (mu * hu) hu (p * hp) hp (mv * hv) hv (q * hq) hq zu zv Y
      = (hy ^ 2 * fac rops fu hy * fac rops fv hy * ht ^ 3 * (hp ^ 4 * hu ^ 3) * (hq ^ 4 * hv ^ 3))
        * F1 Cu Cv fu du fv dv y t mu p mv q zu zv Y := by
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨a6, a7, a8⟩, ⟨a9, a10, a11, a12, a13, a14⟩, a15, a16, a17, a18⟩ := side_hom Cu fu du p hp mu hu y hy
  obtain ⟨⟨b1, b2, b3, b4, b5⟩, ⟨b6, b7, b8⟩, ⟨b9, b10, b11, b12, b13, b14⟩, b15, b16, b17, b18⟩ := side_hom Cv fv dv q hq mv hv y hy
  have f1 : ∀ f, fac rops f (1 : ℝ) = 1 := by intro f; cases f <;> simp [fac, rops]
  unfold F1 Fall
  rw [f1, f1]
  generalize fac rops fu hy = eu at *
  generalize fac rops fv hy = ev at *
  unfold F half
  cases Nat.beq Cu.cl 0 <;> cases Cu.pos <;> simp only [Bool.cond_true, Bool.cond_false] <;>
    rw [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12,
      b13, b14, b15, b16] <;> (try rw [a17, b18]) <;>
    generalize side rops Cu fu du p 1 mu 1 y 1 = u <;>
    generalize side rops Cv fv dv q 1 mv 1 y 1 = v <;>
    simp only [rops] <;> ring

lemma F1_cont (Cu Cv : Cell) (fu : Bool) (du : ℕ) (fv : Bool) (dv : ℕ) (zu zv : ℝ) (Y : ℕ → ℝ)
    (f1 f2 f3 f4 f5 f6 : {f : ℝ → ℝ // Continuous f}) :
    Continuous fun d => F1 Cu Cv fu du fv dv (f1.1 d) (f2.1 d) (f3.1 d) (f4.1 d) (f5.1 d) (f6.1 d) zu zv Y := by
  let c : ℝ → {f : ℝ → ℝ // Continuous f} := fun r => ⟨fun _ => r, continuous_const⟩
  have h := (Fall cops Cu Cv fu du fv dv f1 (c 1) f2 (c 1) f3 (c 1) f4 (c 1) f5 (c 1) f6 (c 1) (c zu) (c zv) (fun i => c (Y i))).2
  refine h.congr fun d => ?_
  unfold Fall F1 Fall
  rw [F_c, side_c, side_c]
  cases fu <;> cases fv <;> rfl

lemma Fall_x {n : ℕ} {S : ℕ → ℕ} {z : ℕ → ℝ} (Cu Cv : Cell) (fu : Bool) (du : ℕ) (fv : Bool) (dv : ℕ) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : SubR n S z)
    (Y : ℕ → SubR n S z) : (Fall (sops n S z) Cu Cv fu du fv dv a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 Y).x
      = Fall zops Cu Cv fu du fv dv a1.x a2.x a3.x a4.x a5.x a6.x a7.x a8.x a9.x a10.x a11.x a12.x a13.x a14.x (fun i => (Y i).x) := by
  unfold Fall; rw [F_x, side_x, side_x]; cases fu <;> cases fv <;> rfl
lemma Fall_b {n : ℕ} {S : ℕ → ℕ} {z : ℕ → ℝ} (Cu Cv : Cell) (fu : Bool) (du : ℕ) (fv : Bool) (dv : ℕ) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : SubR n S z)
    (Y : ℕ → SubR n S z) : (Fall (sops n S z) Cu Cv fu du fv dv a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 Y).b
      = Fall bops Cu Cv fu du fv dv a1.b a2.b a3.b a4.b a5.b a6.b a7.b a8.b a9.b a10.b a11.b a12.b a13.b a14.b (fun i => (Y i).b) := by
  unfold Fall; rw [F_b, side_b, side_b]; cases fu <;> cases fv <;> rfl
lemma Fall_g {n : ℕ} {S : ℕ → ℕ} {z : ℕ → ℝ} (Cu Cv : Cell) (fu : Bool) (du : ℕ) (fv : Bool) (dv : ℕ) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : SubR n S z)
    (Y : ℕ → SubR n S z) : (Fall (sops n S z) Cu Cv fu du fv dv a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 Y).g
      = Fall gops Cu Cv fu du fv dv a1.g a2.g a3.g a4.g a5.g a6.g a7.g a8.g a9.g a10.g a11.g a12.g a13.g a14.g (fun i => (Y i).g) := by
  unfold Fall; rw [F_g, side_g, side_g]; cases fu <;> cases fv <;> rfl
lemma Fall_r {n : ℕ} {S : ℕ → ℕ} {z : ℕ → ℝ} (Cu Cv : Cell) (fu : Bool) (du : ℕ) (fv : Bool) (dv : ℕ) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : SubR n S z)
    (Y : ℕ → SubR n S z) : (Fall (sops n S z) Cu Cv fu du fv dv a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 Y).r
      = Fall rops Cu Cv fu du fv dv a1.r a2.r a3.r a4.r a5.r a6.r a7.r a8.r a9.r a10.r a11.r a12.r a13.r a14.r (fun i => (Y i).r) := by
  unfold Fall; rw [F_r, side_r, side_r]; cases fu <;> cases fv <;> rfl

structure BxOK (B : Bx) : Prop where
  h0 : 0 < B.b0.d ∧ B.b0.l < B.b0.u
  h1 : 0 < B.b1.d ∧ B.b1.l < B.b1.u
  h2 : 0 < B.b2.d ∧ B.b2.l < B.b2.u
  h3 : 0 < B.b3.d ∧ B.b3.l < B.b3.u
  h4 : 0 < B.b4.d ∧ B.b4.l < B.b4.u
  h5 : 0 < B.b5.d ∧ B.b5.l < B.b5.u

abbrev InI := Edge2.InI

structure InB (y t mu p mv q : ℝ) (B : Bx) : Prop where
  h0 : InI y B.b0
  h1 : InI t B.b1
  h2 : InI mu B.b2
  h3 : InI p B.b3
  h4 : InI mv B.b4
  h5 : InI q B.b5

variable {Cu Cv : Cell}

set_option maxHeartbeats 1000000 in
/-- One half-open box, one option. -/
lemma leaf_open {W : ℕ} (hu : Cu.cl ≤ 2) (hv : Cv.cl ≤ 2) {ou ov : Bool × ℕ} (h1 : ou ∈ opts Cu.cl)
    (h2 : ov ∈ opts Cv.cl) {B : Bx} (hB : BxOK B) {zu zv : ℕ} {Y : ℕ → ℕ}
    (h : leaf1 W (W * (3 + cnt ou.1 ov.1)) (mask W (1600 * (3 + cnt ou.1 ov.1))) Cu Cv ou.1 ou.2 ov.1 ov.2
      B.b0 B.b1 B.b2 B.b3 B.b4 B.b5 zu zv Y = true) {x : ℕ → ℝ}
    (hx : ∀ b j, (b, j) ∈ [(B.b0, 0), (B.b1, 1), (B.b2, 2), (B.b3, 3), (B.b4, 4), (B.b5, 5)] →
      (b.l : ℝ) ≤ x j * b.d ∧ x j * b.d < b.u) :
    0 ≤ F1 Cu Cv ou.1 ou.2 ov.1 ov.2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) zu zv (fun i => (Y i : ℝ)) := by
  obtain ⟨z0, p0, e0⟩ := Edge2.param hB.h0.1 (hx B.b0 0 (by simp)).1 (hx B.b0 0 (by simp)).2
  obtain ⟨z1, p1, e1⟩ := Edge2.param hB.h1.1 (hx B.b1 1 (by simp)).1 (hx B.b1 1 (by simp)).2
  obtain ⟨z2, p2, e2⟩ := Edge2.param hB.h2.1 (hx B.b2 2 (by simp)).1 (hx B.b2 2 (by simp)).2
  obtain ⟨z3, p3, e3⟩ := Edge2.param hB.h3.1 (hx B.b3 3 (by simp)).1 (hx B.b3 3 (by simp)).2
  obtain ⟨z4, p4, e4⟩ := Edge2.param hB.h4.1 (hx B.b4 4 (by simp)).1 (hx B.b4 4 (by simp)).2
  obtain ⟨z5, p5, e5⟩ := Edge2.param hB.h5.1 (hx B.b5 5 (by simp)).1 (hx B.b5 5 (by simp)).2
  set f := cnt ou.1 ov.1 with hf
  set z : ℕ → ℝ := fun i => if i = 0 then z0 else if i = 1 then z1 else if i = 2 then z2 else if i = 3 then z3 else
    if i = 4 then z4 else if i = 5 then z5 else 0 with hz
  have zz : ∀ i, 0 ≤ z i := by intro i; simp only [hz]; split_ifs <;> first | assumption | exact le_refl _
  let S : ℕ → ℕ := fun i => W * stride (degs f) i
  let N : (b : Iv) → (j : ℕ) → j < 6 → (s : ℕ) → S j = s → (w : ℝ) → z j = w → SubR 6 S z := fun b j hj s hs w hw =>
    ⟨b.num s, b.bnum, gvar j, b.l + b.u * w, hw ▸ hs ▸ Rep.num b j hj⟩
  let D : (b : Iv) → (j : ℕ) → j < 6 → (s : ℕ) → S j = s → (w : ℝ) → z j = w → SubR 6 S z := fun b j hj s hs w hw =>
    ⟨b.den s, b.bden, gvar j, b.d * (1 + w), hw ▸ hs ▸ Rep.den b j hj⟩
  set W3 := W * (3 + f) with hW3
  -- the shifts used by the checker
  have v0 : z 0 = z0 := by simp [hz]
  have v1 : z 1 = z1 := by simp [hz]
  have v2 : z 2 = z2 := by simp [hz]
  have v3 : z 3 = z3 := by simp [hz]
  have v4 : z 4 = z4 := by simp [hz]
  have v5 : z 5 = z5 := by simp [hz]
  have q0 : S 0 = W := Nat.mul_one W
  have q1 : S 1 = W3 := by
    show W * ((2 + f + 1) * 1) = W3; rw [hW3]; ring
  have q2 : S 2 = W3 * 4 := by
    show W * ((2 + f + 1) * ((3 + 1) * 1)) = W3 * 4; rw [hW3]; ring
  have q3 : S 3 = W3 * 16 := by
    show W * ((2 + f + 1) * ((3 + 1) * ((3 + 1) * 1))) = W3 * 16; rw [hW3]; ring
  have q4 : S 4 = W3 * 80 := by
    show W * ((2 + f + 1) * ((3 + 1) * ((3 + 1) * ((4 + 1) * 1)))) = W3 * 80; rw [hW3]; ring
  have q5 : S 5 = W3 * 320 := by
    show W * ((2 + f + 1) * ((3 + 1) * ((3 + 1) * ((4 + 1) * ((3 + 1) * 1))))) = W3 * 320; rw [hW3]; ring
  have qK : slots (degs f) = 1600 * (3 + f) := by
    show (2 + f + 1) * ((3 + 1) * ((3 + 1) * ((4 + 1) * ((3 + 1) * ((4 + 1) * 1))))) = _; ring
  let A := Fall (sops 6 S z) Cu Cv ou.1 ou.2 ov.1 ov.2 (N B.b0 0 (by omega) _ q0 z0 v0) (D B.b0 0 (by omega) _ q0 z0 v0)
    (N B.b1 1 (by omega) _ q1 z1 v1) (D B.b1 1 (by omega) _ q1 z1 v1) (N B.b2 2 (by omega) _ q2 z2 v2) (D B.b2 2 (by omega) _ q2 z2 v2)
    (N B.b3 3 (by omega) _ q3 z3 v3) (D B.b3 3 (by omega) _ q3 z3 v3) (N B.b4 4 (by omega) _ q4 z4 v4) (D B.b4 4 (by omega) _ q4 z4 v4)
    (N B.b5 5 (by omega) _ q5 z5 v5) (D B.b5 5 (by omega) _ q5 z5 v5) (Edge2.natS zu) (Edge2.natS zv) (fun i => Edge2.natS (Y i))
  have hA := A.h
  have hax := Fall_x Cu Cv ou.1 ou.2 ov.1 ov.2 (N B.b0 0 (by omega) _ q0 z0 v0) (D B.b0 0 (by omega) _ q0 z0 v0)
    (N B.b1 1 (by omega) _ q1 z1 v1) (D B.b1 1 (by omega) _ q1 z1 v1) (N B.b2 2 (by omega) _ q2 z2 v2) (D B.b2 2 (by omega) _ q2 z2 v2)
    (N B.b3 3 (by omega) _ q3 z3 v3) (D B.b3 3 (by omega) _ q3 z3 v3) (N B.b4 4 (by omega) _ q4 z4 v4) (D B.b4 4 (by omega) _ q4 z4 v4)
    (N B.b5 5 (by omega) _ q5 z5 v5) (D B.b5 5 (by omega) _ q5 z5 v5) (Edge2.natS zu) (Edge2.natS zv) (fun i => Edge2.natS (Y i))
  have hab := Fall_b Cu Cv ou.1 ou.2 ov.1 ov.2 (N B.b0 0 (by omega) _ q0 z0 v0) (D B.b0 0 (by omega) _ q0 z0 v0)
    (N B.b1 1 (by omega) _ q1 z1 v1) (D B.b1 1 (by omega) _ q1 z1 v1) (N B.b2 2 (by omega) _ q2 z2 v2) (D B.b2 2 (by omega) _ q2 z2 v2)
    (N B.b3 3 (by omega) _ q3 z3 v3) (D B.b3 3 (by omega) _ q3 z3 v3) (N B.b4 4 (by omega) _ q4 z4 v4) (D B.b4 4 (by omega) _ q4 z4 v4)
    (N B.b5 5 (by omega) _ q5 z5 v5) (D B.b5 5 (by omega) _ q5 z5 v5) (Edge2.natS zu) (Edge2.natS zv) (fun i => Edge2.natS (Y i))
  have hag := Fall_g Cu Cv ou.1 ou.2 ov.1 ov.2 (N B.b0 0 (by omega) _ q0 z0 v0) (D B.b0 0 (by omega) _ q0 z0 v0)
    (N B.b1 1 (by omega) _ q1 z1 v1) (D B.b1 1 (by omega) _ q1 z1 v1) (N B.b2 2 (by omega) _ q2 z2 v2) (D B.b2 2 (by omega) _ q2 z2 v2)
    (N B.b3 3 (by omega) _ q3 z3 v3) (D B.b3 3 (by omega) _ q3 z3 v3) (N B.b4 4 (by omega) _ q4 z4 v4) (D B.b4 4 (by omega) _ q4 z4 v4)
    (N B.b5 5 (by omega) _ q5 z5 v5) (D B.b5 5 (by omega) _ q5 z5 v5) (Edge2.natS zu) (Edge2.natS zv) (fun i => Edge2.natS (Y i))
  have har := Fall_r Cu Cv ou.1 ou.2 ov.1 ov.2 (N B.b0 0 (by omega) _ q0 z0 v0) (D B.b0 0 (by omega) _ q0 z0 v0)
    (N B.b1 1 (by omega) _ q1 z1 v1) (D B.b1 1 (by omega) _ q1 z1 v1) (N B.b2 2 (by omega) _ q2 z2 v2) (D B.b2 2 (by omega) _ q2 z2 v2)
    (N B.b3 3 (by omega) _ q3 z3 v3) (D B.b3 3 (by omega) _ q3 z3 v3) (N B.b4 4 (by omega) _ q4 z4 v4) (D B.b4 4 (by omega) _ q4 z4 v4)
    (N B.b5 5 (by omega) _ q5 z5 v5) (D B.b5 5 (by omega) _ q5 z5 v5) (Edge2.natS zu) (Edge2.natS zv) (fun i => Edge2.natS (Y i))
  have hok : ok W (mask W (slots (degs f))) A.x A.b = true := by
    rw [show A.x = _ from hax, show A.b = _ from hab, qK]; exact h
  have hnn := nonneg_of_ok' (G := degs f) zz hA (fun i hi => by
    rw [show A.g = _ from hag]; exact Fall_deg Cu Cv hu hv h1 h2 i hi) hok
  rw [show A.r = _ from har] at hnn
  change 0 ≤ Fall rops Cu Cv ou.1 ou.2 ov.1 ov.2 (B.b0.l + B.b0.u * z0) (B.b0.d * (1 + z0)) (B.b1.l + B.b1.u * z1)
      (B.b1.d * (1 + z1)) (B.b2.l + B.b2.u * z2) (B.b2.d * (1 + z2)) (B.b3.l + B.b3.u * z3) (B.b3.d * (1 + z3))
      (B.b4.l + B.b4.u * z4) (B.b4.d * (1 + z4)) (B.b5.l + B.b5.u * z5) (B.b5.d * (1 + z5)) zu zv (fun i => (Y i : ℝ)) at hnn
  rw [e0, e1, e2, e3, e4, e5, Fall_hom] at hnn
  have fpos : ∀ (g : Bool) (a : ℝ), 0 < a → 0 < fac rops g a := by intro g a ha; cases g <;> simp [fac, rops, ha]
  have c0 : (0 : ℝ) < B.b0.d := by exact_mod_cast hB.h0.1
  have c1 : (0 : ℝ) < B.b1.d := by exact_mod_cast hB.h1.1
  have c2 : (0 : ℝ) < B.b2.d := by exact_mod_cast hB.h2.1
  have c3 : (0 : ℝ) < B.b3.d := by exact_mod_cast hB.h3.1
  have c4 : (0 : ℝ) < B.b4.d := by exact_mod_cast hB.h4.1
  have c5 : (0 : ℝ) < B.b5.d := by exact_mod_cast hB.h5.1
  have g1 := fpos ou.1 (B.b0.d * (1 + z0)) (by positivity)
  have g2 := fpos ov.1 (B.b0.d * (1 + z0)) (by positivity)
  exact nonneg_of_mul_nonneg_right hnn (by positivity)

/-- move a point a little towards the lower end of an interval -/
noncomputable def mv (b : Iv) (x : ℝ) : {f : ℝ → ℝ // Continuous f} := ⟨fun d => x - d * (x - b.l / b.d), by fun_prop⟩
lemma mv_open {b : Iv} {x d : ℝ} (hb : 0 < b.d ∧ b.l < b.u) (hx : InI x b) (h0 : 0 < d) (h1 : d < 1) :
    (b.l : ℝ) ≤ (mv b x).1 d * b.d ∧ (mv b x).1 d * b.d < b.u := by
  have q : (0 : ℝ) < b.d := by exact_mod_cast hb.1
  have l : (b.l : ℝ) < b.u := by exact_mod_cast hb.2
  have e : (mv b x).1 d * b.d = x * b.d - d * (x * b.d - b.l) := by simp only [mv]; field_simp
  rw [e]
  obtain ⟨a1, a2⟩ := hx
  constructor
  · nlinarith
  · rcases a1.eq_or_lt with h | h
    · rw [← h]; linarith
    · nlinarith

/-- One closed box, one option. -/
lemma leaf_closed {W : ℕ} (hu : Cu.cl ≤ 2) (hv : Cv.cl ≤ 2) {ou ov : Bool × ℕ} (h1 : ou ∈ opts Cu.cl)
    (h2 : ov ∈ opts Cv.cl) {B : Bx} (hB : BxOK B) {zu zv : ℕ} {Y : ℕ → ℕ}
    (h : leaf1 W (W * (3 + cnt ou.1 ov.1)) (mask W (1600 * (3 + cnt ou.1 ov.1))) Cu Cv ou.1 ou.2 ov.1 ov.2
      B.b0 B.b1 B.b2 B.b3 B.b4 B.b5 zu zv Y = true) {y t mu p mv' q : ℝ} (hx : InB y t mu p mv' q B) :
    0 ≤ F1 Cu Cv ou.1 ou.2 ov.1 ov.2 y t mu p mv' q zu zv (fun i => (Y i : ℝ)) := by
  have hc := F1_cont Cu Cv ou.1 ou.2 ov.1 ov.2 zu zv (fun i => (Y i : ℝ)) (mv B.b0 y) (mv B.b1 t) (mv B.b2 mu) (mv B.b3 p)
    (mv B.b4 mv') (mv B.b5 q)
  have h0 : F1 Cu Cv ou.1 ou.2 ov.1 ov.2 ((mv B.b0 y).1 0) ((mv B.b1 t).1 0) ((mv B.b2 mu).1 0) ((mv B.b3 p).1 0)
      ((mv B.b4 mv').1 0) ((mv B.b5 q).1 0) zu zv (fun i => (Y i : ℝ))
      = F1 Cu Cv ou.1 ou.2 ov.1 ov.2 y t mu p mv' q zu zv (fun i => (Y i : ℝ)) := by simp [mv]
  rw [← h0]
  have ht' := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine ge_of_tendsto ht' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with d hd
  refine leaf_open hu hv h1 h2 hB h (x := fun i => if i = 0 then (mv B.b0 y).1 d else if i = 1 then (mv B.b1 t).1 d else
    if i = 2 then (mv B.b2 mu).1 d else if i = 3 then (mv B.b3 p).1 d else if i = 4 then (mv B.b4 mv').1 d else (mv B.b5 q).1 d) ?_
  intro b j hbj
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hbj
  rcases hbj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact mv_open hB.h0 hx.h0 hd.1 hd.2
  · exact mv_open hB.h1 hx.h1 hd.1 hd.2
  · exact mv_open hB.h2 hx.h2 hd.1 hd.2
  · exact mv_open hB.h3 hx.h3 hd.1 hd.2
  · exact mv_open hB.h4 hx.h4 hd.1 hd.2
  · exact mv_open hB.h5 hx.h5 hd.1 hd.2

/-- what an accepted certificate says about one state: one pair `z_u, z_v` for all options -/
def Conc (Cu Cv : Cell) (y t mu p mv q : ℝ) : Prop :=
  ∃ zu zv : ℝ, 0 ≤ zu ∧ 0 ≤ zv ∧ ∀ ou ∈ opts Cu.cl, ∀ ov ∈ opts Cv.cl, ∃ Y : ℕ → ℝ, (∀ i, 0 ≤ Y i) ∧
    0 ≤ F1 Cu Cv ou.1 ou.2 ov.1 ov.2 y t mu p mv q zu zv Y

lemma leafV_sound {W ny : ℕ} {ou : Bool × ℕ} {b0 b1 b2 b3 b4 b5 : Iv} {zu zv : ℕ} {Y : List ℕ} :
    ∀ (l : List (Bool × ℕ)) (i : ℕ), leafV W ny Cu Cv ou b0 b1 b2 b3 b4 b5 zu zv Y l i = true → ∀ ov ∈ l, ∃ Y' : ℕ → ℕ,
      leaf1 W (W * (3 + cnt ou.1 ov.1)) (mask W (1600 * (3 + cnt ou.1 ov.1))) Cu Cv ou.1 ou.2 ov.1 ov.2
        b0 b1 b2 b3 b4 b5 zu zv Y' = true
  | [], _, _, _, h => by simp at h
  | o :: l, i, h, ov, ho => by
    simp only [leafV, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ho with rfl | ho
    · exact ⟨_, h.1⟩
    · exact leafV_sound l _ h.2 ov ho

lemma leafU_sound {W ny : ℕ} {b0 b1 b2 b3 b4 b5 : Iv} {zu zv : ℕ} {Y : List ℕ} {lv : List (Bool × ℕ)} :
    ∀ (l : List (Bool × ℕ)) (i : ℕ), leafU W ny Cu Cv b0 b1 b2 b3 b4 b5 zu zv Y lv l i = true → ∀ ou ∈ l, ∃ j,
      leafV W ny Cu Cv ou b0 b1 b2 b3 b4 b5 zu zv Y lv j = true
  | [], _, _, _, h => by simp at h
  | o :: l, i, h, ou, ho => by
    simp only [leafU, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ho with rfl | ho
    · exact ⟨_, h.1⟩
    · exact leafU_sound l _ h.2 ou ho

lemma lo_ok {b : Iv} (h : 0 < b.d ∧ b.l < b.u) : 0 < (lo b).d ∧ (lo b).l < (lo b).u :=
  ⟨Nat.mul_pos two_pos h.1, by show 2 * b.l < b.l + b.u; linarith [h.2]⟩
lemma hi_ok {b : Iv} (h : 0 < b.d ∧ b.l < b.u) : 0 < (hi b).d ∧ (hi b).l < (hi b).u :=
  ⟨Nat.mul_pos two_pos h.1, by show b.l + b.u < 2 * b.u; linarith [h.2]⟩
lemma split_box {x : ℝ} {b : Iv} (h : InI x b) : InI x (lo b) ∨ InI x (hi b) := Edge2.split_box h

lemma cut_ok (k : ℕ) (u : Bool) {B : Bx} (h : BxOK B) : BxOK (cut k u B) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  rcases k with _ | _ | _ | _ | _ | k <;> cases u <;> constructor <;>
    first | assumption | exact lo_ok (by assumption) | exact hi_ok (by assumption)

lemma cut_mem (k : ℕ) {B : Bx} {y t mu p mv q : ℝ} (h : InB y t mu p mv q B) :
    InB y t mu p mv q (cut k false B) ∨ InB y t mu p mv q (cut k true B) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  rcases k with _ | _ | _ | _ | _ | k
  · exact (split_box h0).imp (fun h => ⟨h, h1, h2, h3, h4, h5⟩) (fun h => ⟨h, h1, h2, h3, h4, h5⟩)
  · exact (split_box h1).imp (fun h => ⟨h0, h, h2, h3, h4, h5⟩) (fun h => ⟨h0, h, h2, h3, h4, h5⟩)
  · exact (split_box h2).imp (fun h => ⟨h0, h1, h, h3, h4, h5⟩) (fun h => ⟨h0, h1, h, h3, h4, h5⟩)
  · exact (split_box h3).imp (fun h => ⟨h0, h1, h2, h, h4, h5⟩) (fun h => ⟨h0, h1, h2, h, h4, h5⟩)
  · exact (split_box h4).imp (fun h => ⟨h0, h1, h2, h3, h, h5⟩) (fun h => ⟨h0, h1, h2, h3, h, h5⟩)
  · exact (split_box h5).imp (fun h => ⟨h0, h1, h2, h3, h4, h⟩) (fun h => ⟨h0, h1, h2, h3, h4, h⟩)

/-- A tree is sound on its box. -/
lemma chk_sound {W : ℕ} (hu : Cu.cl ≤ 2) (hv : Cv.cl ≤ 2) (T : Tree) : ∀ {B : Bx}, BxOK B →
    chk W Cu Cv T B.b0 B.b1 B.b2 B.b3 B.b4 B.b5 = true → ∀ {y t mu p mv q : ℝ}, InB y t mu p mv q B →
    Conc Cu Cv y t mu p mv q := by
  induction T with
  | L zu zv Y =>
    intro B hB h y t mu p mv q hx
    refine ⟨zu, zv, Nat.cast_nonneg _, Nat.cast_nonneg _, fun ou ho ov ho' => ?_⟩
    obtain ⟨j, hj⟩ := leafU_sound _ _ h ou ho
    obtain ⟨Y', hY⟩ := leafV_sound _ _ hj ov ho'
    exact ⟨fun i => (Y' i : ℝ), fun i => Nat.cast_nonneg _, leaf_closed hu hv ho ho' hB hY hx⟩
  | S k a b iha ihb =>
    intro B hB h y t mu p mv q hx
    have key : chk W Cu Cv a (cut k false B).b0 (cut k false B).b1 (cut k false B).b2 (cut k false B).b3 (cut k false B).b4 (cut k false B).b5 = true ∧
        chk W Cu Cv b (cut k true B).b0 (cut k true B).b1 (cut k true B).b2 (cut k true B).b3 (cut k true B).b4 (cut k true B).b5 = true := by
      rcases k with _ | _ | _ | _ | _ | k <;> exact Bool.and_eq_true_iff.1 h
    rcases cut_mem k hx with hx | hx
    · exact iha (cut_ok k false hB) key.1 hx
    · exact ihb (cut_ok k true hB) key.2 hx

lemma rootBx_ok (hu : 0 < Cu.md ∧ 0 < Cu.mh ∧ 0 < Cu.pd ∧ Cu.pl < Cu.ph) (hv : 0 < Cv.md ∧ 0 < Cv.mh ∧ 0 < Cv.pd ∧ Cv.pl < Cv.ph)
    (p : List (ℕ × Bool)) : BxOK (boxAt Cu Cv p) := by
  induction p with
  | nil => exact ⟨⟨by norm_num [boxAt, rootBx], by norm_num [boxAt, rootBx]⟩, ⟨by norm_num [boxAt, rootBx], by norm_num [boxAt, rootBx]⟩,
      ⟨hu.1, hu.2.1⟩, ⟨hu.2.2.1, hu.2.2.2⟩, ⟨hv.1, hv.2.1⟩, ⟨hv.2.2.1, hv.2.2.2⟩⟩
  | cons x p ih => exact cut_ok x.1 x.2 ih

/-- **An accepted root box.** -/
theorem Acc.sound (hu : Cu.cl ≤ 2) (hv : Cv.cl ≤ 2) (hu' : 0 < Cu.md ∧ 0 < Cu.mh ∧ 0 < Cu.pd ∧ Cu.pl < Cu.ph)
    (hv' : 0 < Cv.md ∧ 0 < Cv.mh ∧ 0 < Cv.pd ∧ Cv.pl < Cv.ph) {p : List (ℕ × Bool)} (h : Acc Cu Cv p) :
    ∀ {y t mu p' mv q : ℝ}, InB y t mu p' mv q (boxAt Cu Cv p) → Conc Cu Cv y t mu p' mv q := by
  induction h with
  | @leaf W p T h =>
    intro y t mu p' mv q hx
    exact chk_sound hu hv T (rootBx_ok hu' hv' p) h hx
  | split k _ _ ih1 ih2 =>
    intro y t mu p' mv q hx
    rcases cut_mem k hx with hx | hx
    · exact ih1 hx
    · exact ih2 hx
end Edge3
#print axioms Edge3.Acc.sound
