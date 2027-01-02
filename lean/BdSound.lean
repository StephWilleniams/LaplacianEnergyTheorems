/- Soundness of the checker in BdEdge.lean: an accepted certificate proves the edge inequality on the whole box. -/
import Sound2
import BdEdge

open Finset
open Kron

namespace Bdg
open Edge2 (InI param natS)

variable {N : ℕ} {S : ℕ → ℕ} {z : ℕ → ℝ}

set_option maxHeartbeats 2000000 in
lemma Fall_x (Cu Cv : Cell) (n Q d d' : ℤ) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : SubR N S z) :
    (Fall (sops N S z) Cu Cv n Q d d' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16).x
      = Fall zops Cu Cv n Q d d' a1.x a2.x a3.x a4.x a5.x a6.x a7.x a8.x a9.x a10.x a11.x a12.x a13.x a14.x a15.x a16.x := by
  unfold Fall side
  cases Cu.pos <;> cases Cv.pos <;> rfl

set_option maxHeartbeats 2000000 in
lemma Fall_b (Cu Cv : Cell) (n Q d d' : ℤ) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : SubR N S z) :
    (Fall (sops N S z) Cu Cv n Q d d' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16).b
      = Fall bops Cu Cv n Q d d' a1.b a2.b a3.b a4.b a5.b a6.b a7.b a8.b a9.b a10.b a11.b a12.b a13.b a14.b a15.b a16.b := by
  unfold Fall side
  cases Cu.pos <;> cases Cv.pos <;> rfl

set_option maxHeartbeats 2000000 in
lemma Fall_r (Cu Cv : Cell) (n Q d d' : ℤ) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : SubR N S z) :
    (Fall (sops N S z) Cu Cv n Q d d' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16).r
      = Fall rops Cu Cv n Q d d' a1.r a2.r a3.r a4.r a5.r a6.r a7.r a8.r a9.r a10.r a11.r a12.r a13.r a14.r a15.r a16.r := by
  unfold Fall side
  cases Cu.pos <;> cases Cv.pos <;> rfl

set_option maxHeartbeats 2000000 in
lemma Fall_g (Cu Cv : Cell) (n Q d d' : ℤ) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : SubR N S z) :
    (Fall (sops N S z) Cu Cv n Q d d' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16).g
      = Fall gops Cu Cv n Q d d' a1.g a2.g a3.g a4.g a5.g a6.g a7.g a8.g a9.g a10.g a11.g a12.g a13.g a14.g a15.g a16.g := by
  unfold Fall side
  cases Cu.pos <;> cases Cv.pos <;> rfl

def cz (p : Bool) : Cell := ⟨false, p, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

lemma deg_closed : ∀ k k' : Bool, ∀ i ∈ [0, 1, 2, 3, 4],
    Nat.ble (Fall gops (cz k) (cz k') 0 0 0 0 (gvar 1) (gvar 1) (gvar 2) (gvar 2) (gvar 3) (gvar 3) (gvar 4) (gvar 4) (gvar 0) (gvar 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) i) (degs.getD i 0) = true := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma deg_indep (Cu Cv : Cell) (n Q d d' : ℤ) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : ℕ → ℕ) :
    Fall gops Cu Cv n Q d d' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 = Fall gops (cz Cu.pos) (cz Cv.pos) 0 0 0 0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 := by
  unfold Fall side cz
  cases Cu.pos <;> cases Cv.pos <;> rfl

/-- The declared degrees are correct. Variables: 0 = t, 1 = p_u, 2 = m_u, 3 = p_v, 4 = m_v. -/
lemma Fall_deg (Cu Cv : Cell) (n Q d d' : ℤ) (i : ℕ) (hi : i < 5) :
    Fall gops Cu Cv n Q d d' (gvar 1) (gvar 1) (gvar 2) (gvar 2) (gvar 3) (gvar 3) (gvar 4) (gvar 4) (gvar 0) (gvar 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) i ≤ degs.getD i 0 := by
  rw [deg_indep]
  exact Nat.le_of_ble_eq_true (deg_closed _ _ i (by simp; omega))

def F1 (Cu Cv : Cell) (n Q d d' : ℤ) (pu mu pv mv t y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  Fall rops Cu Cv n Q d d' pu 1 mu 1 pv 1 mv 1 t 1 y1 y2 y3 y4 y5 y6

set_option maxHeartbeats 4000000 in
lemma F1_cont (Cu Cv : Cell) (n Q d d' : ℤ) (y1 y2 y3 y4 y5 y6 : ℝ) {f0 f1 f2 f3 f4 : ℝ → ℝ} (h0 : Continuous f0) (h1 : Continuous f1)
    (h2 : Continuous f2) (h3 : Continuous f3) (h4 : Continuous f4) :
    Continuous fun e => F1 Cu Cv n Q d d' (f0 e) (f1 e) (f2 e) (f3 e) (f4 e) y1 y2 y3 y4 y5 y6 := by
  unfold F1 Fall side
  cases Cu.pos <;> cases Cv.pos <;> simp only [Bool.cond_true, Bool.cond_false, F, rops] <;> fun_prop

/-! Homogeneity: the numerators at a point are the value at the affine point times the product of the denominators. -/

lemma side_hom (C : Cell) (n Q d : ℤ) (p H m J t I : ℝ) :
    let s := side rops C n Q d (p * H) H (m * J) J (t * I) I
    let s' := side rops C n Q d p 1 m 1 t 1
    s.al = H ^ 2 * J ^ 2 * I ^ 2 * s'.al ∧ s.be = H ^ 2 * J ^ 2 * s'.be ∧ s.ga = H ^ 2 * J ^ 2 * s'.ga ∧ s.D = H * J * s'.D ∧
    s.nx = H ^ 2 * J ^ 2 * s'.nx ∧ s.mx = H ^ 2 * J ^ 2 * s'.mx ∧ s.px = H ^ 2 * J ^ 2 * s'.px ∧ s.hx = H ^ 2 * J ^ 2 * s'.hx ∧
    s.mu = H * J * s'.mu ∧ s.nu = H * J * s'.nu ∧ s.G = H * J * s'.G := by
  unfold side
  cases C.pos <;> simp only [Bool.cond_true, Bool.cond_false, rops] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

lemma Fall_hom (Cu Cv : Cell) (n Q d d' : ℤ) (pu Hu mu Ju pv Hv mv Jv t I y1 y2 y3 y4 y5 y6 : ℝ) :
    Fall rops Cu Cv n Q d d' (pu * Hu) Hu (mu * Ju) Ju (pv * Hv) Hv (mv * Jv) Jv (t * I) I y1 y2 y3 y4 y5 y6
      = Hu ^ 2 * Ju ^ 2 * Hv ^ 2 * Jv ^ 2 * I ^ 2 * F1 Cu Cv n Q d d' pu mu pv mv t y1 y2 y3 y4 y5 y6 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := side_hom Cu n Q d pu Hu mu Ju t I
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := side_hom Cv n Q d' pv Hv mv Jv t I
  unfold F1 Fall F
  simp only [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11]
  generalize side rops Cu n Q d pu 1 mu 1 t 1 = u
  generalize side rops Cv n Q d' pv 1 mv 1 t 1 = v
  simp only [rops]
  ring

/-- One box, half-open. -/
lemma leaf_open {W : ℕ} (hW : 0 < W) {Cu Cv : Cell} {n Q d d' : ℤ} {b0 b1 b2 b3 b4 : Iv} {y1 y2 y3 y4 y5 y6 : ℕ}
    (h : leaf W (mask W 243) Cu Cv n Q d d' b0 b1 b2 b3 b4 y1 y2 y3 y4 y5 y6 = true)
    (d0 : 0 < b0.d) (d1 : 0 < b1.d) (d2 : 0 < b2.d) (d3 : 0 < b3.d) (d4 : 0 < b4.d) {x0 x1 x2 x3 x4 : ℝ}
    (h0 : (b0.l : ℝ) ≤ x0 * b0.d ∧ x0 * b0.d < b0.u)
    (h1 : (b1.l : ℝ) ≤ x1 * b1.d ∧ x1 * b1.d < b1.u)
    (h2 : (b2.l : ℝ) ≤ x2 * b2.d ∧ x2 * b2.d < b2.u)
    (h3 : (b3.l : ℝ) ≤ x3 * b3.d ∧ x3 * b3.d < b3.u)
    (h4 : (b4.l : ℝ) ≤ x4 * b4.d ∧ x4 * b4.d < b4.u) :
    0 ≤ F1 Cu Cv n Q d d' x0 x1 x2 x3 x4 y1 y2 y3 y4 y5 y6 := by
  obtain ⟨z0, p0, e0⟩ := param d0 h0.1 h0.2
  obtain ⟨z1, p1, e1⟩ := param d1 h1.1 h1.2
  obtain ⟨z2, p2, e2⟩ := param d2 h2.1 h2.2
  obtain ⟨z3, p3, e3⟩ := param d3 h3.1 h3.2
  obtain ⟨z4, p4, e4⟩ := param d4 h4.1 h4.2
  set z : ℕ → ℝ := fun i => if i = 0 then z4 else if i = 1 then z0 else if i = 2 then z1 else if i = 3 then z2 else if i = 4 then z3 else 0 with hz
  have zn : ∀ i, 0 ≤ z i := by intro i; simp only [hz]; split_ifs <;> first | assumption | exact le_refl _
  set S : ℕ → ℕ := fun i => W * stride degs i with hS
  let N : (b : Iv) → (j : ℕ) → j < 5 → SubR 5 S z := fun b j hj => ⟨_, _, _, _, Rep.num b j hj⟩
  let D : (b : Iv) → (j : ℕ) → j < 5 → SubR 5 S z := fun b j hj => ⟨_, _, _, _, Rep.den b j hj⟩
  let A := Fall (sops 5 S z) Cu Cv n Q d d' (N b0 1 (by omega)) (D b0 1 (by omega)) (N b1 2 (by omega)) (D b1 2 (by omega)) (N b2 3 (by omega)) (D b2 3 (by omega)) (N b3 4 (by omega)) (D b3 4 (by omega)) (N b4 0 (by omega)) (D b4 0 (by omega)) (natS y1) (natS y2) (natS y3) (natS y4) (natS y5) (natS y6)
  have hA := A.h
  have hr : A.r = _ := Fall_r Cu Cv n Q d d' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hg : A.g = _ := Fall_g Cu Cv n Q d d' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hx : A.x = _ := Fall_x Cu Cv n Q d d' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hb : A.b = _ := Fall_b Cu Cv n Q d d' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hok : ok W (mask W (slots degs)) A.x A.b = true := by rw [hx, hb]; exact h
  have hnn := nonneg_of_ok (G := degs) hW zn hA (fun i hi => by rw [hg]; exact Fall_deg Cu Cv n Q d d' i hi) hok
  rw [hr] at hnn
  have e : Fall rops Cu Cv n Q d d' ((b0.l : ℝ) + b0.u * z0) (b0.d * (1 + z0)) ((b1.l : ℝ) + b1.u * z1) (b1.d * (1 + z1)) ((b2.l : ℝ) + b2.u * z2) (b2.d * (1 + z2)) ((b3.l : ℝ) + b3.u * z3) (b3.d * (1 + z3)) ((b4.l : ℝ) + b4.u * z4) (b4.d * (1 + z4)) y1 y2 y3 y4 y5 y6 ≥ 0 := hnn
  rw [e0, e1, e2, e3, e4, Fall_hom] at e
  have q0 : (0 : ℝ) < b0.d := by exact_mod_cast d0
  have q1 : (0 : ℝ) < b1.d := by exact_mod_cast d1
  have q2 : (0 : ℝ) < b2.d := by exact_mod_cast d2
  have q3 : (0 : ℝ) < b3.d := by exact_mod_cast d3
  have q4 : (0 : ℝ) < b4.d := by exact_mod_cast d4
  exact nonneg_of_mul_nonneg_right e (by positivity)

/-- One closed box. -/
lemma leaf_closed {W : ℕ} (hW : 0 < W) {Cu Cv : Cell} {n Q d d' : ℤ} {b0 b1 b2 b3 b4 : Iv} {y1 y2 y3 y4 y5 y6 : ℕ}
    (h : leaf W (mask W 243) Cu Cv n Q d d' b0 b1 b2 b3 b4 y1 y2 y3 y4 y5 y6 = true)
    (d0 : 0 < b0.d ∧ b0.l < b0.u) (d1 : 0 < b1.d ∧ b1.l < b1.u) (d2 : 0 < b2.d ∧ b2.l < b2.u) (d3 : 0 < b3.d ∧ b3.l < b3.u) (d4 : 0 < b4.d ∧ b4.l < b4.u) {x0 x1 x2 x3 x4 : ℝ}
    (h0 : InI x0 b0) (h1 : InI x1 b1) (h2 : InI x2 b2) (h3 : InI x3 b3) (h4 : InI x4 b4) :
    0 ≤ F1 Cu Cv n Q d d' x0 x1 x2 x3 x4 y1 y2 y3 y4 y5 y6 := by
  let g : Iv → ℝ → ℝ → ℝ := fun b x d => x - d * (x - b.l / b.d)
  have hg : ∀ (b : Iv) (x d : ℝ), 0 < b.d ∧ b.l < b.u → InI x b → 0 < d → d < 1 →
      (b.l : ℝ) ≤ g b x d * b.d ∧ g b x d * b.d < b.u := by
    intro b x d hb hx h0 h1
    have q : (0 : ℝ) < b.d := by exact_mod_cast hb.1
    have l : (b.l : ℝ) < b.u := by exact_mod_cast hb.2
    have e : g b x d * b.d = x * b.d - d * (x * b.d - b.l) := by simp only [g]; field_simp
    rw [e]
    obtain ⟨a1, a2⟩ := hx
    constructor
    · nlinarith
    · rcases a1.eq_or_lt with h | h
      · rw [← h]; linarith
      · nlinarith
  have gc : ∀ b x, Continuous (g b x) := fun b x => by simp only [g]; fun_prop
  have hc := F1_cont Cu Cv n Q d d' y1 y2 y3 y4 y5 y6 (gc b0 x0) (gc b1 x1) (gc b2 x2) (gc b3 x3) (gc b4 x4)
  have h0' : F1 Cu Cv n Q d d' (g b0 x0 0) (g b1 x1 0) (g b2 x2 0) (g b3 x3 0) (g b4 x4 0) y1 y2 y3 y4 y5 y6
      = F1 Cu Cv n Q d d' x0 x1 x2 x3 x4 y1 y2 y3 y4 y5 y6 := by simp [g]
  rw [← h0']
  have ht' := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine ge_of_tendsto ht' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with e he
  exact leaf_open hW h d0.1 d1.1 d2.1 d3.1 d4.1 (hg b0 x0 e d0 h0 he.1 he.2) (hg b1 x1 e d1 h1 he.1 he.2) (hg b2 x2 e d2 h2 he.1 he.2) (hg b3 x3 e d3 h3 he.1 he.2) (hg b4 x4 e d4 h4 he.1 he.2)

lemma split_box {x : ℝ} {b : Iv} (h : InI x b) : InI x (lo b) ∨ InI x (hi b) := Edge2.split_box h
lemma lo_ok {b : Iv} (h : 0 < b.d ∧ b.l < b.u) : 0 < (lo b).d ∧ (lo b).l < (lo b).u := Edge2.lo_ok h.1 h.2
lemma hi_ok {b : Iv} (h : 0 < b.d ∧ b.l < b.u) : 0 < (hi b).d ∧ (hi b).l < (hi b).u := Edge2.hi_ok h.1 h.2

/-- **An accepted tree proves the inequality on the whole box**, with multipliers `y_i ≥ 0` that depend on the point. -/
theorem chk_sound {W : ℕ} (hW : 0 < W) {Cu Cv : Cell} {n Q d d' : ℤ} (T : Tree) : ∀ {b0 b1 b2 b3 b4 : Iv},
    chk W (mask W 243) Cu Cv n Q d d' T b0 b1 b2 b3 b4 = true →
    0 < b0.d ∧ b0.l < b0.u → 0 < b1.d ∧ b1.l < b1.u → 0 < b2.d ∧ b2.l < b2.u → 0 < b3.d ∧ b3.l < b3.u → 0 < b4.d ∧ b4.l < b4.u →
    ∀ {x0 x1 x2 x3 x4 : ℝ}, InI x0 b0 → InI x1 b1 → InI x2 b2 → InI x3 b3 → InI x4 b4 →
    ∃ y1 y2 y3 y4 y5 y6 : ℝ, 0 ≤ y1 ∧ 0 ≤ y2 ∧ 0 ≤ y3 ∧ 0 ≤ y4 ∧ 0 ≤ y5 ∧ 0 ≤ y6 ∧ 0 ≤ F1 Cu Cv n Q d d' x0 x1 x2 x3 x4 y1 y2 y3 y4 y5 y6 := by
  induction T with
  | L y1 y2 y3 y4 y5 y6 =>
    intro b0 b1 b2 b3 b4 h d0 d1 d2 d3 d4 x0 x1 x2 x3 x4 h0 h1 h2 h3 h4
    exact ⟨y1, y2, y3, y4, y5, y6, Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _, leaf_closed hW h d0 d1 d2 d3 d4 h0 h1 h2 h3 h4⟩
  | S k a b iha ihb =>
    intro b0 b1 b2 b3 b4 h d0 d1 d2 d3 d4 x0 x1 x2 x3 x4 h0 h1 h2 h3 h4
    rcases k with _ | _ | _ | _ | k
    · have h := (Bool.and_eq_true_iff (x := chk W (mask W 243) Cu Cv n Q d d' a (lo b0) b1 b2 b3 b4)
        (y := chk W (mask W 243) Cu Cv n Q d d' b (hi b0) b1 b2 b3 b4)).1 h
      rcases split_box h0 with h0 | h0
      · exact iha h.1 (lo_ok d0) d1 d2 d3 d4 h0 h1 h2 h3 h4
      · exact ihb h.2 (hi_ok d0) d1 d2 d3 d4 h0 h1 h2 h3 h4
    · have h := (Bool.and_eq_true_iff (x := chk W (mask W 243) Cu Cv n Q d d' a b0 (lo b1) b2 b3 b4)
        (y := chk W (mask W 243) Cu Cv n Q d d' b b0 (hi b1) b2 b3 b4)).1 h
      rcases split_box h1 with h1 | h1
      · exact iha h.1 d0 (lo_ok d1) d2 d3 d4 h0 h1 h2 h3 h4
      · exact ihb h.2 d0 (hi_ok d1) d2 d3 d4 h0 h1 h2 h3 h4
    · have h := (Bool.and_eq_true_iff (x := chk W (mask W 243) Cu Cv n Q d d' a b0 b1 (lo b2) b3 b4)
        (y := chk W (mask W 243) Cu Cv n Q d d' b b0 b1 (hi b2) b3 b4)).1 h
      rcases split_box h2 with h2 | h2
      · exact iha h.1 d0 d1 (lo_ok d2) d3 d4 h0 h1 h2 h3 h4
      · exact ihb h.2 d0 d1 (hi_ok d2) d3 d4 h0 h1 h2 h3 h4
    · have h := (Bool.and_eq_true_iff (x := chk W (mask W 243) Cu Cv n Q d d' a b0 b1 b2 (lo b3) b4)
        (y := chk W (mask W 243) Cu Cv n Q d d' b b0 b1 b2 (hi b3) b4)).1 h
      rcases split_box h3 with h3 | h3
      · exact iha h.1 d0 d1 d2 (lo_ok d3) d4 h0 h1 h2 h3 h4
      · exact ihb h.2 d0 d1 d2 (hi_ok d3) d4 h0 h1 h2 h3 h4
    · have h := (Bool.and_eq_true_iff (x := chk W (mask W 243) Cu Cv n Q d d' a b0 b1 b2 b3 (lo b4))
        (y := chk W (mask W 243) Cu Cv n Q d d' b b0 b1 b2 b3 (hi b4))).1 h
      rcases split_box h4 with h4 | h4
      · exact iha h.1 d0 d1 d2 d3 (lo_ok d4) h0 h1 h2 h3 h4
      · exact ihb h.2 d0 d1 d2 d3 (hi_ok d4) h0 h1 h2 h3 h4
end Bdg
#print axioms Bdg.chk_sound
