/- Soundness of the checker in TfEdge.lean: an accepted certificate proves the edge inequality on the whole box. -/
import BdSound
import TfEdge

open Finset
open Kron

namespace Tf
open Edge2 (InI param natS)
open Bdg (lo hi split_box lo_ok hi_ok)

variable {N : ℕ} {S : ℕ → ℕ} {z : ℕ → ℝ}

set_option maxHeartbeats 4000000 in
lemma Fall_x (R : Par) (Cu Cv : Cell) (d e : ℕ) (y : Lf) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : SubR N S z) :
    (Fall (sops N S z) R Cu Cv d e y a1 a2 a3 a4 a5 a6 a7 a8 a9 a10).x = Fall zops R Cu Cv d e y a1.x a2.x a3.x a4.x a5.x a6.x a7.x a8.x a9.x a10.x := by
  unfold Fall half side
  cases Cu.pos <;> cases Cv.pos <;> rfl

set_option maxHeartbeats 4000000 in
lemma Fall_b (R : Par) (Cu Cv : Cell) (d e : ℕ) (y : Lf) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : SubR N S z) :
    (Fall (sops N S z) R Cu Cv d e y a1 a2 a3 a4 a5 a6 a7 a8 a9 a10).b = Fall bops R Cu Cv d e y a1.b a2.b a3.b a4.b a5.b a6.b a7.b a8.b a9.b a10.b := by
  unfold Fall half side
  cases Cu.pos <;> cases Cv.pos <;> rfl

set_option maxHeartbeats 4000000 in
lemma Fall_r (R : Par) (Cu Cv : Cell) (d e : ℕ) (y : Lf) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : SubR N S z) :
    (Fall (sops N S z) R Cu Cv d e y a1 a2 a3 a4 a5 a6 a7 a8 a9 a10).r = Fall rops R Cu Cv d e y a1.r a2.r a3.r a4.r a5.r a6.r a7.r a8.r a9.r a10.r := by
  unfold Fall half side
  cases Cu.pos <;> cases Cv.pos <;> rfl

set_option maxHeartbeats 4000000 in
lemma Fall_g (R : Par) (Cu Cv : Cell) (d e : ℕ) (y : Lf) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : SubR N S z) :
    (Fall (sops N S z) R Cu Cv d e y a1 a2 a3 a4 a5 a6 a7 a8 a9 a10).g = Fall gops R Cu Cv d e y a1.g a2.g a3.g a4.g a5.g a6.g a7.g a8.g a9.g a10.g := by
  unfold Fall half side
  cases Cu.pos <;> cases Cv.pos <;> rfl

def cz (k : Bool) : Cell := ⟨k, false, [], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def yz : Lf := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

lemma deg_closed : ∀ k k' : Bool, ∀ i ∈ [0, 1, 2, 3, 4],
    Nat.ble (Fall gops ⟨0, 0, 0, 0, 0⟩ (cz k) (cz k') 0 0 yz (gvar 1) (gvar 1) (gvar 2) (gvar 2) (gvar 3) (gvar 3) (gvar 4) (gvar 4) (gvar 0) (gvar 0) i) (degs.getD i 0) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma deg_indep (R : Par) (Cu Cv : Cell) (d e : ℕ) (y : Lf) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : ℕ → ℕ) :
    Fall gops R Cu Cv d e y a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 = Fall gops ⟨0, 0, 0, 0, 0⟩ (cz Cu.pos) (cz Cv.pos) 0 0 yz a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 := by
  unfold Fall half side cz
  cases Cu.pos <;> cases Cv.pos <;> rfl

/-- The declared degrees are correct. Variables: 0 = t, 1 = p_u, 2 = m_u, 3 = p_v, 4 = m_v. -/
lemma Fall_deg (R : Par) (Cu Cv : Cell) (d e : ℕ) (y : Lf) (i : ℕ) (hi : i < 5) :
    Fall gops R Cu Cv d e y (gvar 1) (gvar 1) (gvar 2) (gvar 2) (gvar 3) (gvar 3) (gvar 4) (gvar 4) (gvar 0) (gvar 0) i ≤ degs.getD i 0 := by
  rw [deg_indep]
  exact Nat.le_of_ble_eq_true (deg_closed _ _ i (by simp; omega))

def F1 (R : Par) (Cu Cv : Cell) (d e : ℕ) (y : Lf) (p m p' m' t : ℝ) : ℝ := Fall rops R Cu Cv d e y p 1 m 1 p' 1 m' 1 t 1

set_option maxHeartbeats 8000000 in
lemma F1_cont (R : Par) (Cu Cv : Cell) (d e : ℕ) (y : Lf) {f0 f1 f2 f3 f4 : ℝ → ℝ} (h0 : Continuous f0) (h1 : Continuous f1)
    (h2 : Continuous f2) (h3 : Continuous f3) (h4 : Continuous f4) : Continuous fun x => F1 R Cu Cv d e y (f0 x) (f1 x) (f2 x) (f3 x) (f4 x) := by
  unfold F1 Fall half side
  cases Cu.pos <;> cases Cv.pos <;> simp only [Bool.cond_true, Bool.cond_false, rops] <;> fun_prop

/-! Homogeneity -/

lemma side_hom (R : Par) (C : Cell) (p H m J : ℝ) :
    let s := side rops R C (p * H) H (m * J) J
    let s' := side rops R C p 1 m 1
    s.mu = H * J * s'.mu ∧ s.nu = H * J * s'.nu ∧ s.D = H * J * s'.D ∧ s.G = H * J * s'.G ∧ s.P = H * s'.P ∧ s.PJ = H * J * s'.PJ ∧ s.M = J * s'.M ∧
      s.H = H * s'.H ∧ s.J = J * s'.J ∧ s.hu = H * J * s'.hu ∧ s.k = H * s'.k ∧ s.l = H * J * s'.l ∧ s.q = H * J * s'.q ∧ s.r = H * s'.r := by
  unfold side
  cases C.pos <;> simp only [Bool.cond_true, Bool.cond_false, rops] <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

set_option maxHeartbeats 4000000 in
lemma half_hom (R : Par) (C : Cell) (xn xd dm : ℤ) (h1 h2 h3 h4 : ℕ) (y z : ℤ) (u v u' v' : Sd ℝ) (H J H' J' t I : ℝ)
    (hu : u'.mu = H * J * u.mu ∧ u'.nu = H * J * u.nu ∧ u'.D = H * J * u.D ∧ u'.G = H * J * u.G ∧ u'.P = H * u.P ∧ u'.PJ = H * J * u.PJ ∧ u'.M = J * u.M ∧
      u'.H = H * u.H ∧ u'.J = J * u.J ∧ u'.hu = H * J * u.hu ∧ u'.k = H * u.k ∧ u'.l = H * J * u.l ∧ u'.q = H * J * u.q ∧ u'.r = H * u.r)
    (hv : v'.mu = H' * J' * v.mu ∧ v'.nu = H' * J' * v.nu ∧ v'.D = H' * J' * v.D ∧ v'.G = H' * J' * v.G ∧ v'.P = H' * v.P ∧ v'.PJ = H' * J' * v.PJ ∧ v'.M = J' * v.M ∧
      v'.H = H' * v.H ∧ v'.J = J' * v.J ∧ v'.hu = H' * J' * v.hu ∧ v'.k = H' * v.k ∧ v'.l = H' * J' * v.l ∧ v'.q = H' * J' * v.q ∧ v'.r = H' * v.r) :
    half rops R C xn xd dm h1 h2 h3 h4 y z u' v' (t * I) I = H ^ 2 * J ^ 2 * H' ^ 2 * J' ^ 2 * I ^ 2 * half rops R C xn xd dm h1 h2 h3 h4 y z u v t 1 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := hu
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ := hv
  unfold half
  cases C.pos <;> simp only [Bool.cond_true, Bool.cond_false, rops, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14] <;> push_cast <;> ring

set_option maxHeartbeats 4000000 in
lemma Fall_hom (R : Par) (Cu Cv : Cell) (d e : ℕ) (y : Lf) (p H m J p' H' m' J' t I : ℝ) :
    Fall rops R Cu Cv d e y (p * H) H (m * J) J (p' * H') H' (m' * J') J' (t * I) I = H ^ 2 * J ^ 2 * H' ^ 2 * J' ^ 2 * I ^ 2 * F1 R Cu Cv d e y p m p' m' t := by
  have hu := side_hom R Cu p H m J
  have hv := side_hom R Cv p' H' m' J'
  unfold F1 Fall
  simp only
  rw [half_hom R Cu _ _ _ _ _ _ _ _ _ _ _ _ _ H J H' J' t I hu hv, half_hom R Cv _ _ _ _ _ _ _ _ _ _ _ _ _ H' J' H J t I hv hu]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := hu
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ := hv
  simp only [a1, a2, a3, a4, a10, b1, b2, b3, b4, b10]
  generalize half rops R Cu (xn d) (xd d) (Int.ofNat (d - 1)) y.a1 y.a2 y.a3 y.a4 y.ay y.az (side rops R Cu p 1 m 1) (side rops R Cv p' 1 m' 1) t 1 = X
  generalize half rops R Cv (xn e) (xd e) (Int.ofNat (e - 1)) y.b1 y.b2 y.b3 y.b4 y.by' y.bz (side rops R Cv p' 1 m' 1) (side rops R Cu p 1 m 1) t 1 = Y
  generalize side rops R Cu p 1 m 1 = u
  generalize side rops R Cv p' 1 m' 1 = v
  simp only [rops]
  ring

/-- One box, half-open. -/
lemma leaf_open {W : ℕ} (hW : 0 < W) {R : Par} {Cu Cv : Cell} {d e : ℕ} {b0 b1 b2 b3 b4 : Iv} {y : Lf}
    (h : ok W (mask W 243) (Fall zops R Cu Cv d e y (b0.num (Nat.mul W 3)) (b0.den (Nat.mul W 3)) (b1.num (Nat.mul W 9)) (b1.den (Nat.mul W 9))
      (b2.num (Nat.mul W 27)) (b2.den (Nat.mul W 27)) (b3.num (Nat.mul W 81)) (b3.den (Nat.mul W 81)) (b4.num (Nat.mul W 1)) (b4.den (Nat.mul W 1)))
      (Fall bops R Cu Cv d e y b0.bnum b0.bden b1.bnum b1.bden b2.bnum b2.bden b3.bnum b3.bden b4.bnum b4.bden) = true)
    (d0 : 0 < b0.d) (d1 : 0 < b1.d) (d2 : 0 < b2.d) (d3 : 0 < b3.d) (d4 : 0 < b4.d) {x0 x1 x2 x3 x4 : ℝ}
    (h0 : (b0.l : ℝ) ≤ x0 * b0.d ∧ x0 * b0.d < b0.u)
    (h1 : (b1.l : ℝ) ≤ x1 * b1.d ∧ x1 * b1.d < b1.u)
    (h2 : (b2.l : ℝ) ≤ x2 * b2.d ∧ x2 * b2.d < b2.u)
    (h3 : (b3.l : ℝ) ≤ x3 * b3.d ∧ x3 * b3.d < b3.u)
    (h4 : (b4.l : ℝ) ≤ x4 * b4.d ∧ x4 * b4.d < b4.u) :
    0 ≤ F1 R Cu Cv d e y x0 x1 x2 x3 x4 := by
  obtain ⟨z0, p0, e0⟩ := param d0 h0.1 h0.2
  obtain ⟨z1, p1, e1⟩ := param d1 h1.1 h1.2
  obtain ⟨z2, p2, e2⟩ := param d2 h2.1 h2.2
  obtain ⟨z3, p3, e3⟩ := param d3 h3.1 h3.2
  obtain ⟨z4, p4, e4⟩ := param d4 h4.1 h4.2
  set z : ℕ → ℝ := fun i => if i = 0 then z4 else if i = 1 then z0 else if i = 2 then z1 else if i = 3 then z2 else if i = 4 then z3 else 0 with hz
  have zn : ∀ i, 0 ≤ z i := by intro i; simp only [hz]; split_ifs <;> first | assumption | exact le_refl _
  set St : ℕ → ℕ := fun i => W * stride degs i with hS
  let N : (b : Iv) → (j : ℕ) → j < 5 → SubR 5 St z := fun b j hj => ⟨_, _, _, _, Rep.num b j hj⟩
  let D : (b : Iv) → (j : ℕ) → j < 5 → SubR 5 St z := fun b j hj => ⟨_, _, _, _, Rep.den b j hj⟩
  let A := Fall (sops 5 St z) R Cu Cv d e y (N b0 1 (by omega)) (D b0 1 (by omega)) (N b1 2 (by omega)) (D b1 2 (by omega)) (N b2 3 (by omega)) (D b2 3 (by omega)) (N b3 4 (by omega)) (D b3 4 (by omega)) (N b4 0 (by omega)) (D b4 0 (by omega))
  have hA := A.h
  have hr : A.r = _ := Fall_r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hg : A.g = _ := Fall_g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hx : A.x = _ := Fall_x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hb : A.b = _ := Fall_b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hok : ok W (mask W (slots degs)) A.x A.b = true := by rw [hx, hb]; exact h
  have hnn := nonneg_of_ok (G := degs) hW zn hA (fun i hi => by rw [hg]; exact Fall_deg _ _ _ _ _ _ i hi) hok
  rw [hr] at hnn
  have e : Fall rops R Cu Cv d e y ((b0.l : ℝ) + b0.u * z0) (b0.d * (1 + z0)) ((b1.l : ℝ) + b1.u * z1) (b1.d * (1 + z1)) ((b2.l : ℝ) + b2.u * z2) (b2.d * (1 + z2)) ((b3.l : ℝ) + b3.u * z3) (b3.d * (1 + z3)) ((b4.l : ℝ) + b4.u * z4) (b4.d * (1 + z4)) ≥ 0 := hnn
  rw [e0, e1, e2, e3, e4, Fall_hom] at e
  have q0 : (0 : ℝ) < b0.d := by exact_mod_cast d0
  have q1 : (0 : ℝ) < b1.d := by exact_mod_cast d1
  have q2 : (0 : ℝ) < b2.d := by exact_mod_cast d2
  have q3 : (0 : ℝ) < b3.d := by exact_mod_cast d3
  have q4 : (0 : ℝ) < b4.d := by exact_mod_cast d4
  exact nonneg_of_mul_nonneg_right e (by positivity)

/-- One closed box. -/
lemma leaf_closed {W : ℕ} (hW : 0 < W) {R : Par} {Cu Cv : Cell} {d e : ℕ} {b0 b1 b2 b3 b4 : Iv} {y : Lf} (h : leaf W (mask W 243) R Cu Cv d e b0 b1 b2 b3 b4 y = true)
    (d0 : 0 < b0.d ∧ b0.l < b0.u) (d1 : 0 < b1.d ∧ b1.l < b1.u) (d2 : 0 < b2.d ∧ b2.l < b2.u) (d3 : 0 < b3.d ∧ b3.l < b3.u) (d4 : 0 < b4.d ∧ b4.l < b4.u) {x0 x1 x2 x3 x4 : ℝ}
    (h0 : InI x0 b0) (h1 : InI x1 b1) (h2 : InI x2 b2) (h3 : InI x3 b3) (h4 : InI x4 b4) :
    thOK y = true ∧ 0 ≤ F1 R Cu Cv d e y x0 x1 x2 x3 x4 := by
  have h := Bool.and_eq_true_iff.1 h
  refine ⟨h.1, ?_⟩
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
  have hc := F1_cont R Cu Cv d e y (gc b0 x0) (gc b1 x1) (gc b2 x2) (gc b3 x3) (gc b4 x4)
  have h0' : F1 R Cu Cv d e y (g b0 x0 0) (g b1 x1 0) (g b2 x2 0) (g b3 x3 0) (g b4 x4 0) = F1 R Cu Cv d e y x0 x1 x2 x3 x4 := by simp [g]
  rw [← h0']
  have ht' := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine ge_of_tendsto ht' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with e he
  exact leaf_open hW h.2 d0.1 d1.1 d2.1 d3.1 d4.1 (hg b0 x0 e d0 h0 he.1 he.2) (hg b1 x1 e d1 h1 he.1 he.2) (hg b2 x2 e d2 h2 he.1 he.2) (hg b3 x3 e d3 h3 he.1 he.2) (hg b4 x4 e d4 h4 he.1 he.2)

/-- **An accepted tree proves the inequality on the whole box**, with multipliers that depend on the point. -/
theorem chk_sound {W : ℕ} (hW : 0 < W) {R : Par} {Cu Cv : Cell} {d e : ℕ} (T : Tree) : ∀ {b0 b1 b2 b3 b4 : Iv},
    chk W (mask W 243) R Cu Cv d e T b0 b1 b2 b3 b4 = true →
    0 < b0.d ∧ b0.l < b0.u → 0 < b1.d ∧ b1.l < b1.u → 0 < b2.d ∧ b2.l < b2.u → 0 < b3.d ∧ b3.l < b3.u → 0 < b4.d ∧ b4.l < b4.u →
    ∀ {x0 x1 x2 x3 x4 : ℝ}, InI x0 b0 → InI x1 b1 → InI x2 b2 → InI x3 b3 → InI x4 b4 →
    ∃ y : Lf, thOK y = true ∧ 0 ≤ F1 R Cu Cv d e y x0 x1 x2 x3 x4 := by
  induction T with
  | L y =>
    intro b0 b1 b2 b3 b4 h d0 d1 d2 d3 d4 x0 x1 x2 x3 x4 h0 h1 h2 h3 h4
    exact ⟨y, leaf_closed hW h d0 d1 d2 d3 d4 h0 h1 h2 h3 h4⟩
  | S k a b iha ihb =>
    intro b0 b1 b2 b3 b4 h d0 d1 d2 d3 d4 x0 x1 x2 x3 x4 h0 h1 h2 h3 h4
    rcases k with _ | _ | _ | _ | k
    · have h := (Bool.and_eq_true_iff (x := chk W (mask W 243) R Cu Cv d e a (lo b0) b1 b2 b3 b4) (y := chk W (mask W 243) R Cu Cv d e b (hi b0) b1 b2 b3 b4)).1 h
      rcases split_box h0 with h0 | h0
      · exact iha h.1 (lo_ok d0) d1 d2 d3 d4 h0 h1 h2 h3 h4
      · exact ihb h.2 (hi_ok d0) d1 d2 d3 d4 h0 h1 h2 h3 h4
    · have h := (Bool.and_eq_true_iff (x := chk W (mask W 243) R Cu Cv d e a b0 (lo b1) b2 b3 b4) (y := chk W (mask W 243) R Cu Cv d e b b0 (hi b1) b2 b3 b4)).1 h
      rcases split_box h1 with h1 | h1
      · exact iha h.1 d0 (lo_ok d1) d2 d3 d4 h0 h1 h2 h3 h4
      · exact ihb h.2 d0 (hi_ok d1) d2 d3 d4 h0 h1 h2 h3 h4
    · have h := (Bool.and_eq_true_iff (x := chk W (mask W 243) R Cu Cv d e a b0 b1 (lo b2) b3 b4) (y := chk W (mask W 243) R Cu Cv d e b b0 b1 (hi b2) b3 b4)).1 h
      rcases split_box h2 with h2 | h2
      · exact iha h.1 d0 d1 (lo_ok d2) d3 d4 h0 h1 h2 h3 h4
      · exact ihb h.2 d0 d1 (hi_ok d2) d3 d4 h0 h1 h2 h3 h4
    · have h := (Bool.and_eq_true_iff (x := chk W (mask W 243) R Cu Cv d e a b0 b1 b2 (lo b3) b4) (y := chk W (mask W 243) R Cu Cv d e b b0 b1 b2 (hi b3) b4)).1 h
      rcases split_box h3 with h3 | h3
      · exact iha h.1 d0 d1 d2 (lo_ok d3) d4 h0 h1 h2 h3 h4
      · exact ihb h.2 d0 d1 d2 (hi_ok d3) d4 h0 h1 h2 h3 h4
    · have h := (Bool.and_eq_true_iff (x := chk W (mask W 243) R Cu Cv d e a b0 b1 b2 b3 (lo b4)) (y := chk W (mask W 243) R Cu Cv d e b b0 b1 b2 b3 (hi b4))).1 h
      rcases split_box h4 with h4 | h4
      · exact iha h.1 d0 d1 d2 d3 (lo_ok d4) h0 h1 h2 h3 h4
      · exact ihb h.2 d0 d1 d2 d3 (hi_ok d4) h0 h1 h2 h3 h4
end Tf
#print axioms Tf.chk_sound
