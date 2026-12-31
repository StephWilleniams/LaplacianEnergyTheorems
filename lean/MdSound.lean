/- Soundness of the checker in MdEdge.lean: an accepted certificate proves the edge inequality on the whole box. -/
import BdSound
import MdEdge

open Finset
open Kron

namespace Md
open Edge2 (InI param natS)
open Bdg (Tree lo hi split_box lo_ok hi_ok)

variable {N : ℕ} {S : ℕ → ℕ} {z : ℕ → ℝ}

set_option maxHeartbeats 2000000 in
lemma Fall_x (pu pv : Bool) (ku kv a Q B0 B1 d d' ka l0 l1 ka' l0' l1' kuu kvv kuv : ℤ) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : SubR N S z) :
    (Fall (sops N S z) pu pv ku kv a Q B0 B1 d d' ka l0 l1 ka' l0' l1' kuu kvv kuv a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14).x
      = Fall zops pu pv ku kv a Q B0 B1 d d' ka l0 l1 ka' l0' l1' kuu kvv kuv a1.x a2.x a3.x a4.x a5.x a6.x a7.x a8.x a9.x a10.x a11.x a12.x a13.x a14.x := by
  unfold Fall side
  cases pu <;> cases pv <;> rfl

set_option maxHeartbeats 2000000 in
lemma Fall_b (pu pv : Bool) (ku kv a Q B0 B1 d d' ka l0 l1 ka' l0' l1' kuu kvv kuv : ℤ) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : SubR N S z) :
    (Fall (sops N S z) pu pv ku kv a Q B0 B1 d d' ka l0 l1 ka' l0' l1' kuu kvv kuv a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14).b
      = Fall bops pu pv ku kv a Q B0 B1 d d' ka l0 l1 ka' l0' l1' kuu kvv kuv a1.b a2.b a3.b a4.b a5.b a6.b a7.b a8.b a9.b a10.b a11.b a12.b a13.b a14.b := by
  unfold Fall side
  cases pu <;> cases pv <;> rfl

set_option maxHeartbeats 2000000 in
lemma Fall_r (pu pv : Bool) (ku kv a Q B0 B1 d d' ka l0 l1 ka' l0' l1' kuu kvv kuv : ℤ) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : SubR N S z) :
    (Fall (sops N S z) pu pv ku kv a Q B0 B1 d d' ka l0 l1 ka' l0' l1' kuu kvv kuv a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14).r
      = Fall rops pu pv ku kv a Q B0 B1 d d' ka l0 l1 ka' l0' l1' kuu kvv kuv a1.r a2.r a3.r a4.r a5.r a6.r a7.r a8.r a9.r a10.r a11.r a12.r a13.r a14.r := by
  unfold Fall side
  cases pu <;> cases pv <;> rfl

set_option maxHeartbeats 2000000 in
lemma Fall_g (pu pv : Bool) (ku kv a Q B0 B1 d d' ka l0 l1 ka' l0' l1' kuu kvv kuv : ℤ) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : SubR N S z) :
    (Fall (sops N S z) pu pv ku kv a Q B0 B1 d d' ka l0 l1 ka' l0' l1' kuu kvv kuv a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14).g
      = Fall gops pu pv ku kv a Q B0 B1 d d' ka l0 l1 ka' l0' l1' kuu kvv kuv a1.g a2.g a3.g a4.g a5.g a6.g a7.g a8.g a9.g a10.g a11.g a12.g a13.g a14.g := by
  unfold Fall side
  cases pu <;> cases pv <;> rfl

/- order of the arguments of `Fall`: C H M J M' J' T I y1 ... y6 -/
lemma deg_closed : ∀ k k' : Bool, ∀ i ∈ [0, 1, 2, 3],
    Nat.ble (Fall gops k k' 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (gvar 1) (gvar 1) (gvar 2) (gvar 2) (gvar 3) (gvar 3) (gvar 0) (gvar 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) i) (degs.getD i 0) = true := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma deg_indep (pu pv : Bool) (ku kv a Q B0 B1 d d' ka l0 l1 ka' l0' l1' kuu kvv kuv : ℤ) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : ℕ → ℕ) :
    Fall gops pu pv ku kv a Q B0 B1 d d' ka l0 l1 ka' l0' l1' kuu kvv kuv a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 = Fall gops pu pv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 := by
  unfold Fall side
  cases pu <;> cases pv <;> rfl

/-- The declared degrees are correct. Variables: 0 = t, 1 = c, 2 = m_u, 3 = m_v. -/
lemma Fall_deg (pu pv : Bool) (ku kv a Q B0 B1 d d' ka l0 l1 ka' l0' l1' kuu kvv kuv : ℤ) (i : ℕ) (hi : i < 4) :
    Fall gops pu pv ku kv a Q B0 B1 d d' ka l0 l1 ka' l0' l1' kuu kvv kuv (gvar 1) (gvar 1) (gvar 2) (gvar 2) (gvar 3) (gvar 3) (gvar 0) (gvar 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) i ≤ degs.getD i 0 := by
  rw [deg_indep]
  exact Nat.le_of_ble_eq_true (deg_closed _ _ i (by simp; omega))

def F1 (pu pv : Bool) (ku kv a Q B0 B1 d d' ka l0 l1 ka' l0' l1' kuu kvv kuv : ℤ) (c m m' t y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  Fall rops pu pv ku kv a Q B0 B1 d d' ka l0 l1 ka' l0' l1' kuu kvv kuv c 1 m 1 m' 1 t 1 y1 y2 y3 y4 y5 y6

set_option maxHeartbeats 4000000 in
lemma F1_cont (pu pv : Bool) (ku kv a Q B0 B1 d d' ka l0 l1 ka' l0' l1' kuu kvv kuv : ℤ) (y1 y2 y3 y4 y5 y6 : ℝ) {f0 f1 f2 f3 : ℝ → ℝ} (h0 : Continuous f0) (h1 : Continuous f1)
    (h2 : Continuous f2) (h3 : Continuous f3) :
    Continuous fun e => F1 pu pv ku kv a Q B0 B1 d d' ka l0 l1 ka' l0' l1' kuu kvv kuv (f0 e) (f1 e) (f2 e) (f3 e) y1 y2 y3 y4 y5 y6 := by
  unfold F1 Fall side
  cases pu <;> cases pv <;> simp only [Bool.cond_true, Bool.cond_false, F, rops] <;> fun_prop

/-! Homogeneity -/

lemma side_hom (pos : Bool) (k Q B0 B1 l0 l1 : ℤ) (c H m J : ℝ) :
    let s := side rops pos k Q B0 B1 l0 l1 (c * H) H (m * J) J
    let s' := side rops pos k Q B0 B1 l0 l1 c 1 m 1
    s.mu = H * J * s'.mu ∧ s.nu = H * J * s'.nu ∧ s.th = H * J * s'.th ∧ s.G = H ^ 2 * J * s'.G ∧ s.P = H * s'.P ∧ s.V = H ^ 3 * J ^ 2 * s'.V ∧
      s.la = J * s'.la ∧ s.m = J * s'.m := by
  unfold side
  cases pos <;> simp only [Bool.cond_true, Bool.cond_false, rops] <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

set_option maxHeartbeats 1000000 in
lemma Fall_hom (pu pv : Bool) (ku kv a Q B0 B1 d d' ka l0 l1 ka' l0' l1' kuu kvv kuv : ℤ) (c H m J m' J' t I y1 y2 y3 y4 y5 y6 : ℝ) :
    Fall rops pu pv ku kv a Q B0 B1 d d' ka l0 l1 ka' l0' l1' kuu kvv kuv (c * H) H (m * J) J (m' * J') J' (t * I) I y1 y2 y3 y4 y5 y6
      = H ^ 5 * J ^ 3 * J' ^ 3 * I ^ 3 * F1 pu pv ku kv a Q B0 B1 d d' ka l0 l1 ka' l0' l1' kuu kvv kuv c m m' t y1 y2 y3 y4 y5 y6 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := side_hom pu ku Q B0 B1 l0 l1 c H m J
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := side_hom pv kv Q B0 B1 l0' l1' c H m' J'
  unfold F1 Fall F
  simp only [a1, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5, b6, b7, b8]
  generalize side rops pu ku Q B0 B1 l0 l1 c 1 m 1 = u
  generalize side rops pv kv Q B0 B1 l0' l1' c 1 m' 1 = v
  simp only [rops]
  ring

def FT (S : Cell) (x y : Ty) (c m m' t y1 y2 y3 y4 y5 y6 : ℝ) : ℝ := F1 (S.pos x) (S.pos y) (Int.ofNat x.k) (Int.ofNat y.k) S.a (Int.ofNat S.Q) S.B0 S.B1 (Int.ofNat x.d) (Int.ofNat y.d) x.ka x.l0 x.l1 y.ka y.l0 y.l1 (S.K x x) (S.K y y) (S.K x y) c m m' t y1 y2 y3 y4 y5 y6

/-- One box, half-open. -/
lemma leaf_open {S : Cell} (hW : 0 < S.W) {x y : Ty} {b0 b1 b2 b3 : Iv} {y1 y2 y3 y4 y5 y6 : ℕ}
    (h : leaf S (mask S.W 384) x y b0 b1 b2 b3 y1 y2 y3 y4 y5 y6 = true)
    (d0 : 0 < b0.d) (d1 : 0 < b1.d) (d2 : 0 < b2.d) (d3 : 0 < b3.d) {x0 x1 x2 x3 : ℝ}
    (h0 : (b0.l : ℝ) ≤ x0 * b0.d ∧ x0 * b0.d < b0.u)
    (h1 : (b1.l : ℝ) ≤ x1 * b1.d ∧ x1 * b1.d < b1.u)
    (h2 : (b2.l : ℝ) ≤ x2 * b2.d ∧ x2 * b2.d < b2.u)
    (h3 : (b3.l : ℝ) ≤ x3 * b3.d ∧ x3 * b3.d < b3.u) :
    0 ≤ FT S x y x0 x1 x2 x3 y1 y2 y3 y4 y5 y6 := by
  obtain ⟨z0, p0, e0⟩ := param d0 h0.1 h0.2
  obtain ⟨z1, p1, e1⟩ := param d1 h1.1 h1.2
  obtain ⟨z2, p2, e2⟩ := param d2 h2.1 h2.2
  obtain ⟨z3, p3, e3⟩ := param d3 h3.1 h3.2
  set z : ℕ → ℝ := fun i => if i = 0 then z3 else if i = 1 then z0 else if i = 2 then z1 else if i = 3 then z2 else 0 with hz
  have zn : ∀ i, 0 ≤ z i := by intro i; simp only [hz]; split_ifs <;> first | assumption | exact le_refl _
  set St : ℕ → ℕ := fun i => S.W * stride degs i with hS
  let N : (b : Iv) → (j : ℕ) → j < 4 → SubR 4 St z := fun b j hj => ⟨_, _, _, _, Rep.num b j hj⟩
  let D : (b : Iv) → (j : ℕ) → j < 4 → SubR 4 St z := fun b j hj => ⟨_, _, _, _, Rep.den b j hj⟩
  let A := Fall (sops 4 St z) (S.pos x) (S.pos y) (Int.ofNat x.k) (Int.ofNat y.k) S.a (Int.ofNat S.Q) S.B0 S.B1 (Int.ofNat x.d) (Int.ofNat y.d) x.ka x.l0 x.l1 y.ka y.l0 y.l1 (S.K x x) (S.K y y) (S.K x y) (N b0 1 (by omega)) (D b0 1 (by omega)) (N b1 2 (by omega)) (D b1 2 (by omega)) (N b2 3 (by omega)) (D b2 3 (by omega)) (N b3 0 (by omega)) (D b3 0 (by omega)) (natS y1) (natS y2) (natS y3) (natS y4) (natS y5) (natS y6)
  have hA := A.h
  have hr : A.r = _ := Fall_r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hg : A.g = _ := Fall_g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hx : A.x = _ := Fall_x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hb : A.b = _ := Fall_b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hok : ok S.W (mask S.W (slots degs)) A.x A.b = true := by rw [hx, hb]; exact h
  have hnn := nonneg_of_ok (G := degs) hW zn hA (fun i hi => by rw [hg]; exact Fall_deg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i hi) hok
  rw [hr] at hnn
  have e : Fall rops (S.pos x) (S.pos y) (Int.ofNat x.k) (Int.ofNat y.k) S.a (Int.ofNat S.Q) S.B0 S.B1 (Int.ofNat x.d) (Int.ofNat y.d) x.ka x.l0 x.l1 y.ka y.l0 y.l1 (S.K x x) (S.K y y) (S.K x y) ((b0.l : ℝ) + b0.u * z0) (b0.d * (1 + z0)) ((b1.l : ℝ) + b1.u * z1) (b1.d * (1 + z1)) ((b2.l : ℝ) + b2.u * z2) (b2.d * (1 + z2)) ((b3.l : ℝ) + b3.u * z3) (b3.d * (1 + z3)) y1 y2 y3 y4 y5 y6 ≥ 0 := hnn
  rw [e0, e1, e2, e3, Fall_hom] at e
  have q0 : (0 : ℝ) < b0.d := by exact_mod_cast d0
  have q1 : (0 : ℝ) < b1.d := by exact_mod_cast d1
  have q2 : (0 : ℝ) < b2.d := by exact_mod_cast d2
  have q3 : (0 : ℝ) < b3.d := by exact_mod_cast d3
  exact nonneg_of_mul_nonneg_right e (by positivity)

/-- One closed box. -/
lemma leaf_closed {S : Cell} (hW : 0 < S.W) {x y : Ty} {b0 b1 b2 b3 : Iv} {y1 y2 y3 y4 y5 y6 : ℕ}
    (h : leaf S (mask S.W 384) x y b0 b1 b2 b3 y1 y2 y3 y4 y5 y6 = true)
    (d0 : 0 < b0.d ∧ b0.l < b0.u) (d1 : 0 < b1.d ∧ b1.l < b1.u) (d2 : 0 < b2.d ∧ b2.l < b2.u) (d3 : 0 < b3.d ∧ b3.l < b3.u) {x0 x1 x2 x3 : ℝ}
    (h0 : InI x0 b0) (h1 : InI x1 b1) (h2 : InI x2 b2) (h3 : InI x3 b3) :
    0 ≤ FT S x y x0 x1 x2 x3 y1 y2 y3 y4 y5 y6 := by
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
  have hc : Continuous fun e => FT S x y (g b0 x0 e) (g b1 x1 e) (g b2 x2 e) (g b3 x3 e) y1 y2 y3 y4 y5 y6 :=
    F1_cont _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ y1 y2 y3 y4 y5 y6 (gc b0 x0) (gc b1 x1) (gc b2 x2) (gc b3 x3)
  have h0' : FT S x y (g b0 x0 0) (g b1 x1 0) (g b2 x2 0) (g b3 x3 0) y1 y2 y3 y4 y5 y6 = FT S x y x0 x1 x2 x3 y1 y2 y3 y4 y5 y6 := by simp [g]
  rw [← h0']
  have ht' := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine ge_of_tendsto ht' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with e he
  exact leaf_open hW h d0.1 d1.1 d2.1 d3.1 (hg b0 x0 e d0 h0 he.1 he.2) (hg b1 x1 e d1 h1 he.1 he.2) (hg b2 x2 e d2 h2 he.1 he.2) (hg b3 x3 e d3 h3 he.1 he.2)

/-- **An accepted tree proves the inequality on the whole box**, with multipliers `y_i ≥ 0` that depend on the point. -/
theorem chk_sound {S : Cell} (hW : 0 < S.W) {x y : Ty} (T : Tree) : ∀ {b0 b1 b2 b3 : Iv},
    chk S (mask S.W 384) x y T b0 b1 b2 b3 = true →
    0 < b0.d ∧ b0.l < b0.u → 0 < b1.d ∧ b1.l < b1.u → 0 < b2.d ∧ b2.l < b2.u → 0 < b3.d ∧ b3.l < b3.u →
    ∀ {x0 x1 x2 x3 : ℝ}, InI x0 b0 → InI x1 b1 → InI x2 b2 → InI x3 b3 →
    ∃ y1 y2 y3 y4 y5 y6 : ℝ, 0 ≤ y1 ∧ 0 ≤ y2 ∧ 0 ≤ y3 ∧ 0 ≤ y4 ∧ 0 ≤ y5 ∧ 0 ≤ y6 ∧ 0 ≤ FT S x y x0 x1 x2 x3 y1 y2 y3 y4 y5 y6 := by
  induction T with
  | L y1 y2 y3 y4 y5 y6 =>
    intro b0 b1 b2 b3 h d0 d1 d2 d3 x0 x1 x2 x3 h0 h1 h2 h3
    exact ⟨y1, y2, y3, y4, y5, y6, Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _, leaf_closed hW h d0 d1 d2 d3 h0 h1 h2 h3⟩
  | S k a b iha ihb =>
    intro b0 b1 b2 b3 h d0 d1 d2 d3 x0 x1 x2 x3 h0 h1 h2 h3
    rcases k with _ | _ | _ | k
    · have h := (Bool.and_eq_true_iff (x := chk S (mask S.W 384) x y a (lo b0) b1 b2 b3) (y := chk S (mask S.W 384) x y b (hi b0) b1 b2 b3)).1 h
      rcases split_box h0 with h0 | h0
      · exact iha h.1 (lo_ok d0) d1 d2 d3 h0 h1 h2 h3
      · exact ihb h.2 (hi_ok d0) d1 d2 d3 h0 h1 h2 h3
    · have h := (Bool.and_eq_true_iff (x := chk S (mask S.W 384) x y a b0 (lo b1) b2 b3) (y := chk S (mask S.W 384) x y b b0 (hi b1) b2 b3)).1 h
      rcases split_box h1 with h1 | h1
      · exact iha h.1 d0 (lo_ok d1) d2 d3 h0 h1 h2 h3
      · exact ihb h.2 d0 (hi_ok d1) d2 d3 h0 h1 h2 h3
    · have h := (Bool.and_eq_true_iff (x := chk S (mask S.W 384) x y a b0 b1 (lo b2) b3) (y := chk S (mask S.W 384) x y b b0 b1 (hi b2) b3)).1 h
      rcases split_box h2 with h2 | h2
      · exact iha h.1 d0 d1 (lo_ok d2) d3 h0 h1 h2 h3
      · exact ihb h.2 d0 d1 (hi_ok d2) d3 h0 h1 h2 h3
    · have h := (Bool.and_eq_true_iff (x := chk S (mask S.W 384) x y a b0 b1 b2 (lo b3)) (y := chk S (mask S.W 384) x y b b0 b1 b2 (hi b3))).1 h
      rcases split_box h3 with h3 | h3
      · exact iha h.1 d0 d1 d2 (lo_ok d3) h0 h1 h2 h3
      · exact ihb h.2 d0 d1 d2 (hi_ok d3) h0 h1 h2 h3
end Md
#print axioms Md.chk_sound
