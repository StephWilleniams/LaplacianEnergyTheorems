/- Soundness of Check2.lean: an accepted certificate proves the edge inequality on the whole box. -/
import KronSound
import Check2

open Finset
open Kron

namespace Kron

/-- An element of the four models together with the relation between them. -/
structure SubR (n : ℕ) (S : ℕ → ℕ) (z : ℕ → ℝ) where
  x : Z
  b : ℕ
  g : ℕ → ℕ
  r : ℝ
  h : Rep n S z x b g r

def sops (n : ℕ) (S : ℕ → ℕ) (z : ℕ → ℝ) : Ops (SubR n S z) where
  add a c := ⟨zops.add a.x c.x, bops.add a.b c.b, gops.add a.g c.g, rops.add a.r c.r, a.h.add c.h⟩
  sub a c := ⟨zops.sub a.x c.x, bops.sub a.b c.b, gops.sub a.g c.g, rops.sub a.r c.r, a.h.sub c.h⟩
  mul a c := ⟨zops.mul a.x c.x, bops.mul a.b c.b, gops.mul a.g c.g, rops.mul a.r c.r, a.h.mul c.h⟩
  int k := ⟨zops.int k, bops.int k, gops.int k, rops.int k, Rep.int k⟩

end Kron

namespace Edge2

variable {n : ℕ} {S : ℕ → ℕ} {z : ℕ → ℝ}

set_option maxHeartbeats 1000000 in
lemma Fall_x (Cu Cv : Cell) (B Xu Xv : ℤ) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : SubR n S z) :
    (Fall (sops n S z) Cu Cv B Xu Xv a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12).x
      = Fall zops Cu Cv B Xu Xv a1.x a2.x a3.x a4.x a5.x a6.x a7.x a8.x a9.x a10.x a11.x a12.x := by
  unfold Fall side
  cases Nat.beq Cu.k 0 <;> cases Nat.beq Cv.k 0 <;> rfl


set_option maxHeartbeats 1000000 in
lemma Fall_b (Cu Cv : Cell) (B Xu Xv : ℤ) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : SubR n S z) :
    (Fall (sops n S z) Cu Cv B Xu Xv a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12).b
      = Fall bops Cu Cv B Xu Xv a1.b a2.b a3.b a4.b a5.b a6.b a7.b a8.b a9.b a10.b a11.b a12.b := by
  unfold Fall side
  cases Nat.beq Cu.k 0 <;> cases Nat.beq Cv.k 0 <;> rfl

set_option maxHeartbeats 1000000 in
lemma Fall_r (Cu Cv : Cell) (B Xu Xv : ℤ) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : SubR n S z) :
    (Fall (sops n S z) Cu Cv B Xu Xv a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12).r
      = Fall rops Cu Cv B Xu Xv a1.r a2.r a3.r a4.r a5.r a6.r a7.r a8.r a9.r a10.r a11.r a12.r := by
  unfold Fall side
  cases Nat.beq Cu.k 0 <;> cases Nat.beq Cv.k 0 <;> rfl

set_option maxHeartbeats 1000000 in
lemma Fall_g (Cu Cv : Cell) (B Xu Xv : ℤ) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : SubR n S z) :
    (Fall (sops n S z) Cu Cv B Xu Xv a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12).g
      = Fall gops Cu Cv B Xu Xv a1.g a2.g a3.g a4.g a5.g a6.g a7.g a8.g a9.g a10.g a11.g a12.g := by
  unfold Fall side
  cases Nat.beq Cu.k 0 <;> cases Nat.beq Cv.k 0 <;> rfl

def cz (k : ℕ) : Cell := ⟨k, 0, 0, 0, 0, 0, 0, 0, (0, 0), (0, 0), (0, 0), (0, 0), []⟩

lemma deg_closed : ∀ k ∈ [0, 1], ∀ k' ∈ [0, 1], ∀ i ∈ [0, 1, 2, 3],
    Nat.ble (Fall gops (cz k) (cz k') 0 0 0 (gvar 1) (gvar 1) (gvar 2) (gvar 2) (gvar 3) (gvar 3) (gvar 0) (gvar 0)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) i) (degs.getD i 0) = true := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma deg_indep (Cu Cv : Cell) (B Xu Xv : ℤ) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : ℕ → ℕ) :
    ∃ k ∈ [0, 1], ∃ k' ∈ [0, 1], Fall gops Cu Cv B Xu Xv a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
      = Fall gops (cz k) (cz k') 0 0 0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 := by
  refine ⟨bif Nat.beq Cu.k 0 then 0 else 1, by cases Nat.beq Cu.k 0 <;> simp,
    bif Nat.beq Cv.k 0 then 0 else 1, by cases Nat.beq Cv.k 0 <;> simp, ?_⟩
  unfold Fall side
  cases Nat.beq Cu.k 0 <;> cases Nat.beq Cv.k 0 <;> rfl

/-- The declared degrees are correct. Variables: 0 = t, 1 = φ, 2 = m_u, 3 = m_v. -/
lemma Fall_deg (Cu Cv : Cell) (B Xu Xv : ℤ) (i : ℕ) (hi : i < 4) :
    Fall gops Cu Cv B Xu Xv (gvar 1) (gvar 1) (gvar 2) (gvar 2) (gvar 3) (gvar 3) (gvar 0) (gvar 0)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) i ≤ degs.getD i 0 := by
  obtain ⟨k, hk, k', hk', e⟩ := deg_indep Cu Cv B Xu Xv (gvar 1) (gvar 1) (gvar 2) (gvar 2) (gvar 3) (gvar 3)
    (gvar 0) (gvar 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
  rw [e]
  exact Nat.le_of_ble_eq_true (deg_closed k hk k' hk' i (by simp; omega))

/-- a natural number as an element of the models -/
def natS (k : ℕ) : SubR n S z := ⟨⟨k, 0⟩, k, fun _ => 0, k, by
  have h := Rep.int (n := n) (S := S) (z := z) (Int.ofNat k)
  exact h⟩

def F1 (Cu Cv : Cell) (B Xu Xv : ℤ) (phi mu mv t y1 y2 y3 y4 : ℝ) : ℝ :=
  Fall rops Cu Cv B Xu Xv phi 1 mu 1 mv 1 t 1 y1 y2 y3 y4

set_option maxHeartbeats 2000000 in
lemma F1_cont (Cu Cv : Cell) (B Xu Xv : ℤ) (y1 y2 y3 y4 : ℝ) {f1 f2 f3 f4 : ℝ → ℝ} (h1 : Continuous f1)
    (h2 : Continuous f2) (h3 : Continuous f3) (h4 : Continuous f4) :
    Continuous fun d => F1 Cu Cv B Xu Xv (f1 d) (f2 d) (f3 d) (f4 d) y1 y2 y3 y4 := by
  unfold F1 Fall side
  cases Nat.beq Cu.k 0 <;> cases Nat.beq Cv.k 0 <;> simp only [Bool.cond_true, Bool.cond_false, F, tR, rops] <;> fun_prop


/-! Homogeneity: the numerators at a point are the value at the affine point times the product of the denominators. -/

lemma side_hom (C : Cell) (B X : ℤ) (phi hf m hm t ht : ℝ) :
    let s := side rops C B X (phi * hf) hf (m * hm) hm (t * ht) ht
    let s' := side rops C B X phi 1 m 1 t 1
    s.al = hf ^ 4 * hm ^ 5 * ht ^ 2 * s'.al ∧ s.be = hf * hm ^ 3 * s'.be ∧ s.D = hf * hm * s'.D ∧
    s.nx = hf ^ 2 * hm ^ 2 * s'.nx ∧ s.px = hf ^ 2 * hm ^ 2 * s'.px ∧ s.mu = hf * hm * s'.mu ∧
    s.nu = hf * hm * s'.nu ∧ s.G = hf * hm * s'.G := by
  unfold side
  cases Nat.beq C.k 0 <;> simp only [Bool.cond_true, Bool.cond_false, tR, rops] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

lemma Fall_hom (Cu Cv : Cell) (B Xu Xv : ℤ) (phi hf mu hu mv hv t ht y1 y2 y3 y4 : ℝ) :
    Fall rops Cu Cv B Xu Xv (phi * hf) hf (mu * hu) hu (mv * hv) hv (t * ht) ht y1 y2 y3 y4
      = hf ^ 5 * hu ^ 5 * hv ^ 5 * ht ^ 3 * F1 Cu Cv B Xu Xv phi mu mv t y1 y2 y3 y4 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := side_hom Cu B Xu phi hf mu hu t ht
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := side_hom Cv B Xv phi hf mv hv t ht
  unfold F1 Fall F
  simp only [a1, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5, b6, b7, b8]
  generalize side rops Cu B Xu phi 1 mu 1 t 1 = u
  generalize side rops Cv B Xv phi 1 mv 1 t 1 = v
  simp only [rops]
  ring

/-- point of the interval -/
def InI (x : ℝ) (b : Iv) : Prop := (b.l : ℝ) ≤ x * b.d ∧ x * b.d ≤ b.u

lemma param {x : ℝ} {b : Iv} (hd : 0 < b.d) (h1 : (b.l : ℝ) ≤ x * b.d) (h2 : x * b.d < b.u) :
    ∃ z : ℝ, 0 ≤ z ∧ (b.l : ℝ) + b.u * z = x * (b.d * (1 + z)) := by
  refine ⟨(x * b.d - b.l) / (b.u - x * b.d), div_nonneg (by linarith) (by linarith), ?_⟩
  have : (b.u : ℝ) - x * b.d ≠ 0 := by linarith
  field_simp; ring

/-- One box, half-open. -/
lemma leaf_open {W : ℕ} (hW : 0 < W) {Cu Cv : Cell} {B Xu Xv : ℤ} {bf bu bv bt : Iv} {y1 y2 y3 y4 : ℕ}
    (h : leaf W (mask W 864) Cu Cv B Xu Xv bf bu bv bt y1 y2 y3 y4 = true)
    (df : 0 < bf.d) (du : 0 < bu.d) (dv : 0 < bv.d) (dt : 0 < bt.d) {phi mu mv t : ℝ}
    (hf : (bf.l : ℝ) ≤ phi * bf.d ∧ phi * bf.d < bf.u) (hu : (bu.l : ℝ) ≤ mu * bu.d ∧ mu * bu.d < bu.u)
    (hv : (bv.l : ℝ) ≤ mv * bv.d ∧ mv * bv.d < bv.u) (ht : (bt.l : ℝ) ≤ t * bt.d ∧ t * bt.d < bt.u) :
    0 ≤ F1 Cu Cv B Xu Xv phi mu mv t y1 y2 y3 y4 := by
  obtain ⟨zf, zf0, ef⟩ := param df hf.1 hf.2
  obtain ⟨zu, zu0, eu⟩ := param du hu.1 hu.2
  obtain ⟨zv, zv0, ev⟩ := param dv hv.1 hv.2
  obtain ⟨zt, zt0, et⟩ := param dt ht.1 ht.2
  set z : ℕ → ℝ := fun i => if i = 0 then zt else if i = 1 then zf else if i = 2 then zu else if i = 3 then zv else 0 with hz
  have z0 : ∀ i, 0 ≤ z i := by intro i; simp only [hz]; split_ifs <;> first | assumption | exact le_refl _
  set S : ℕ → ℕ := fun i => W * stride degs i with hS
  let N : (b : Iv) → (j : ℕ) → j < 4 → SubR 4 S z := fun b j hj => ⟨_, _, _, _, Rep.num b j hj⟩
  let D : (b : Iv) → (j : ℕ) → j < 4 → SubR 4 S z := fun b j hj => ⟨_, _, _, _, Rep.den b j hj⟩
  let A := Fall (sops 4 S z) Cu Cv B Xu Xv (N bf 1 (by omega)) (D bf 1 (by omega)) (N bu 2 (by omega)) (D bu 2 (by omega))
    (N bv 3 (by omega)) (D bv 3 (by omega)) (N bt 0 (by omega)) (D bt 0 (by omega)) (natS y1) (natS y2) (natS y3) (natS y4)
  have hA := A.h
  have hr : A.r = _ := Fall_r Cu Cv B Xu Xv _ _ _ _ _ _ _ _ _ _ _ _
  have hg : A.g = _ := Fall_g Cu Cv B Xu Xv _ _ _ _ _ _ _ _ _ _ _ _
  have hx : A.x = _ := Fall_x Cu Cv B Xu Xv _ _ _ _ _ _ _ _ _ _ _ _
  have hb : A.b = _ := Fall_b Cu Cv B Xu Xv _ _ _ _ _ _ _ _ _ _ _ _
  have hok : ok W (mask W (slots degs)) A.x A.b = true := by rw [hx, hb]; exact h
  have hnn := nonneg_of_ok (G := degs) hW z0 hA (fun i hi => by rw [hg]; exact Fall_deg Cu Cv B Xu Xv i hi) hok
  rw [hr] at hnn
  have e : Fall rops Cu Cv B Xu Xv ((bf.l : ℝ) + bf.u * zf) (bf.d * (1 + zf)) (bu.l + bu.u * zu) (bu.d * (1 + zu))
      (bv.l + bv.u * zv) (bv.d * (1 + zv)) (bt.l + bt.u * zt) (bt.d * (1 + zt)) y1 y2 y3 y4 ≥ 0 := hnn
  rw [ef, eu, ev, et, Fall_hom] at e
  have q1 : (0 : ℝ) < bf.d := by exact_mod_cast df
  have q2 : (0 : ℝ) < bu.d := by exact_mod_cast du
  have q3 : (0 : ℝ) < bv.d := by exact_mod_cast dv
  have q4 : (0 : ℝ) < bt.d := by exact_mod_cast dt
  exact nonneg_of_mul_nonneg_right e (by positivity)

/-- One closed box. -/
lemma leaf_closed {W : ℕ} (hW : 0 < W) {Cu Cv : Cell} {B Xu Xv : ℤ} {bf bu bv bt : Iv} {y1 y2 y3 y4 : ℕ}
    (h : leaf W (mask W 864) Cu Cv B Xu Xv bf bu bv bt y1 y2 y3 y4 = true)
    (df : 0 < bf.d) (du : 0 < bu.d) (dv : 0 < bv.d) (dt : 0 < bt.d)
    (lf : bf.l < bf.u) (lu : bu.l < bu.u) (lv : bv.l < bv.u) (lt : bt.l < bt.u) {phi mu mv t : ℝ}
    (hf : InI phi bf) (hu : InI mu bu) (hv : InI mv bv) (ht : InI t bt) :
    0 ≤ F1 Cu Cv B Xu Xv phi mu mv t y1 y2 y3 y4 := by
  -- move the point a little towards the lower corner
  let g : Iv → ℝ → ℝ → ℝ := fun b x d => x - d * (x - b.l / b.d)
  have hg : ∀ (b : Iv) (x d : ℝ), 0 < b.d → b.l < b.u → InI x b → 0 < d → d < 1 →
      (b.l : ℝ) ≤ g b x d * b.d ∧ g b x d * b.d < b.u := by
    intro b x d hb hl hx h0 h1
    have q : (0 : ℝ) < b.d := by exact_mod_cast hb
    have l : (b.l : ℝ) < b.u := by exact_mod_cast hl
    have e : g b x d * b.d = x * b.d - d * (x * b.d - b.l) := by simp only [g]; field_simp
    rw [e]
    obtain ⟨a1, a2⟩ := hx
    constructor
    · nlinarith
    · rcases a1.eq_or_lt with h | h
      · rw [← h]; linarith
      · nlinarith
  have gc : ∀ b x, Continuous (g b x) := fun b x => by simp only [g]; fun_prop
  have hc := F1_cont Cu Cv B Xu Xv y1 y2 y3 y4 (gc bf phi) (gc bu mu) (gc bv mv) (gc bt t)
  have h0 : F1 Cu Cv B Xu Xv (g bf phi 0) (g bu mu 0) (g bv mv 0) (g bt t 0) y1 y2 y3 y4
      = F1 Cu Cv B Xu Xv phi mu mv t y1 y2 y3 y4 := by simp [g]
  rw [← h0]
  have ht' := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine ge_of_tendsto ht' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with d hd
  exact leaf_open hW h df du dv dt (hg bf phi d df lf hf hd.1 hd.2) (hg bu mu d du lu hu hd.1 hd.2)
    (hg bv mv d dv lv hv hd.1 hd.2) (hg bt t d dt lt ht hd.1 hd.2)

lemma split_box {x : ℝ} {b : Iv} (h : InI x b) : InI x (lo b) ∨ InI x (hi b) := by
  obtain ⟨h1, h2⟩ := h
  simp only [InI, lo, hi]
  have e1 : ((Int.mul 2 b.l : ℤ) : ℝ) = 2 * b.l := by show ((2 * b.l : ℤ) : ℝ) = _; push_cast; ring
  have e2 : ((Int.mul 2 b.u : ℤ) : ℝ) = 2 * b.u := by show ((2 * b.u : ℤ) : ℝ) = _; push_cast; ring
  have e3 : ((Int.add b.l b.u : ℤ) : ℝ) = b.l + b.u := by show ((b.l + b.u : ℤ) : ℝ) = _; push_cast; ring
  have e4 : ((Nat.mul 2 b.d : ℕ) : ℝ) = 2 * b.d := by show ((2 * b.d : ℕ) : ℝ) = _; push_cast; ring
  rw [e1, e2, e3, e4]
  rcases le_total (x * (2 * b.d)) (b.l + b.u) with h | h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

lemma lo_ok {b : Iv} (hd : 0 < b.d) (hl : b.l < b.u) : 0 < (lo b).d ∧ (lo b).l < (lo b).u :=
  ⟨Nat.mul_pos two_pos hd, by show 2 * b.l < b.l + b.u; linarith⟩
lemma hi_ok {b : Iv} (hd : 0 < b.d) (hl : b.l < b.u) : 0 < (hi b).d ∧ (hi b).l < (hi b).u :=
  ⟨Nat.mul_pos two_pos hd, by show b.l + b.u < 2 * b.u; linarith⟩

/-- **An accepted tree proves the inequality on the whole box**, with multipliers `y_i ≥ 0` that depend on the point. -/
theorem chk_sound {W : ℕ} (hW : 0 < W) {Cu Cv : Cell} {B Xu Xv : ℤ} (T : Tree) : ∀ {bf bu bv bt : Iv},
    chk W (mask W 864) Cu Cv B Xu Xv T bf bu bv bt = true →
    0 < bf.d ∧ bf.l < bf.u → 0 < bu.d ∧ bu.l < bu.u → 0 < bv.d ∧ bv.l < bv.u → 0 < bt.d ∧ bt.l < bt.u →
    ∀ {phi mu mv t : ℝ}, InI phi bf → InI mu bu → InI mv bv → InI t bt →
    ∃ y1 y2 y3 y4 : ℝ, 0 ≤ y1 ∧ 0 ≤ y2 ∧ 0 ≤ y3 ∧ 0 ≤ y4 ∧ 0 ≤ F1 Cu Cv B Xu Xv phi mu mv t y1 y2 y3 y4 := by
  induction T with
  | L y1 y2 y3 y4 =>
    intro bf bu bv bt h df du dv dt phi mu mv t hf hu hv ht
    exact ⟨y1, y2, y3, y4, Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _,
      leaf_closed hW h df.1 du.1 dv.1 dt.1 df.2 du.2 dv.2 dt.2 hf hu hv ht⟩
  | S k a b iha ihb =>
    intro bf bu bv bt h df du dv dt phi mu mv t hf hu hv ht
    rcases k with _ | _ | _ | k
    · have h := (Bool.and_eq_true_iff (x := chk W (mask W 864) Cu Cv B Xu Xv a  (lo bf) bu bv bt)
        (y := chk W (mask W 864) Cu Cv B Xu Xv b  (hi bf) bu bv bt)).1 h
      rcases split_box hf with hf | hf
      · exact iha h.1 (lo_ok df.1 df.2) du dv dt hf hu hv ht
      · exact ihb h.2 (hi_ok df.1 df.2) du dv dt hf hu hv ht
    · have h := (Bool.and_eq_true_iff (x := chk W (mask W 864) Cu Cv B Xu Xv a bf (lo bu) bv bt)
        (y := chk W (mask W 864) Cu Cv B Xu Xv b bf (hi bu) bv bt)).1 h
      rcases split_box hu with hu | hu
      · exact iha h.1 df (lo_ok du.1 du.2) dv dt hf hu hv ht
      · exact ihb h.2 df (hi_ok du.1 du.2) dv dt hf hu hv ht
    · have h := (Bool.and_eq_true_iff (x := chk W (mask W 864) Cu Cv B Xu Xv a bf bu (lo bv) bt)
        (y := chk W (mask W 864) Cu Cv B Xu Xv b bf bu (hi bv) bt)).1 h
      rcases split_box hv with hv | hv
      · exact iha h.1 df du (lo_ok dv.1 dv.2) dt hf hu hv ht
      · exact ihb h.2 df du (hi_ok dv.1 dv.2) dt hf hu hv ht
    · have h := (Bool.and_eq_true_iff (x := chk W (mask W 864) Cu Cv B Xu Xv a bf bu bv (lo bt) )
        (y := chk W (mask W 864) Cu Cv B Xu Xv b bf bu bv (hi bt) )).1 h
      rcases split_box ht with ht | ht
      · exact iha h.1 df du dv (lo_ok dt.1 dt.2) hf hu hv ht
      · exact ihb h.2 df du dv (hi_ok dt.1 dt.2) hf hu hv ht

end Edge2
#print axioms Edge2.chk_sound
