/- Soundness of the checker of ElEdge.lean. -/
import Sound2
import ElEdge

open Finset
open Kron

namespace El

variable {n : ℕ} {S : ℕ → ℕ} {z : ℕ → ℝ}

set_option maxHeartbeats 1000000 in
lemma Fall_x (k : Con) (Cu Cv : Cell) (e e' zu zv : ℤ) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : SubR n S z) :
    (Fall (sops n S z) k Cu Cv e e' zu zv a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14).x
      = Fall zops k Cu Cv e e' zu zv a1.x a2.x a3.x a4.x a5.x a6.x a7.x a8.x a9.x a10.x a11.x a12.x a13.x a14.x := by
  unfold Fall side
  cases Cu.pos <;> cases Cv.pos <;> rfl


set_option maxHeartbeats 1000000 in
lemma Fall_b (k : Con) (Cu Cv : Cell) (e e' zu zv : ℤ) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : SubR n S z) :
    (Fall (sops n S z) k Cu Cv e e' zu zv a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14).b
      = Fall bops k Cu Cv e e' zu zv a1.b a2.b a3.b a4.b a5.b a6.b a7.b a8.b a9.b a10.b a11.b a12.b a13.b a14.b := by
  unfold Fall side
  cases Cu.pos <;> cases Cv.pos <;> rfl

set_option maxHeartbeats 1000000 in
lemma Fall_r (k : Con) (Cu Cv : Cell) (e e' zu zv : ℤ) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : SubR n S z) :
    (Fall (sops n S z) k Cu Cv e e' zu zv a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14).r
      = Fall rops k Cu Cv e e' zu zv a1.r a2.r a3.r a4.r a5.r a6.r a7.r a8.r a9.r a10.r a11.r a12.r a13.r a14.r := by
  unfold Fall side
  cases Cu.pos <;> cases Cv.pos <;> rfl

set_option maxHeartbeats 1000000 in
lemma Fall_g (k : Con) (Cu Cv : Cell) (e e' zu zv : ℤ) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : SubR n S z) :
    (Fall (sops n S z) k Cu Cv e e' zu zv a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14).g
      = Fall gops k Cu Cv e e' zu zv a1.g a2.g a3.g a4.g a5.g a6.g a7.g a8.g a9.g a10.g a11.g a12.g a13.g a14.g := by
  unfold Fall side
  cases Cu.pos <;> cases Cv.pos <;> rfl

def cz (b : Bool) : Cell := ⟨false, b, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, []⟩
def kz : Con := ⟨0, 0, 0, []⟩

lemma deg_closed : ∀ b b' : Bool, ∀ i ∈ [0, 1, 2, 3],
    Nat.ble (Fall gops kz (cz b) (cz b') 0 0 0 0 (gvar 1) (gvar 1) (gvar 2) (gvar 2) (gvar 3) (gvar 3) (gvar 0) (gvar 0)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) i) (degs.getD i 0) = true := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma deg_indep (k : Con) (Cu Cv : Cell) (e e' zu zv : ℤ) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : ℕ → ℕ) :
    Fall gops k Cu Cv e e' zu zv a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
      = Fall gops kz (cz Cu.pos) (cz Cv.pos) 0 0 0 0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 := by
  unfold Fall side
  cases Cu.pos <;> cases Cv.pos <;> rfl

/-- The declared degrees are correct. Variables: 0 = t, 1 = φ, 2 = m_u, 3 = m_v. -/
lemma Fall_deg (k : Con) (Cu Cv : Cell) (e e' zu zv : ℤ) (i : ℕ) (hi : i < 4) :
    Fall gops k Cu Cv e e' zu zv (gvar 1) (gvar 1) (gvar 2) (gvar 2) (gvar 3) (gvar 3) (gvar 0) (gvar 0)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) i ≤ degs.getD i 0 := by
  rw [deg_indep]
  exact Nat.le_of_ble_eq_true (deg_closed _ _ i (by simp; omega))

/-- a natural number as an element of the models -/
def natS (k : ℕ) : SubR n S z := ⟨⟨k, 0⟩, k, fun _ => 0, k, by
  have h := Rep.int (n := n) (S := S) (z := z) (Int.ofNat k)
  exact h⟩

def F1 (k : Con) (Cu Cv : Cell) (e e' zu zv : ℤ) (phi mu mv t y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  Fall rops k Cu Cv e e' zu zv phi 1 mu 1 mv 1 t 1 y1 y2 y3 y4 y5 y6

set_option maxHeartbeats 2000000 in
lemma F1_cont (k : Con) (Cu Cv : Cell) (e e' zu zv : ℤ) (y1 y2 y3 y4 y5 y6 : ℝ) {f1 f2 f3 f4 : ℝ → ℝ} (h1 : Continuous f1)
    (h2 : Continuous f2) (h3 : Continuous f3) (h4 : Continuous f4) :
    Continuous fun d => F1 k Cu Cv e e' zu zv (f1 d) (f2 d) (f3 d) (f4 d) y1 y2 y3 y4 y5 y6 := by
  unfold F1 Fall side
  cases Cu.pos <;> cases Cv.pos <;> simp only [Bool.cond_true, Bool.cond_false, F, rops] <;> fun_prop


/-! Homogeneity: the numerators at a point are the value at the affine point times the product of the denominators. -/

lemma side_hom (k : Con) (C : Cell) (d de z : ℤ) (cn H m J t I : ℝ) :
    let s := side rops k C d de z (cn * H) H (m * J) J (t * I) I
    let s' := side rops k C d de z cn 1 m 1 t 1
    s.al = H ^ 4 * J ^ 3 * I ^ 2 * s'.al ∧ s.be = H * J ^ 3 * s'.be ∧ s.D = H * J * s'.D ∧
    s.nx = H ^ 2 * J ^ 2 * s'.nx ∧ s.px = H ^ 2 * J ^ 2 * s'.px ∧ s.zn = J * s'.zn ∧ s.mu = H * J * s'.mu ∧
    s.nu = H * J * s'.nu ∧ s.G = H * J * s'.G := by
  unfold side
  cases C.pos <;> simp only [Bool.cond_true, Bool.cond_false, rops] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

set_option maxHeartbeats 1000000 in
lemma Fall_hom (k : Con) (Cu Cv : Cell) (e e' zu zv : ℤ) (phi hf mu hu mv hv t ht y1 y2 y3 y4 y5 y6 : ℝ) :
    Fall rops k Cu Cv e e' zu zv (phi * hf) hf (mu * hu) hu (mv * hv) hv (t * ht) ht y1 y2 y3 y4 y5 y6
      = hf ^ 5 * hu ^ 3 * hv ^ 3 * ht ^ 3 * F1 k Cu Cv e e' zu zv phi mu mv t y1 y2 y3 y4 y5 y6 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := side_hom k Cu e Cv.de zu phi hf mu hu t ht
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := side_hom k Cv e' Cu.de zv phi hf mv hv t ht
  unfold F1 Fall F
  simp only [a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9]
  generalize side rops k Cu e Cv.de zu phi 1 mu 1 t 1 = u
  generalize side rops k Cv e' Cu.de zv phi 1 mv 1 t 1 = v
  simp only [rops]
  ring

/-- point of the interval -/
def InI (x : ℝ) (b : Iv) : Prop := (b.l : ℝ) ≤ x * b.d ∧ x * b.d ≤ b.u

lemma param {x : ℝ} {b : Iv} (hd : 0 < b.d) (h1 : (b.l : ℝ) ≤ x * b.d) (h2 : x * b.d < b.u) :
    ∃ z : ℝ, 0 ≤ z ∧ (b.l : ℝ) + b.u * z = x * (b.d * (1 + z)) := by
  refine ⟨(x * b.d - b.l) / (b.u - x * b.d), div_nonneg (by linarith) (by linarith), ?_⟩
  have : (b.u : ℝ) - x * b.d ≠ 0 := by linarith
  field_simp; ring

set_option maxHeartbeats 2000000 in
/-- One box, half-open. -/
lemma leaf_open {W : ℕ} (hW : 0 < W) {k : Con} {Cu Cv : Cell} {e e' : ℤ} {zu zv : ℕ} {bf bu bv bt : Iv} {y1 y2 y3 y4 y5 y6 : ℕ}
    (h : leaf W (mask W 384) k Cu Cv e e' zu zv bf bu bv bt ⟨y1, y2, y3, y4, y5, y6⟩ = true)
    (df : 0 < bf.d) (du : 0 < bu.d) (dv : 0 < bv.d) (dt : 0 < bt.d) {phi mu mv t : ℝ}
    (hf : (bf.l : ℝ) ≤ phi * bf.d ∧ phi * bf.d < bf.u) (hu : (bu.l : ℝ) ≤ mu * bu.d ∧ mu * bu.d < bu.u)
    (hv : (bv.l : ℝ) ≤ mv * bv.d ∧ mv * bv.d < bv.u) (ht : (bt.l : ℝ) ≤ t * bt.d ∧ t * bt.d < bt.u) :
    0 ≤ F1 k Cu Cv e e' zu zv phi mu mv t y1 y2 y3 y4 y5 y6 := by
  obtain ⟨xf, xf0, ef⟩ := param df hf.1 hf.2
  obtain ⟨xu, xu0, eu⟩ := param du hu.1 hu.2
  obtain ⟨xv, xv0, ev⟩ := param dv hv.1 hv.2
  obtain ⟨xt, xt0, et⟩ := param dt ht.1 ht.2
  set z : ℕ → ℝ := fun i => if i = 0 then xt else if i = 1 then xf else if i = 2 then xu else if i = 3 then xv else 0 with hz
  have z0 : ∀ i, 0 ≤ z i := by intro i; simp only [hz]; split_ifs <;> first | assumption | exact le_refl _
  set S : ℕ → ℕ := fun i => W * stride degs i with hS
  let N : (b : Iv) → (j : ℕ) → j < 4 → SubR 4 S z := fun b j hj => ⟨_, _, _, _, Rep.num b j hj⟩
  let D : (b : Iv) → (j : ℕ) → j < 4 → SubR 4 S z := fun b j hj => ⟨_, _, _, _, Rep.den b j hj⟩
  let A := Fall (sops 4 S z) k Cu Cv e e' zu zv (N bf 1 (by omega)) (D bf 1 (by omega)) (N bu 2 (by omega)) (D bu 2 (by omega))
    (N bv 3 (by omega)) (D bv 3 (by omega)) (N bt 0 (by omega)) (D bt 0 (by omega)) (natS y1) (natS y2) (natS y3) (natS y4) (natS y5) (natS y6)
  have hA := A.h
  have hr : A.r = _ := Fall_r k Cu Cv e e' zu zv _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hg : A.g = _ := Fall_g k Cu Cv e e' zu zv _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hx : A.x = _ := Fall_x k Cu Cv e e' zu zv _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hb : A.b = _ := Fall_b k Cu Cv e e' zu zv _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hok : ok W (mask W (slots degs)) A.x A.b = true := by rw [hx, hb]; exact h
  have hnn := nonneg_of_ok (G := degs) hW z0 hA (fun i hi => by rw [hg]; exact Fall_deg k Cu Cv e e' zu zv i hi) hok
  rw [hr] at hnn
  have E : Fall rops k Cu Cv e e' zu zv ((bf.l : ℝ) + bf.u * xf) (bf.d * (1 + xf)) (bu.l + bu.u * xu) (bu.d * (1 + xu))
      (bv.l + bv.u * xv) (bv.d * (1 + xv)) (bt.l + bt.u * xt) (bt.d * (1 + xt)) y1 y2 y3 y4 y5 y6 ≥ 0 := hnn
  rw [ef, eu, ev, et, Fall_hom] at E
  have q1 : (0 : ℝ) < bf.d := by exact_mod_cast df
  have q2 : (0 : ℝ) < bu.d := by exact_mod_cast du
  have q3 : (0 : ℝ) < bv.d := by exact_mod_cast dv
  have q4 : (0 : ℝ) < bt.d := by exact_mod_cast dt
  exact nonneg_of_mul_nonneg_right E (by positivity)

/-- One closed box. -/
lemma leaf_closed {W : ℕ} (hW : 0 < W) {k : Con} {Cu Cv : Cell} {e e' : ℤ} {zu zv : ℕ} {bf bu bv bt : Iv} {y1 y2 y3 y4 y5 y6 : ℕ}
    (h : leaf W (mask W 384) k Cu Cv e e' zu zv bf bu bv bt ⟨y1, y2, y3, y4, y5, y6⟩ = true)
    (df : 0 < bf.d) (du : 0 < bu.d) (dv : 0 < bv.d) (dt : 0 < bt.d)
    (lf : bf.l < bf.u) (lu : bu.l < bu.u) (lv : bv.l < bv.u) (lt : bt.l < bt.u) {phi mu mv t : ℝ}
    (hf : InI phi bf) (hu : InI mu bu) (hv : InI mv bv) (ht : InI t bt) :
    0 ≤ F1 k Cu Cv e e' zu zv phi mu mv t y1 y2 y3 y4 y5 y6 := by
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
  have hc := F1_cont k Cu Cv e e' zu zv y1 y2 y3 y4 y5 y6 (gc bf phi) (gc bu mu) (gc bv mv) (gc bt t)
  have h0 : F1 k Cu Cv e e' zu zv (g bf phi 0) (g bu mu 0) (g bv mv 0) (g bt t 0) y1 y2 y3 y4 y5 y6
      = F1 k Cu Cv e e' zu zv phi mu mv t y1 y2 y3 y4 y5 y6 := by simp [g]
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

/-- the same box for all pairs of end degrees -/
lemma leaves_sound {W : ℕ} (hW : 0 < W) {k : Con} {Cu Cv : Cell} {zu zv : ℕ} {bf bu bv bt : Iv}
    (df : 0 < bf.d) (du : 0 < bu.d) (dv : 0 < bv.d) (dt : 0 < bt.d)
    (lf : bf.l < bf.u) (lu : bu.l < bu.u) (lv : bv.l < bv.u) (lt : bt.l < bt.u) {phi mu mv t : ℝ}
    (hf : InI phi bf) (hu : InI mu bu) (hv : InI mv bv) (ht : InI t bt) : ∀ (es : List (ℕ × ℕ)) (ys : List Ys),
    leaves W (mask W 384) k Cu Cv zu zv bf bu bv bt es ys = true → ∀ q ∈ es,
    ∃ y1 y2 y3 y4 y5 y6 : ℝ, 0 ≤ y1 ∧ 0 ≤ y2 ∧ 0 ≤ y3 ∧ 0 ≤ y4 ∧ 0 ≤ y5 ∧ 0 ≤ y6 ∧
      0 ≤ F1 k Cu Cv (Int.ofNat q.1) (Int.ofNat q.2) (Int.ofNat zu) (Int.ofNat zv) phi mu mv t y1 y2 y3 y4 y5 y6
  | [], _, _, q, hq => by simp at hq
  | _ :: _, [], h, _, _ => by simp [leaves] at h
  | e :: es, y :: ys, h, q, hq => by
    have h := (Bool.and_eq_true_iff (x := leaf W (mask W 384) k Cu Cv (Int.ofNat e.1) (Int.ofNat e.2) zu zv bf bu bv bt y) (y := leaves W (mask W 384) k Cu Cv zu zv bf bu bv bt es ys)).1 h
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨y.y1, y.y2, y.y3, y.y4, y.y5, y.y6, Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _,
        leaf_closed hW h.1 df du dv dt lf lu lv lt hf hu hv ht⟩
    · exact leaves_sound hW df du dv dt lf lu lv lt hf hu hv ht es ys h.2 q hq

/-- **An accepted tree proves the inequality on the whole box**: for every point there is one pair of numbers `z` that works for all pairs of end degrees. -/
theorem chk_sound {W : ℕ} (hW : 0 < W) {k : Con} {Cu Cv : Cell} {es : List (ℕ × ℕ)} (T : Tree) : ∀ {bf bu bv bt : Iv},
    chk W (mask W 384) k Cu Cv es T bf bu bv bt = true →
    0 < bf.d ∧ bf.l < bf.u → 0 < bu.d ∧ bu.l < bu.u → 0 < bv.d ∧ bv.l < bv.u → 0 < bt.d ∧ bt.l < bt.u →
    ∀ {phi mu mv t : ℝ}, InI phi bf → InI mu bu → InI mv bv → InI t bt →
    ∃ zu zv : ℕ, ∀ q ∈ es, ∃ y1 y2 y3 y4 y5 y6 : ℝ, 0 ≤ y1 ∧ 0 ≤ y2 ∧ 0 ≤ y3 ∧ 0 ≤ y4 ∧ 0 ≤ y5 ∧ 0 ≤ y6 ∧
      0 ≤ F1 k Cu Cv (Int.ofNat q.1) (Int.ofNat q.2) (Int.ofNat zu) (Int.ofNat zv) phi mu mv t y1 y2 y3 y4 y5 y6 := by
  induction T with
  | L zu zv ys =>
    intro bf bu bv bt h df du dv dt phi mu mv t hf hu hv ht
    exact ⟨zu, zv, leaves_sound hW df.1 du.1 dv.1 dt.1 df.2 du.2 dv.2 dt.2 hf hu hv ht es ys h⟩
  | S i a b iha ihb =>
    intro bf bu bv bt h df du dv dt phi mu mv t hf hu hv ht
    rcases i with _ | _ | _ | i
    · have h := (Bool.and_eq_true_iff (x := chk W (mask W 384) k Cu Cv es a (lo bf) bu bv bt)
        (y := chk W (mask W 384) k Cu Cv es b (hi bf) bu bv bt)).1 h
      rcases split_box hf with hf | hf
      · exact iha h.1 (lo_ok df.1 df.2) du dv dt hf hu hv ht
      · exact ihb h.2 (hi_ok df.1 df.2) du dv dt hf hu hv ht
    · have h := (Bool.and_eq_true_iff (x := chk W (mask W 384) k Cu Cv es a bf (lo bu) bv bt)
        (y := chk W (mask W 384) k Cu Cv es b bf (hi bu) bv bt)).1 h
      rcases split_box hu with hu | hu
      · exact iha h.1 df (lo_ok du.1 du.2) dv dt hf hu hv ht
      · exact ihb h.2 df (hi_ok du.1 du.2) dv dt hf hu hv ht
    · have h := (Bool.and_eq_true_iff (x := chk W (mask W 384) k Cu Cv es a bf bu (lo bv) bt)
        (y := chk W (mask W 384) k Cu Cv es b bf bu (hi bv) bt)).1 h
      rcases split_box hv with hv | hv
      · exact iha h.1 df du (lo_ok dv.1 dv.2) dt hf hu hv ht
      · exact ihb h.2 df du (hi_ok dv.1 dv.2) dt hf hu hv ht
    · have h := (Bool.and_eq_true_iff (x := chk W (mask W 384) k Cu Cv es a bf bu bv (lo bt))
        (y := chk W (mask W 384) k Cu Cv es b bf bu bv (hi bt))).1 h
      rcases split_box ht with ht | ht
      · exact iha h.1 df du dv (lo_ok dt.1 dt.2) hf hu hv ht
      · exact ihb h.2 df du dv (hi_ok dt.1 dt.2) hf hu hv ht

end El
#print axioms El.chk_sound
