/- LE ≥ (28/19) τ: Lemma K2, ranges, choice of cells, the sum at a vertex. -/
import Edge3EI
import Univ1

open Finset Matrix
open LapEnergy

namespace Edge3

/-! ### Lemma K2 -/

lemma pen_ell {p y : ℝ} (hp : -(6 / 5) ≤ p) (hy : 0 ≤ y) (hy' : y ≤ 1 / 7) :
    (p ≤ 0 ∧ 0 ≤ pen p * (1 + p * y - y)) ∨ (0 ≤ p ∧ p ≤ 25 / 24 ∧ 3 / 25 * p ≤ pen p * (1 + p * y - y)) ∨
      (25 / 24 ≤ p ∧ 1 / 8 ≤ pen p * (1 + p * y - y)) := by
  rcases le_total p 0 with h0 | h0
  · left; rw [pen_neg h0]; exact ⟨h0, by simp⟩
  rcases le_total p 1 with h1 | h1
  · right; left
    refine ⟨h0, by linarith, ?_⟩
    have e : (6 + p) / 7 ≤ 1 + p * y - y := by nlinarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left e (pen_nonneg p))
    unfold pen
    split_ifs <;> nlinarith
  · have e : 1 ≤ 1 + p * y - y := by nlinarith
    have k : pen p ≤ pen p * (1 + p * y - y) := by nlinarith [pen_nonneg p]
    have b : 1 / 8 ≤ pen p := by unfold pen; split_ifs <;> linarith
    rcases le_total p (25 / 24) with h2 | h2
    · right; left; exact ⟨h0, h2, by linarith⟩
    · right; right; exact ⟨h2, by linarith⟩

/-- (S) for K_2 (6.2); `Φ` is the trace of the positive part, for which three lower bounds are enough. -/
lemma lemmaK2 {p q y Φ : ℝ} (hp : -(6 / 5) ≤ p) (hq : -(6 / 5) ≤ q) (hp' : p ≤ 833 / 250) (hq' : q ≤ 833 / 250)
    (hy : 0 ≤ y) (hy' : y ≤ 1 / 7)
    (h1 : p + q ≤ Φ) (h2 : (p + q + 2) / 2 ≤ Φ) (h3 : (p + q + 8 / 17 * (p - q) + 30 / 17) / 2 ≤ Φ)
    (h4 : (p + q - 8 / 17 * (p - q) + 30 / 17) / 2 ≤ Φ) :
    14 / 19 + 14 / 19 * (1 - y) * (p + q)
      - (1 - 7 * y) * (pen p * (1 + p * y - y) + pen q * (1 + q * y - y)) ≤ Φ := by
  set A := pen p * (1 + p * y - y)
  set B := pen q * (1 + q * y - y)
  have k0 : 14 / 19 + 14 / 19 * (p + q) - (A + B) ≤ Φ := by
    rcases pen_ell hp hy hy' with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2⟩ <;>
      rcases pen_ell hq hy hy' with ⟨b1, b2⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2⟩ <;> linarith
  have k1 : 14 / 19 + 12 / 19 * (p + q) ≤ Φ := by linarith
  have e : 14 / 19 + 14 / 19 * (1 - y) * (p + q) - (1 - 7 * y) * (A + B)
      = (1 - 7 * y) * (14 / 19 + 14 / 19 * (p + q) - (A + B)) + 7 * y * (14 / 19 + 12 / 19 * (p + q)) := by ring
  rw [e]
  have := mul_le_mul_of_nonneg_left k0 (show 0 ≤ 1 - 7 * y by linarith)
  have := mul_le_mul_of_nonneg_left k1 (show 0 ≤ 7 * y by linarith)
  linarith

/-! ### Ranges (end of section 3) -/

lemma ranges {μ ν p y θ : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hp : μ - ν = p) (hy : 0 ≤ y) (hy' : y ≤ 1 / 7) (hθ : θ ≤ 1 + p * y)
    (hg : μ - 14 / 19 * (1 - y) * p + (1 - 7 * y) * (1 + p * y - θ) * pen p ≤ 14 / 19 + (1 - 7 * y) * θ * (7 / 50)) :
    -(119 / 100) ≤ p ∧ p ≤ 833 / 250 ∧ (0 ≤ p → ν ≤ 833 / 950 - 5 / 19 * p) ∧ (p ≤ 0 → μ ≤ 833 / 950 + 14 / 19 * p) := by
  have hs : 0 ≤ 1 - 7 * y := by linarith
  have k1 := mul_nonneg (mul_nonneg hs (sub_nonneg.2 hθ)) (pen_nonneg p)
  have k2 := mul_le_mul_of_nonneg_left hθ hs
  have hG : μ - 14 / 19 * (1 - y) * p ≤ 14 / 19 + (1 - 7 * y) * (1 + p * y) * (7 / 50) := by linarith
  have pos : 0 ≤ p → ν ≤ 833 / 950 - 5 / 19 * p := by
    intro h
    have e1 := mul_nonneg h hy
    have e2 := mul_nonneg e1 hy
    nlinarith
  have neg : p ≤ 0 → -(119 / 100) ≤ p := by
    intro h
    have e1 : 0 ≤ (1 - 7 * y) * (-p * y) := mul_nonneg hs (mul_nonneg (by linarith) hy)
    have e2 : 14 / 19 * (1 - y) * (-p) ≤ 14 / 19 * (1 - y) * (119 / 100) := by nlinarith
    have : 0 < 14 / 19 * (1 - y) := by linarith
    linarith [le_of_mul_le_mul_left e2 this]
  refine ⟨?_, ?_, pos, ?_⟩
  · rcases le_total p 0 with h | h
    · exact neg h
    · linarith
  · rcases le_total p 0 with h | h
    · linarith
    · linarith [pos h]
  · intro h
    have h0 := neg h
    have e1 : 0 ≤ (1 - 7 * y) * (-p * y) := mul_nonneg hs (mul_nonneg (by linarith) hy)
    nlinarith [mul_nonneg hy (show 0 ≤ p + 119 / 100 by linarith)]

/-! ### Static conditions on the 36 cells -/

def nn (C : Cell) (a b c : ℤ) : Bool :=
  [C.pl, C.ph].all fun p => [0, C.mh].all fun m => decide (0 ≤ a * (C.pd * C.md) + b * (p * C.md) + c * (m * C.pd))

def cellOK3 (C : Cell) : Bool :=
  decide (C.cl ≤ 2) && decide (0 < C.md ∧ 0 < C.mh ∧ 0 < C.pd ∧ C.pl < C.ph) && decide (0 ≤ C.k ∧ C.k ≤ 200) &&
  nn C C.z0 C.z1 C.z2 &&
  (bif C.pos then
    decide (833 * (C.pd * C.md) - 250 * (C.pl * C.md) ≤ 950 * (C.mh * C.pd)) &&
    (decide (0 ≤ C.pl ∧ 2 * C.ph ≤ C.pd ∧ C.b0 = 0 ∧ C.b1 = 32) || decide ((C.pd : ℤ) ≤ 2 * C.pl ∧ C.ph ≤ C.pd ∧ C.b0 = 7 ∧ C.b1 = 18) ||
      decide ((C.pd : ℤ) ≤ C.pl ∧ 2 * C.ph ≤ 3 * C.pd ∧ C.b0 = 19 ∧ C.b1 = 6) || decide (3 * (C.pd : ℤ) ≤ 2 * C.pl ∧ C.b0 = 28 ∧ C.b1 = 0))
  else decide (833 * (C.pd * C.md) + 700 * (C.ph * C.md) ≤ 950 * (C.mh * C.pd)) && decide (C.ph ≤ 0 ∧ C.b0 = 0 ∧ C.b1 = 0)) &&
  (bif C.hand then decide (C.pos = false ∧ C.k = 200 ∧ C.z0 = 0 ∧ C.z1 = 0 ∧ C.z2 = 0 ∧ C.w = 0) else true)

lemma cells_ok : cells.all cellOK3 = true := by decide +kernel

def covP (cl : ℕ) : ℚ → List Cell → ℚ
  | cur, [] => cur
  | cur, c :: l => if c.cl = cl ∧ (c.pl : ℚ) / c.pd ≤ cur then covP cl (max cur ((c.ph : ℚ) / c.pd)) l else covP cl cur l

lemma covP_all : ∀ cl ∈ [0, 1, 2], (833 / 250 : ℚ) ≤ covP cl (-6 / 5) cells := by decide +kernel

lemma covP_sound (cl : ℕ) (x : ℝ) : ∀ (l : List Cell) (cur : ℚ), x ≤ (covP cl cur l : ℚ) →
    x ≤ cur ∨ ∃ c ∈ l, c.cl = cl ∧ (((c.pl : ℚ) / c.pd : ℚ) : ℝ) ≤ x ∧ x ≤ (((c.ph : ℚ) / c.pd : ℚ) : ℝ)
  | [], cur, h => Or.inl h
  | c :: l, cur, h => by
    rw [covP] at h
    split_ifs at h with hc
    · rcases covP_sound cl x l _ h with h' | ⟨c', hc', h'⟩
      · by_cases hx : x ≤ cur
        · exact Or.inl hx
        · refine Or.inr ⟨c, by simp, hc.1, ?_, ?_⟩
          · have : (((c.pl : ℚ) / c.pd : ℚ) : ℝ) ≤ cur := by exact_mod_cast hc.2
            linarith
          · rw [Rat.cast_max] at h'
            exact (le_max_iff.1 h').resolve_left hx
      · exact Or.inr ⟨c', by simp [hc'], h'⟩
    · rcases covP_sound cl x l _ h with h' | ⟨c', hc', h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨c', by simp [hc'], h'⟩

/-- everything that is needed about the cell chosen for a vertex -/
structure CellFor (C : Cell) (cl : ℕ) (μ ν p m : ℝ) : Prop where
  mem : C ∈ cells
  cl_eq : C.cl = cl
  hp : (C.pl : ℝ) ≤ p * C.pd ∧ p * C.pd ≤ C.ph
  hm : 0 ≤ m ∧ m * C.md ≤ C.mh
  mu : μ = muR C p m
  nu : ν = nuR C p m
  D : max μ ν = DR C p m
  B : pen p = BR C p
  ka : 0 ≤ kaR C ∧ kaR C ≤ 1
  ze : 0 ≤ zeR C p m
  hand : C.hand = true → p ≤ 0 ∧ C.pos = false ∧ kaR C = 1 ∧ zeR C p m = 0 ∧ wR C = 0
  cl2 : C.cl ≤ 2
  st : 0 < C.md ∧ 0 < C.mh ∧ 0 < C.pd ∧ C.pl < C.ph

lemma nn_sound {C : Cell} {a b c : ℤ} (h : nn C a b c = true) (hpd : 0 < C.pd) (hmd : 0 < C.md) {p m : ℝ}
    (hp : (C.pl : ℝ) ≤ p * C.pd ∧ p * C.pd ≤ C.ph) (hm : 0 ≤ m ∧ m * C.md ≤ C.mh) : 0 ≤ (a : ℝ) + b * p + c * m := by
  simp only [nn, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have pd : (0 : ℝ) < C.pd := by exact_mod_cast hpd
  have md : (0 : ℝ) < C.md := by exact_mod_cast hmd
  have h1 := (Int.cast_le (R := ℝ)).2 h1
  have h2 := (Int.cast_le (R := ℝ)).2 h2
  have h3 := (Int.cast_le (R := ℝ)).2 h3
  have h4 := (Int.cast_le (R := ℝ)).2 h4
  push_cast at h1 h2 h3 h4
  -- affine in p, then in m
  have aff : ∀ {α β l u x : ℝ}, l ≤ x → x ≤ u → 0 ≤ α + β * l → 0 ≤ α + β * u → 0 ≤ α + β * x := by
    intro α β l u x h1 h2 a b
    rcases le_total 0 β with h | h
    · nlinarith [mul_le_mul_of_nonneg_left h1 h]
    · nlinarith [mul_le_mul_of_nonpos_left h2 h]
  have s0 : 0 ≤ a * ((C.pd : ℝ) * C.md) + (b * C.md) * (p * C.pd) := aff hp.1 hp.2 (by linarith) (by linarith)
  have s1 : 0 ≤ (a * ((C.pd : ℝ) * C.md) + c * (C.mh * C.pd)) + (b * C.md) * (p * C.pd) := aff hp.1 hp.2 (by linarith) (by linarith)
  have s2 : 0 ≤ (a * ((C.pd : ℝ) * C.md) + (b * C.md) * (p * C.pd)) + (c * C.pd) * (m * C.md) :=
    aff (l := 0) (u := C.mh) (mul_nonneg hm.1 md.le) hm.2 (by linarith) (by linarith)
  refine nonneg_of_mul_nonneg_left (b := (C.pd : ℝ) * C.md) ?_ (by positivity)
  linarith

lemma exists_cell {cl : ℕ} (hcl : cl ≤ 2) {μ ν p : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hp : μ - ν = p) (r1 : -(119 / 100) ≤ p)
    (r2 : p ≤ 833 / 250) (r3 : 0 ≤ p → ν ≤ 833 / 950 - 5 / 19 * p) (r4 : p ≤ 0 → μ ≤ 833 / 950 + 14 / 19 * p) :
    ∃ (C : Cell) (m : ℝ), CellFor C cl μ ν p m := by
  have hc := covP_all cl (by interval_cases cl <;> simp)
  have hc : (833 / 250 : ℝ) ≤ (covP cl (-6 / 5) cells : ℚ) := le_trans (by norm_num) ((Rat.cast_le (K := ℝ)).2 hc)
  rcases covP_sound cl p cells (-6 / 5) (r2.trans hc) with h | ⟨C, hC, ccl, c1, c2⟩
  · exfalso; push_cast at h; linarith
  have ok := List.all_eq_true.1 cells_ok C hC
  simp only [cellOK3, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩ := ok
  have pd : (0 : ℝ) < C.pd := by exact_mod_cast o2.2.2.1
  have md : (0 : ℝ) < C.md := by exact_mod_cast o2.1
  push_cast at c1 c2
  have c1 := (div_le_iff₀ pd).1 c1
  have c2 := (le_div_iff₀ pd).1 c2
  have ka : 0 ≤ kaR C ∧ kaR C ≤ 1 := by
    have a : (0 : ℝ) ≤ C.k := by exact_mod_cast o3.1
    have b : (C.k : ℝ) ≤ 200 := by exact_mod_cast o3.2
    unfold kaR; constructor <;> linarith
  cases hpos : C.pos with
  | true =>
    simp only [hpos, Bool.cond_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at o5
    obtain ⟨m1, bb⟩ := o5
    have m1 := (Int.cast_le (R := ℝ)).2 m1
    push_cast at m1
    have p0 : 0 ≤ p := by
      have : (0 : ℤ) ≤ C.pl := by omega
      have : (0 : ℝ) ≤ C.pl := by exact_mod_cast this
      exact nonneg_of_mul_nonneg_left (this.trans c1) pd
    have hm : ν * C.md ≤ C.mh := by
      have k := mul_le_mul_of_nonneg_right (r3 p0) (mul_pos md pd).le
      have k2 := mul_le_mul_of_nonneg_right c1 md.le
      refine le_of_mul_le_mul_right (a := (C.pd : ℝ)) ?_ pd
      linarith
    have ze : 0 ≤ zeR C p ν := by
      unfold zeR; exact div_nonneg (nn_sound o4 o2.2.2.1 o2.1 ⟨c1, c2⟩ ⟨hν, hm⟩) (by norm_num)
    refine ⟨C, ν, ⟨hC, ccl, ⟨c1, c2⟩, ⟨hν, hm⟩, ?_, ?_, ?_, ?_, ka, ze, ?_, o1, o2⟩⟩
    · unfold muR; rw [hpos, if_pos rfl]; linarith
    · unfold nuR; rw [hpos, if_pos rfl]
    · unfold DR; rw [hpos, if_pos rfl, max_eq_left (by linarith)]; linarith
    · have cast : ∀ {a b : ℤ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
      have le_of : ∀ {k : ℝ}, p * C.pd ≤ k * C.pd → p ≤ k := fun h => le_of_mul_le_mul_right h pd
      have ge_of : ∀ {k : ℝ}, k * C.pd ≤ p * C.pd → k ≤ p := fun h => le_of_mul_le_mul_right h pd
      rcases bb with ((⟨q1, q2, q3, q4⟩ | ⟨q1, q2, q3, q4⟩) | ⟨q1, q2, q3, q4⟩) | ⟨q1, q3, q4⟩
      · have q2 := cast q2; push_cast at q2
        have l := le_of (k := 1 / 2) (by linarith)
        unfold BR pen; rw [q3, q4]; push_cast; split_ifs <;> linarith
      · have q1 := cast q1; have q2 := cast q2; push_cast at q1 q2
        have l := le_of (k := 1) (by linarith)
        have g := ge_of (k := 1 / 2) (by linarith)
        unfold BR pen; rw [q3, q4]; push_cast; split_ifs <;> linarith
      · have q1 := cast q1; have q2 := cast q2; push_cast at q1 q2
        have l := le_of (k := 3 / 2) (by linarith)
        have g := ge_of (k := 1) (by linarith)
        unfold BR pen; rw [q3, q4]; push_cast; split_ifs <;> linarith
      · have q1 := cast q1; push_cast at q1
        have g := ge_of (k := 3 / 2) (by linarith)
        unfold BR pen; rw [q3, q4]; push_cast; split_ifs <;> linarith
    · intro hh
      rw [hh] at o6
      simp [hpos] at o6
  | false =>
    simp only [hpos, Bool.cond_false, Bool.and_eq_true, decide_eq_true_eq] at o5
    obtain ⟨m1, b1, b2, b3⟩ := o5
    have m1 := (Int.cast_le (R := ℝ)).2 m1
    push_cast at m1
    have p0 : p ≤ 0 := by
      have : (C.ph : ℝ) ≤ 0 := by exact_mod_cast b1
      exact nonpos_of_mul_nonpos_left (c2.trans this) pd
    have hm : μ * C.md ≤ C.mh := by
      have k := mul_le_mul_of_nonneg_right (r4 p0) (mul_pos md pd).le
      have k2 := mul_le_mul_of_nonneg_right c2 md.le
      refine le_of_mul_le_mul_right (a := (C.pd : ℝ)) ?_ pd
      linarith
    have ze : 0 ≤ zeR C p μ := by
      unfold zeR; exact div_nonneg (nn_sound o4 o2.2.2.1 o2.1 ⟨c1, c2⟩ ⟨hμ, hm⟩) (by norm_num)
    refine ⟨C, μ, ⟨hC, ccl, ⟨c1, c2⟩, ⟨hμ, hm⟩, ?_, ?_, ?_, ?_, ka, ze, ?_, o1, o2⟩⟩
    · unfold muR; rw [hpos]; simp
    · unfold nuR; rw [hpos]; simp; linarith
    · unfold DR; rw [hpos, max_eq_right (by linarith)]; simp; linarith
    · rw [pen_neg p0]; unfold BR; rw [b2, b3]; simp
    · intro hh
      rw [hh] at o6
      simp only [Bool.cond_true, decide_eq_true_eq] at o6
      obtain ⟨-, w1, w2, w3, w4, w5⟩ := o6
      refine ⟨p0, hpos, ?_, ?_, ?_⟩
      · unfold kaR; rw [w1]; norm_num
      · unfold zeR; rw [w2, w3, w4]; simp
      · unfold wR; rw [w5]; simp

/-! ### The sum at a vertex -/

section Vertex
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {p : V → ℝ}
  {M N : Matrix V V ℝ}

/-- (K) and (Y2+) at the vertex `u`, with multipliers. -/
lemma vertex_sum3 (h : Pair G p M N) (u : V) (hd : 0 < G.degree u) {y : ℝ} {C : Cell} {m : ℝ} {cl : ℕ}
    (hC : CellFor C cl (M u u) (N u u) (p u) m) (z : V → ℝ) (hz : ∀ v, 0 ≤ z v) :
    ∑ v ∈ G.neighborFinset u, (eR C y (p u) m (1 / G.degree u) (G.degree u * y) (-M u v) (z v) (N v v) (p v) (pen (p v))
      + wR C ^ 2 * (M u u * p u * (M u u + N u u) / G.degree u + N u u * ((-M u v) * (1 + M u v))))
    ≤ (G.degree u + 1) * gR C y (p u) m (G.degree u * y) - 14 / 19 * G.degree u
      + (∑ w ∈ far G u, M u w ^ 2) / max (M u u) (N u u)
      - (1 - 7 * y) * y * ((G.degree u - 1) * ∑ v ∈ G.neighborFinset u, pen (p v)) := by
  have hY := h.Y2 u hd z hz
  have hrow := h.row u
  set d : ℝ := (G.degree u : ℝ) with hdd
  have d0 : 0 < d := by rw [hdd]; exact_mod_cast hd
  obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj u).1 hd
  have D0 := h.D_pos hw
  have hprod : M u u * N u u = max (M u u) (N u u) * m := by
    rw [hC.D, hC.mu, hC.nu]; unfold muR nuR DR; split_ifs <;> ring
  rw [hC.D] at D0 hprod ⊢
  set D := DR C (p u) m
  set ξ := ∑ w ∈ far G u, M u w ^ 2
  have ξ0 : 0 ≤ ξ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set g := gR C y (p u) m (d * y)
  have key : ∀ v ∈ G.neighborFinset u, eR C y (p u) m (1 / d) (d * y) (-M u v) (z v) (N v v) (p v) (pen (p v))
      + wR C ^ 2 * (M u u * p u * (M u u + N u u) / d + N u u * ((-M u v) * (1 + M u v)))
      = ((1 + 1 / d) * g - 14 / 19 - kaR C * (m * (1 / d))) + kaR C / D * ((-M u v) * (1 + M u v))
        + zeR C (p u) m * (2 * z v * (-M u v) - z v ^ 2 * (N v v + p v * (1 / d)) - M u u)
        - (1 - 7 * y) * (d * y - y) * pen (p v) := by
    intro v _
    unfold eR
    rw [← hC.mu, ← hC.nu]
    simp only [g, D]; ring
  rw [Finset.sum_congr rfl key]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    SimpleGraph.card_neighborFinset_eq_degree, ← hdd] at hY ⊢
  rw [hrow, hprod]
  have k1 := mul_nonpos_of_nonneg_of_nonpos hC.ze hY
  have k2 : kaR C / D * (D * m + ξ) = kaR C * m + kaR C * (ξ / D) := by field_simp
  have k3 : kaR C * (ξ / D) ≤ 1 * (ξ / D) := mul_le_mul_of_nonneg_right hC.ka.2 (div_nonneg ξ0 D0.le)
  have e1 : (1 + 1 / d) * (d * g) = (d + 1) * g := by field_simp
  have e2 : kaR C * (m * (d * (1 / d))) = kaR C * m := by field_simp
  have e3 : d * ((1 + 1 / d) * g) = (d + 1) * g := by field_simp
  have e4 : d * (kaR C * (m * (1 / d))) = kaR C * m := by field_simp
  rw [k2]
  ring_nf at e1 e2 e3 e4 k1 k3 ⊢
  linarith
end Vertex
end Edge3
