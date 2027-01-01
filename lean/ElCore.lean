/- Elementary proof: the static conditions over the reals, the covering of the states, and the edge inequality (EI). -/
import ElReal
import ElStatic

open Finset
open Kron

namespace El

variable {s : Par} {c : ℝ}

/-- `c` lies in the slice of the certificate -/
def InS (s : Par) (c : ℝ) : Prop := (s.cl : ℝ) ≤ c * s.cD ∧ c * s.cD ≤ s.ch

/-- the constants: `a`, `b`, the largest penalty, the penalty of `j`, and `h(j - c)` with `G = m + h(p)` -/
noncomputable def Par.a (s : Par) : ℝ := (s.k.A : ℝ) / s.k.Q
noncomputable def Par.b (s : Par) : ℝ := (s.k.B : ℝ) / s.k.Q
noncomputable def Par.Dm (s : Par) : ℝ := (s.Db : ℝ) / s.k.Q
noncomputable def Par.De (s : Par) (j : ℕ) : ℝ := (s.de j : ℝ) / s.k.Q
noncomputable def Par.h (s : Par) (c : ℝ) (j : ℕ) : ℝ := if s.n < j then (1 - s.b) * (j - c) else s.b * (c - j)

lemma cov_sound (j d : ℕ) (x : ℝ) (hx0 : 0 ≤ x) : ∀ (l : List Cell) (cur : ℤ), x ≤ (cov j d cur l : ℤ) →
    x ≤ cur ∨ ∃ C ∈ l, C.j = j ∧ C.d1 ≤ d ∧ d ≤ C.d2 ∧ (C.m0 : ℝ) ≤ x ∧ x ≤ C.m1
  | [], cur, h => Or.inl h
  | C :: l, cur, h => by
    rw [cov] at h
    split_ifs at h with hc
    · rcases cov_sound j d x hx0 l _ h with h' | ⟨c', hc', h'⟩
      · by_cases hx : x ≤ cur
        · exact Or.inl hx
        · refine Or.inr ⟨C, by simp, hc.1, hc.2.1, hc.2.2.1, ?_, ?_⟩
          · rcases hc.2.2.2 with h0 | h0
            · have : (C.m0 : ℝ) ≤ 0 := by exact_mod_cast h0
              linarith
            · have : (C.m0 : ℝ) ≤ cur := by exact_mod_cast h0
              linarith
          · push_cast at h'
            rcases le_max_iff.1 h' with h' | h'
            · exact absurd h' hx
            · exact h'
      · exact Or.inr ⟨c', by simp [hc'], h'⟩
    · rcases cov_sound j d x hx0 l _ h with h' | ⟨c', hc', h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨c', by simp [hc'], h'⟩

/-- an affine function that is nonnegative at both ends of the slice -/
lemma aff (hc : InS s c) (hD : (0 : ℝ) < s.cD) (al be : ℝ) (h1 : 0 ≤ al * s.cD + be * s.cl) (h2 : 0 ≤ al * s.cD + be * s.ch) : 0 ≤ al + be * c := by
  refine nonneg_of_mul_nonneg_left (b := (s.cD : ℝ)) ?_ hD
  rcases le_total 0 be with h | h
  · linarith [mul_le_mul_of_nonneg_left hc.1 h]
  · linarith [mul_le_mul_of_nonpos_left hc.2 h]

lemma hh_eq (hQ : (s.k.Q : ℝ) ≠ 0) (j : ℕ) (e : ℤ) : ((hh s j e : ℤ) : ℝ) =
    s.k.Q * (if s.n < j then (1 - s.b) * (j * s.cD - e) else s.b * (e - j * s.cD)) := by
  have hB : (s.k.B : ℝ) = s.k.Q * s.b := by unfold Par.b; field_simp
  unfold hh
  split_ifs <;> push_cast <;> rw [hB] <;> ring

/-- what the static check says -/
structure SC (s : Par) (c : ℝ) : Prop where
  cD0 : 0 < s.cD
  U0 : 0 < s.U
  W0 : 0 < s.W
  Q0 : (0 : ℝ) < s.k.Q
  a45 : s.a = 4 / 5
  b0 : 0 < s.b
  b1 : s.b < 1
  Dm0 : 0 ≤ s.Dm
  Dmb : s.Dm ≤ 1 - s.b
  lt : s.cl < s.ch
  nc : (s.n : ℝ) ≤ c
  cn : c ≤ s.n + 1
  De0 : ∀ j, 0 ≤ s.De j
  DeD : ∀ j, s.De j ≤ s.Dm
  th0 : ∀ x ∈ s.k.th, 0 ≤ x
  thl : s.k.th.length ≤ 8
  out : ∀ j : ℕ, j < s.j0 ∨ s.j0 + s.del.length ≤ j → s.a + j * s.Dm ≤ s.h c j
  rng : ∀ j : ℕ, j < s.j0 + s.del.length → (s.a + j * s.Dm) ^ 2 ≤ 8 * s.b * (1 - s.b)
  cells : ∀ C ∈ s.cells, cellOK s C = true
  cover : ∀ (j d : ℕ) (m : ℝ), s.j0 ≤ j → j < s.j0 + s.del.length → 1 ≤ d → d ≤ j → 0 ≤ m → m + s.h c j ≤ s.a + d * s.Dm - (j - d) * s.De j →
    ∃ C ∈ s.cells, C.j = j ∧ C.d1 ≤ d ∧ d ≤ C.d2 ∧ (C.m0 : ℝ) ≤ m * s.U ∧ m * s.U ≤ C.m1

set_option maxHeartbeats 1000000 in
lemma sc_of_static (h : static s = true) (hc : InS s c) : SC s c := by
  simp only [static, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, h10, h11, h12⟩, h13, h14, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩ := h
  have D0 : (0 : ℝ) < s.cD := by exact_mod_cast h1
  have U0 : (0 : ℝ) < s.U := by exact_mod_cast h2
  have Q0 : (0 : ℝ) < s.k.Q := by exact_mod_cast h4
  have hB : (s.k.B : ℝ) = s.k.Q * s.b := by unfold Par.b; field_simp
  have hA : (s.k.A : ℝ) = s.k.Q * s.a := by unfold Par.a; field_simp
  have hDm : (s.Db : ℝ) = s.k.Q * s.Dm := by unfold Par.Dm; field_simp
  have hDe : ∀ j, (s.de j : ℝ) = s.k.Q * s.De j := fun j => by unfold Par.De; field_simp
  have hq := hh_eq (s := s) Q0.ne'
  have canc : ∀ {x y : ℝ}, s.k.Q * x ≤ s.k.Q * y → x ≤ y := fun h => le_of_mul_le_mul_left h Q0
  have r5 : (0 : ℝ) < s.k.B := by exact_mod_cast h5
  have r6 : (s.k.B : ℝ) < s.k.Q := by exact_mod_cast h6
  have r7 : (5 : ℝ) * s.k.A = 4 * s.k.Q := by exact_mod_cast h7
  have r8 : (0 : ℝ) ≤ s.Db := by exact_mod_cast h8
  have r9 : (s.Db : ℝ) ≤ s.k.Q - s.k.B := by exact_mod_cast h9
  have r11 : (s.n * s.cD : ℝ) ≤ s.cl := by exact_mod_cast h11
  have r12 : (s.ch : ℝ) ≤ (s.n + 1) * s.cD := by exact_mod_cast h12
  have nc : (s.n : ℝ) ≤ c := le_of_mul_le_mul_right (r11.trans hc.1) D0
  have cn : c ≤ s.n + 1 := le_of_mul_le_mul_right (hc.2.trans r12) D0
  have b0 : 0 < s.b := div_pos r5 Q0
  have b1 : s.b < 1 := (div_lt_one Q0).2 r6
  have Dm0 : 0 ≤ s.Dm := div_nonneg r8 Q0.le
  have Dmb : s.Dm ≤ 1 - s.b := by rw [hDm, hB] at r9; exact canc (by linarith)
  have deb : ∀ j, 0 ≤ s.de j ∧ s.de j ≤ s.Db := by
    intro j
    unfold Par.de
    split_ifs
    · exact ⟨le_refl _, h8⟩
    · rcases lt_or_ge (j - s.j0) s.del.length with hl | hl
      · rw [List.getD_eq_getElem _ _ hl]
        exact of_decide_eq_true (List.all_eq_true.1 h16 _ (List.getElem_mem hl))
      · rw [List.getD_eq_default _ _ hl]; exact ⟨le_refl _, h8⟩
  refine ⟨h1, h2, h3, Q0, ?_, b0, b1, Dm0, Dmb, h10, nc, cn, fun j => div_nonneg (by exact_mod_cast (deb j).1) Q0.le,
    fun j => div_le_div_of_nonneg_right (by exact_mod_cast (deb j).2) Q0.le, fun x hx => of_decide_eq_true (List.all_eq_true.1 h17 x hx), h18, ?_, ?_,
    fun C hC => List.all_eq_true.1 h22 C hC, ?_⟩
  · unfold Par.a; rw [div_eq_div_iff Q0.ne' (by norm_num)]; linarith
  · -- the values of j outside the list
    have a19 := (Int.cast_le (R := ℝ)).2 h19
    have a20 := (Int.cast_le (R := ℝ)).2 h20
    push_cast at a19 a20
    rw [hq, hA, hDm] at a19 a20
    rw [if_neg (by omega)] at a19
    rw [if_pos (by omega)] at a20
    push_cast [Nat.cast_sub h13] at a19 a20
    have b19 : (s.a + (s.j0 - 1) * s.Dm) * s.cD ≤ s.b * (s.cl - (s.j0 - 1) * s.cD) := canc (by linarith)
    have b20 : (s.a + (s.j0 + s.del.length) * s.Dm) * s.cD ≤ (1 - s.b) * ((s.j0 + s.del.length) * s.cD - s.ch) := canc (by linarith)
    have d19 : s.a + (s.j0 - 1) * s.Dm ≤ s.b * (c - (s.j0 - 1)) := by
      refine le_of_mul_le_mul_right (b19.trans ?_) D0
      linarith [mul_le_mul_of_nonneg_left hc.1 b0.le]
    have d20 : s.a + (s.j0 + s.del.length) * s.Dm ≤ (1 - s.b) * ((s.j0 + s.del.length) - c) := by
      refine le_of_mul_le_mul_right (b20.trans ?_) D0
      linarith [mul_le_mul_of_nonneg_left hc.2 (show 0 ≤ 1 - s.b by linarith)]
    rintro j (hj | hj)
    · unfold Par.h; rw [if_neg (by omega)]
      have : (j : ℝ) ≤ s.j0 - 1 := by
        have : (j : ℝ) + 1 ≤ s.j0 := by exact_mod_cast hj
        linarith
      have := mul_le_mul_of_nonneg_right this Dm0
      have := mul_le_mul_of_nonneg_left ‹(j : ℝ) ≤ s.j0 - 1› b0.le
      linarith
    · unfold Par.h; rw [if_pos (by omega)]
      have : ((s.j0 + s.del.length : ℕ) : ℝ) ≤ j := by exact_mod_cast hj
      push_cast at this
      have := mul_nonneg (sub_nonneg.2 this) (sub_nonneg.2 Dmb)
      linarith
  · intro j hj
    have a21 := (Int.cast_le (R := ℝ)).2 h21
    push_cast at a21
    rw [hA, hDm, hB] at a21
    have : (s.a + (s.j0 + s.del.length) * s.Dm) ^ 2 ≤ 8 * s.b * (1 - s.b) := by
      refine le_of_mul_le_mul_left (a := (s.k.Q : ℝ) ^ 2) ?_ (by positivity)
      linarith
    refine le_trans (pow_le_pow_left₀ ?_ ?_ 2) this
    · have : 0 ≤ s.a := by unfold Par.a; exact div_nonneg (by linarith) Q0.le
      positivity
    · have : (j : ℝ) ≤ s.j0 + s.del.length := by exact_mod_cast hj.le
      linarith [mul_le_mul_of_nonneg_right this Dm0]
  · intro j d m hj0 hj1 hd1 hdj hm hG
    have h23 := List.all_eq_true.1 h23 (j - s.j0) (List.mem_range.2 (by omega))
    have h23 := List.all_eq_true.1 h23 d (List.mem_range.2 (by omega))
    rw [show s.j0 + (j - s.j0) = j by omega] at h23
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h23
    obtain ⟨t1, t2⟩ := h23.resolve_left (by omega)
    have t1 := (Int.cast_le (R := ℝ)).2 t1
    have t2 := (Int.cast_le (R := ℝ)).2 t2
    unfold top at t1 t2
    push_cast at t1 t2
    rw [hq, hA, hDm, hDe] at t1 t2
    obtain ⟨v, hv⟩ : ∃ v : ℝ, ((cov j d (-1) s.cells : ℤ) : ℝ) = v := ⟨_, rfl⟩
    rw [hv] at t1 t2
    have main : (s.U : ℝ) * (s.a + d * s.Dm - (j - d) * s.De j - s.h c j) ≤ v := by
      have t1' : (s.U : ℝ) * ((s.a + d * s.Dm - (j - d) * s.De j) * s.cD - (if s.n < j then (1 - s.b) * (j * s.cD - s.cl) else s.b * (s.cl - j * s.cD))) ≤ v * s.cD :=
        canc (by linarith)
      have t2' : (s.U : ℝ) * ((s.a + d * s.Dm - (j - d) * s.De j) * s.cD - (if s.n < j then (1 - s.b) * (j * s.cD - s.ch) else s.b * (s.ch - j * s.cD))) ≤ v * s.cD :=
        canc (by linarith)
      unfold Par.h
      split_ifs at t1' t2' ⊢
      · have := aff hc D0 (v - s.U * (s.a + d * s.Dm - (j - d) * s.De j - (1 - s.b) * j)) (-(s.U * (1 - s.b))) (by linarith) (by linarith)
        linarith
      · have := aff hc D0 (v - s.U * (s.a + d * s.Dm - (j - d) * s.De j + s.b * j)) (s.U * s.b) (by linarith) (by linarith)
        linarith
    have hx : m * s.U ≤ (cov j d (-1) s.cells : ℤ) := by
      rw [hv]; refine le_trans ?_ main
      have := mul_le_mul_of_nonneg_left (show m ≤ s.a + d * s.Dm - (j - d) * s.De j - s.h c j by linarith) U0.le
      linarith
    rcases cov_sound j d (m * s.U) (by positivity) _ _ hx with h | h
    · have : 0 ≤ m * s.U := by positivity
      push_cast at h; linarith
    · exact h

/-- membership of a state in a cell -/
structure InC (s : Par) (C : Cell) (d : ℕ) (m : ℝ) : Prop where
  d1 : C.d1 ≤ d
  d2 : d ≤ C.d2
  m0 : (C.m0 : ℝ) ≤ m * s.U
  m1 : m * s.U ≤ C.m1

lemma nn_sound (sc : SC s c) {C : Cell} {f0 f1 : ℤ} (h : nn s C f0 f1 = true) {d : ℕ} {m : ℝ} (hi : InC s C d m) : 0 ≤ (f0 + f1 * m : ℝ) := by
  have U0 : (0 : ℝ) < s.U := by exact_mod_cast sc.U0
  simp only [nn, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : (0 : ℝ) ≤ f0 * s.U + f1 * C.m0 := by exact_mod_cast h.1
  have h2 : (0 : ℝ) ≤ f0 * s.U + f1 * C.m1 := by exact_mod_cast h.2
  refine nonneg_of_mul_nonneg_left (b := (s.U : ℝ)) ?_ U0
  rcases le_total 0 (f1 : ℝ) with h | h
  · linarith [mul_le_mul_of_nonneg_left hi.m0 h]
  · linarith [mul_le_mul_of_nonpos_left hi.m1 h]

lemma dot_zero : ∀ (t u v : List ℤ), (∀ x ∈ u, x = 0) → dot t u v = 0
  | [], _, _, _ => by simp [dot]
  | _ :: _, [], _, _ => by simp [dot]
  | _ :: _, _ :: _, [], _ => by simp [dot]
  | t :: l, x :: u, y :: v, h => by
    show t * (x * y) + dot l u v = 0
    rw [dot_zero l u v fun z hz => h z (by simp [hz]), h x (by simp)]; ring
lemma dot_comm : ∀ (t u v : List ℤ), dot t u v = dot t v u
  | [], _, _ => by simp [dot]
  | _ :: _, [], [] => by simp [dot]
  | _ :: _, [], _ :: _ => by simp [dot]
  | _ :: _, _ :: _, [] => by simp [dot]
  | t :: l, x :: u, y :: v => by
    show t * (x * y) + dot l u v = t * (y * x) + dot l v u
    rw [dot_comm l u v]; ring
lemma KR_comm (k : Con) (C C' : Cell) : KR k C C' = KR k C' C := by unfold KR; rw [dot_comm]

/-- the facts about the multipliers of a cell -/
structure CF (s : Par) (c : ℝ) (C : Cell) (m : ℝ) : Prop where
  ka0 : 0 ≤ kaR s.k C m
  ka1 : kaR s.k C m ≤ 1
  la : 0 ≤ laR s.k C m
  r : 0 ≤ rR s.k C m
  r0 : C.pos = true → rR s.k C m = 0
  ze : 0 ≤ zeR s.k C m
  dd : 1 ≤ C.d1 ∧ C.d1 ≤ C.d2 ∧ C.d2 ≤ C.j ∧ C.m0 < C.m1
  de : deR s.k C = s.De C.j
  bd : (C.bd : ℝ) / s.k.Q = s.a + C.d2 * s.Dm - (C.j - C.d2) * s.De C.j
  sg : if C.pos then 0 ≤ pR C c else pR C c ≤ 0
  wl : C.w.length ≤ 8
  hnd : C.hand = true → C.pos = false ∧ deR s.k C = 0 ∧ s.a * C.d2 ≤ (C.d2 + 1) * s.b ∧ kaR s.k C m = 1 ∧ laR s.k C m = 0 ∧ rR s.k C m = 0 ∧
    zeR s.k C m = 0 ∧ m ≤ s.a ∧ ∀ C', KR s.k C C' = 0

lemma cf (sc : SC s c) {C : Cell} (hC : C ∈ s.cells) {d : ℕ} {m : ℝ} (hi : InC s C d m) : CF s c C m := by
  have Q0 := sc.Q0
  have U0 : (0 : ℝ) < s.U := by exact_mod_cast sc.U0
  have h := sc.cells C hC
  simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨e1, e2, e3, e4, e5, e6⟩, hs⟩, k1⟩, k2⟩, l⟩, r⟩, z⟩, wl⟩, hh⟩ := h
  have k1 := nn_sound sc k1 hi
  have k2 := nn_sound sc k2 hi
  have l := nn_sound sc l hi
  have r := nn_sound sc r hi
  have z := nn_sound sc z hi
  push_cast at k2
  have de : deR s.k C = s.De C.j := by unfold deR Par.De; rw [e5]
  refine ⟨div_nonneg k1 Q0.le, (div_le_one Q0).2 (by linarith), div_nonneg l Q0.le, div_nonneg r Q0.le, ?_, div_nonneg z Q0.le, ⟨e1, e2, e3, e4⟩, de, ?_, ?_, wl, ?_⟩
  · intro hp
    rw [hp] at hs; simp only [Bool.cond_true, decide_eq_true_eq] at hs
    unfold rR; rw [hs.2.1, hs.2.2]; simp
  · rw [← de, e6]; unfold Par.a Par.Dm deR; push_cast; ring
  · cases hp : C.pos
    · rw [hp] at hs; simp only [Bool.cond_false, decide_eq_true_eq] at hs
      have : (C.j : ℝ) ≤ s.n := by exact_mod_cast hs
      have := sc.nc
      simp only [Bool.false_eq_true, if_false, pR]; linarith
    · rw [hp] at hs; simp only [Bool.cond_true, decide_eq_true_eq] at hs
      have : (s.n : ℝ) + 1 ≤ C.j := by exact_mod_cast hs.1
      have := sc.cn
      simp only [if_true, pR]; linarith
  · intro hp
    rw [hp] at hh
    simp only [Bool.cond_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at hh
    obtain ⟨⟨hh1, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩, g12⟩ := hh
    have g2 : (s.k.A * C.d2 : ℝ) ≤ (C.d2 + 1) * s.k.B := by exact_mod_cast g2
    have g11 : (5 * C.m1 : ℝ) ≤ 4 * s.U := by exact_mod_cast g11
    refine ⟨hh1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold deR; rw [g1]; simp
    · unfold Par.a Par.b
      have := div_le_div_of_nonneg_right g2 Q0.le
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> ring
    · unfold kaR; rw [g3, g4]; push_cast; field_simp; ring
    · unfold laR; rw [g5, g6]; simp
    · unfold rR; rw [g7, g8]; simp
    · unfold zeR; rw [g9, g10]; simp
    · rw [sc.a45]; refine le_of_mul_le_mul_right (a := (s.U : ℝ)) ?_ U0
      linarith [hi.m1]
    · intro C'; unfold KR; rw [dot_zero _ _ _ g12]; simp

/-- the conditions on the two states and `t` in (EI) -/
structure Edg (s : Par) (c : ℝ) (C C' : Cell) (d d' : ℕ) (m m' t : ℝ) : Prop where
  Du : 0 < m + apR C c
  Dv : 0 < m' + apR C' c
  h1 : t ^ 2 ≤ muR C c m * muR C' c m'
  h2 : (1 - t) ^ 2 ≤ nuR C c m * nuR C' c m'
  g : GR s.k C c m ≤ s.a + d * s.Dm - (C.j - d) * s.De C.j
  g' : GR s.k C' c m' ≤ s.a + d' * s.Dm - (C'.j - d') * s.De C'.j

lemma Edg.symm {C C' : Cell} {d d' : ℕ} {m m' t : ℝ} (h : Edg s c C C' d d' m m' t) : Edg s c C' C d' d m' m t :=
  ⟨h.Dv, h.Du, by rw [mul_comm]; exact h.h1, by rw [mul_comm]; exact h.h2, h.g', h.g⟩

/-- `μ ν ≤ 2` at each end -/
lemma prod_le (sc : SC s c) {C : Cell} (hj : C.j < s.j0 + s.del.length) {d : ℕ} (hd : d ≤ C.j) {m : ℝ} (m0 : 0 ≤ m) (hsg : if C.pos then 0 ≤ pR C c else pR C c ≤ 0)
    (g : GR s.k C c m ≤ s.a + d * s.Dm - (C.j - d) * s.De C.j) : 0 ≤ muR C c m ∧ 0 ≤ nuR C c m ∧ muR C c m * nuR C c m ≤ 2 := by
  have b0 := sc.b0
  have b1 : 0 < 1 - s.b := by linarith [sc.b1]
  have M0 : 0 ≤ muR C c m := by unfold muR; split_ifs at hsg ⊢ <;> linarith
  have N0 : 0 ≤ nuR C c m := by unfold nuR; split_ifs at hsg ⊢ <;> linarith
  refine ⟨M0, N0, ?_⟩
  have e : GR s.k C c m = (1 - s.b) * muR C c m + s.b * nuR C c m := by
    have : pR C c = muR C c m - nuR C c m := by unfold muR nuR; split_ifs <;> ring
    unfold GR Par.b; rw [this]; ring
  have hd' : (d : ℝ) ≤ C.j := by exact_mod_cast hd
  have g1 : GR s.k C c m ≤ s.a + C.j * s.Dm := by
    have := mul_nonneg (sub_nonneg.2 hd') (sc.De0 C.j)
    linarith [mul_le_mul_of_nonneg_right hd' sc.Dm0]
  have g0 : 0 ≤ GR s.k C c m := by rw [e]; positivity
  have g2 := (pow_le_pow_left₀ g0 g1 2).trans (sc.rng C.j hj)
  rw [e] at g2
  have sq := sq_nonneg ((1 - s.b) * muR C c m - s.b * nuR C c m)
  refine le_of_mul_le_mul_left (a := 4 * (s.b * (1 - s.b))) ?_ (by positivity)
  linarith

lemma t_range {a1 a2 b1 b2 t : ℝ} (h1 : t ^ 2 ≤ a1 * a2) (h2 : (1 - t) ^ 2 ≤ b1 * b2) (pa : a1 * b1 ≤ 2) (pb : a2 * b2 ≤ 2)
    (a10 : 0 ≤ a1) (b10 : 0 ≤ b1) (a20 : 0 ≤ a2) (b20 : 0 ≤ b2) : -1 ≤ t ∧ t ≤ 2 := by
  have q : (t * (1 - t)) ^ 2 ≤ 2 ^ 2 := by
    have e1 := mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg a10 a20)
    have e2 := mul_le_mul pa pb (mul_nonneg a20 b20) (by norm_num)
    calc _ = t ^ 2 * (1 - t) ^ 2 := by ring
      _ ≤ a1 * a2 * (b1 * b2) := e1
      _ = a1 * b1 * (a2 * b2) := by ring
      _ ≤ 2 * 2 := e2
      _ = _ := by norm_num
  have := (abs_le.1 (abs_le_of_sq_le_sq q (by norm_num))).1
  constructor <;> nlinarith

/-- **(EI)**: for every pair of admissible states there are numbers `z, z' ≥ 0` such that `E' ≥ 0`. -/
lemma EI (hs : Good s) (hc : InS s c) {C C' : Cell} (hC : C ∈ s.cells) (hC' : C' ∈ s.cells) (hj : C.j < s.j0 + s.del.length) (hj' : C'.j < s.j0 + s.del.length)
    {d d' : ℕ} {m m' t : ℝ} (hi : InC s C d m) (hi' : InC s C' d' m') (m0 : 0 ≤ m) (m0' : 0 ≤ m') (he : Edg s c C C' d d' m m' t) :
    ∃ z z' : ℝ, 0 ≤ z ∧ 0 ≤ z' ∧ 0 ≤ eR s.k C c m d (deR s.k C') z (nuR C' c m') (pR C' c) t + eR s.k C' c m' d' (deR s.k C) z' (nuR C c m) (pR C c) t + 2 * KR s.k C C' * t ^ 3 := by
  have sc := sc_of_static hs.st hc
  have f := cf sc hC hi
  have f' := cf sc hC' hi'
  have U0 := sc.U0
  by_cases hh : (C.hand && C'.hand) = true
  · simp only [Bool.and_eq_true] at hh
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := f.hnd hh.1
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := f'.hnd hh.2
    have deg : ∀ (C : Cell) (d : ℕ), d ≤ C.d2 → s.a * C.d2 ≤ (C.d2 + 1) * s.b → s.b ≤ s.a → s.a * d ≤ (d + 1) * s.b := by
      intro C d h1 h2 h3
      have : (d : ℝ) ≤ C.d2 := by exact_mod_cast h1
      linarith [mul_nonneg (sub_nonneg.2 this) (sub_nonneg.2 h3)]
    have dd : ∀ (C : Cell) (d : ℕ), d ≤ C.d2 → s.a * C.d2 ≤ (C.d2 + 1) * s.b → s.a * d ≤ (d + 1) * s.b := by
      intro C d h1 h2
      rcases le_total s.b s.a with h3 | h3
      · exact deg C d h1 h2 h3
      · linarith [mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (sub_nonneg.2 h3), sc.b0]
    have sg := f.sg; have sg' := f'.sg
    rw [p1] at sg; rw [q1] at sg'
    refine ⟨0, 0, le_refl _, le_refl _, hand_EI s.k C C' c m m' d d' t s.a s.b rfl rfl sc.a45 p1 q1 (by simpa using sg) (by simpa using sg') m0 m0' p8 q8 ?_ ?_
      (dd C d hi.d2 p3) (dd C' d' hi'.d2 q3) he.Du he.Dv p2 q2 p4 q4 p5 q5 p6 q6 p7 q7 (p9 _) (q9 _) (p9 _) he.h1 he.h2 0 0⟩
    · exact_mod_cast (show 0 < d by have := f.dd.1; have := hi.d1; omega)
    · exact_mod_cast (show 0 < d' by have := f'.dd.1; have := hi'.d1; omega)
  -- an accepted tree
  have key : ∀ (C C' : Cell) (d d' : ℕ) (m m' : ℝ), (∃ T, okPair s C C' T = true) → CF s c C m → CF s c C' m' → InC s C d m → InC s C' d' m' → 0 ≤ m → 0 ≤ m' →
      C.j < s.j0 + s.del.length → C'.j < s.j0 + s.del.length → Edg s c C C' d d' m m' t →
      ∃ z z' : ℝ, 0 ≤ z ∧ 0 ≤ z' ∧ 0 ≤ eR s.k C c m d (deR s.k C') z (nuR C' c m') (pR C' c) t + eR s.k C' c m' d' (deR s.k C) z' (nuR C c m) (pR C c) t + 2 * KR s.k C C' * t ^ 3 := by
    rintro C C' d d' m m' ⟨T, hT⟩ f f' hi hi' m0 m0' hj hj' he
    have P := prod_le sc hj (hi.d2.trans f.dd.2.2.1) m0 f.sg he.g
    have P' := prod_le sc hj' (hi'.d2.trans f'.dd.2.2.1) m0' f'.sg he.g'
    have tr := t_range he.h1 he.h2 P.2.2 P'.2.2 P.1 P.2.1 P'.1 P'.2.1
    obtain ⟨zu, zv, H⟩ := chk_sound sc.W0 T hT ⟨sc.cD0, sc.lt⟩ ⟨U0, f.dd.2.2.2⟩ ⟨U0, f'.dd.2.2.2⟩ ⟨one_pos, by norm_num⟩
      (show InI c ⟨s.cl, s.ch, s.cD⟩ from hc) (show InI m ⟨C.m0, C.m1, s.U⟩ from ⟨hi.m0, hi.m1⟩) (show InI m' ⟨C'.m0, C'.m1, s.U⟩ from ⟨hi'.m0, hi'.m1⟩)
      (t := t) ⟨by push_cast; linarith [tr.1], by push_cast; linarith [tr.2]⟩
    refine ⟨((Int.ofNat zu : ℤ) : ℝ) / 64, ((Int.ofNat zv : ℤ) : ℝ) / 64, div_nonneg (by show (0 : ℝ) ≤ ((zu : ℤ) : ℝ); positivity) (by norm_num),
      div_nonneg (by show (0 : ℝ) ≤ ((zv : ℤ) : ℝ); positivity) (by norm_num), ?_⟩
    obtain ⟨Zu, hZu⟩ : ∃ x : ℝ, ((Int.ofNat zu : ℤ) : ℝ) = x := ⟨_, rfl⟩
    rw [hZu]
    have bnd : ∀ (C : Cell) (d : ℕ) (m : ℝ), CF s c C m → InC s C d m → GR s.k C c m ≤ s.a + d * s.Dm - (C.j - d) * s.De C.j → GR s.k C c m ≤ C.bd / s.k.Q := by
      intro C d m f hi g
      rw [f.bd]
      have : (d : ℝ) ≤ C.d2 := by exact_mod_cast hi.d2
      linarith [mul_nonneg (sub_nonneg.2 this) (add_nonneg sc.Dm0 (sc.De0 C.j))]
    have pos : ∀ (C : Cell) (m : ℝ) (x : ℕ), CF s c C m → (x = C.d1 ∨ x = C.d2) → (0 : ℝ) < ((Int.ofNat x : ℤ) : ℝ) := by
      intro C m x f hx
      have : 0 < x := by have := f.dd; rcases hx with rfl | rfl <;> omega
      have : (0 : ℝ) < x := by exact_mod_cast this
      show (0 : ℝ) < ((x : ℤ) : ℝ); simpa using this
    have corner : ∀ x y : ℕ, (x = C.d1 ∨ x = C.d2) → (y = C'.d1 ∨ y = C'.d2) →
        0 ≤ eR s.k C c m x (deR s.k C') (Zu / 64) (nuR C' c m') (pR C' c) t + eR s.k C' c m' y (deR s.k C) (((Int.ofNat zv : ℤ) : ℝ) / 64) (nuR C c m) (pR C c) t + 2 * KR s.k C C' * t ^ 3 := by
      intro x y hx hy
      have me : ∀ (C : Cell) (x : ℕ), (x = C.d1 ∨ x = C.d2) → x ∈ ends C := by
        intro C x hx
        unfold ends
        cases hb : Nat.beq C.d1 C.d2
        · simp; tauto
        · have := Nat.eq_of_beq_eq_true hb; simp; omega
      obtain ⟨y1, y2, y3, y4, y5, y6, p1, p2, p3, p4, p5, p6, hF⟩ := H (x, y) (List.mem_flatMap.2 ⟨x, me C x hx, List.mem_map.2 ⟨y, me C' y hy, rfl⟩⟩)
      have x0 := pos C m x f hx
      have y0 := pos C' m' y f' hy
      have Q0 := sc.Q0
      rw [F1_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q0.ne' he.Du.ne' he.Dv.ne' x0.ne' y0.ne'] at hF
      have hF := nonneg_of_mul_nonneg_right hF (by positivity)
      have DD := mul_pos he.Du he.Dv
      have w1 := mul_nonneg (add_nonneg p1 (mul_nonneg p5 DD.le)) (sub_nonneg.2 he.h1)
      have w2 := mul_nonneg (add_nonneg p2 (mul_nonneg p6 DD.le)) (sub_nonneg.2 he.h2)
      have w3 := mul_nonneg p3 (sub_nonneg.2 (bnd C d m f hi he.g))
      have w4 := mul_nonneg p4 (sub_nonneg.2 (bnd C' d' m' f' hi' he.g'))
      have qx : ((Int.ofNat x : ℤ) : ℝ) = x := Int.cast_natCast x
      have qy : ((Int.ofNat y : ℤ) : ℝ) = y := Int.cast_natCast y
      rw [qx, qy, hZu] at hF
      refine nonneg_of_mul_nonneg_right (a := (m + apR C c) * (m' + apR C' c)) ?_ DD
      linarith
    have d1 : (C.d1 : ℝ) ≤ d := by exact_mod_cast hi.d1
    have d2 : (d : ℝ) ≤ C.d2 := by exact_mod_cast hi.d2
    have e1 : (C'.d1 : ℝ) ≤ d' := by exact_mod_cast hi'.d1
    have e2 : (d' : ℝ) ≤ C'.d2 := by exact_mod_cast hi'.d2
    have c0 : (0 : ℝ) < C.d1 := by exact_mod_cast f.dd.1
    have c0' : (0 : ℝ) < C'.d1 := by exact_mod_cast f'.dd.1
    have hde : 0 ≤ deR s.k C + deR s.k C' := by rw [f.de, f'.de]; exact add_nonneg (sc.De0 _) (sc.De0 _)
    have step : ∀ x : ℕ, (x = C.d1 ∨ x = C.d2) →
        0 ≤ eR s.k C c m x (deR s.k C') (Zu / 64) (nuR C' c m') (pR C' c) t + eR s.k C' c m' d' (deR s.k C) (((Int.ofNat zv : ℤ) : ℝ) / 64) (nuR C c m) (pR C c) t + 2 * KR s.k C C' * t ^ 3 := by
      intro x hx
      have a1 := corner x _ hx (Or.inl rfl)
      have a2 := corner x _ hx (Or.inr rfl)
      have := deg_interp s.k C' C c m' m d' x C'.d1 C'.d2 (((Int.ofNat zv : ℤ) : ℝ) / 64) (Zu / 64) t c0' e1 e2 (by linarith) (by rw [KR_comm]; linarith) (by rw [KR_comm]; linarith)
      rw [KR_comm] at this; linarith
    exact deg_interp s.k C C' c m m' d d' C.d1 C.d2 _ _ t c0 d1 d2 hde (step _ (Or.inl rfl)) (step _ (Or.inr rfl))
  -- the order of the two cells
  have hh : (C.hand && C'.hand) = false := by simpa using hh
  obtain ⟨i, hi1, rfl⟩ := List.mem_iff_getElem.1 hC
  obtain ⟨j, hj1, rfl⟩ := List.mem_iff_getElem.1 hC'
  rcases le_total i j with h | h
  · have := hs.acc i (j - i) (by omega) s.cells[i] s.cells[j] (List.getElem?_eq_getElem hi1) (by rw [show i + (j - i) = j by omega]; exact List.getElem?_eq_getElem hj1) hh
    exact key _ _ d d' m m' this f f' hi hi' m0 m0' hj hj' he
  · have := hs.acc j (i - j) (by omega) s.cells[j] s.cells[i] (List.getElem?_eq_getElem hj1) (by rw [show j + (i - j) = i by omega]; exact List.getElem?_eq_getElem hi1)
      (by rw [Bool.and_comm]; exact hh)
    obtain ⟨z, z', z0, z0', E⟩ := key _ _ d' d m' m this f' f hi' hi m0' m0 hj' hj he.symm
    refine ⟨z', z, z0', z0, ?_⟩
    rw [KR_comm] at E; linarith
end El
