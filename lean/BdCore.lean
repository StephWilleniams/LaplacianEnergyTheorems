/- Bounded mean degree: covering of the states, the edge inequality (EI), the sum at a vertex. -/
import BdReal
import MatrixFacts

open Finset Matrix
open Kron LapEnergy

universe u

namespace Bdg
open Edge2 (InI)

/-- the constants a = 2n/(3n-2), b = 2(n-1)/(3n-2) -/
structure AB (n : ℕ) (a b : ℝ) : Prop where
  n3 : (3 : ℝ) ≤ n
  ha : a * (3 * n - 2) = 2 * n
  hb : b * (3 * n - 2) = 2 * n - 2
  ab : a + 2 * b = 2
  abn : a * (n - 1) = b * n
  b1 : 1 / 2 ≤ b
  a1 : a < 1
  ba : b < a

lemma AB.mk' (n : ℕ) (hn : 3 ≤ n) : AB n (2 * n / (3 * n - 2)) ((2 * n - 2) / (3 * n - 2)) := by
  have n3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have e : (0 : ℝ) < 3 * n - 2 := by linarith
  have e' : (3 * n - 2 : ℝ) ≠ 0 := e.ne'
  refine ⟨n3, div_mul_cancel₀ _ e', div_mul_cancel₀ _ e', ?_, by ring, ?_, ?_, ?_⟩
  · rw [← mul_div_assoc, ← add_div, div_eq_iff e']; ring
  · rw [le_div_iff₀ e]; linarith
  · rw [div_lt_one e]; linarith
  · exact div_lt_div_of_pos_right (by linarith) e

/-- membership of a state in a cell (degree apart) -/
structure InC (s : Par) (c : Cell) (p m : ℝ) : Prop where
  p0 : (c.p0 : ℝ) ≤ p * s.Pd
  p1 : p * s.Pd ≤ c.p1
  m0 : (c.m0 : ℝ) ≤ m * s.U
  m1 : m * s.U ≤ c.m1
  sg : if c.pos then 0 ≤ p else p ≤ 0

section Cov
variable {s : Par}

lemma covM_sound (h : Cell) (tN tD : ℤ) (hD : (0 : ℝ) < tD) (x : ℝ) (hx : x * tD ≤ tN) : ∀ (l : List Cell) (cur : ℤ), covM h tN tD cur l = true →
    (cur : ℝ) ≤ x → ∃ c ∈ l, (c.pos = h.pos ∧ c.d1 = h.d1 ∧ c.d2 = h.d2 ∧ c.p0 = h.p0 ∧ c.p1 = h.p1) ∧ (c.m0 : ℝ) ≤ x ∧ x ≤ c.m1
  | [], _, h, _ => by simp [covM] at h
  | c :: l, cur, h, hc => by
    simp only [covM, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ := h
    have h6 : (c.m0 : ℝ) ≤ cur := by exact_mod_cast h6
    by_cases hx1 : x ≤ c.m1
    · exact ⟨c, by simp, ⟨h1, h2, h3, h4, h5⟩, by linarith, hx1⟩
    · push Not at hx1
      rcases h7 with h7 | h7
      · have h7 : (tN : ℝ) ≤ c.m1 * tD := by exact_mod_cast h7
        exact absurd (le_of_mul_le_mul_right (hx.trans h7) hD) (not_le.2 hx1)
      · obtain ⟨c', hc', h'⟩ := covM_sound h tN tD hD x hx l _ h7 hx1.le
        exact ⟨c', by simp [hc'], h'⟩

lemma covP_sound (d : ℕ) (x : ℝ) (hx : x ≤ 2 * s.Pd) : ∀ (L : List (List Cell)) (cur : ℤ), covP s d cur L = true → (cur : ℝ) ≤ x →
    ∃ h t, (h :: t) ∈ L ∧ h.d1 ≤ d ∧ d ≤ h.d2 ∧ (h.p0 : ℝ) ≤ x ∧ x ≤ h.p1 ∧ covM h (target s h) ((3 * s.n - 2) * s.Pd) 0 (h :: t) = true
  | [], _, h, _ => by simp [covP] at h
  | [] :: L, cur, h, hc => by
    rw [covP] at h
    obtain ⟨h, t, h1, h2⟩ := covP_sound d x hx L cur h hc
    exact ⟨h, t, by simp [h1], h2⟩
  | (g :: t) :: L, cur, h, hc => by
    rw [covP] at h
    by_cases hd : g.d1 ≤ d ∧ d ≤ g.d2
    · rw [decide_eq_true hd] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      have h1 : (g.p0 : ℝ) ≤ cur := by exact_mod_cast h1
      by_cases hx1 : x ≤ g.p1
      · exact ⟨g, t, by simp, hd.1, hd.2, by linarith, hx1, h2⟩
      · push Not at hx1
        rcases h3 with h3 | h3
        · have h3 : (2 * s.Pd : ℝ) ≤ g.p1 := by exact_mod_cast h3
          linarith
        · obtain ⟨h, t', h1, h2⟩ := covP_sound d x hx L _ h3 hx1.le
          exact ⟨h, t', List.mem_cons_of_mem _ h1, h2⟩
    · rw [decide_eq_false hd] at h
      obtain ⟨h, t', h1, h2⟩ := covP_sound d x hx L cur h hc
      exact ⟨h, t', List.mem_cons_of_mem _ h1, h2⟩

/-- what the static check says -/
structure SC (s : Par) : Prop where
  n3 : 3 ≤ s.n
  cD0 : 0 < s.cD
  Pd0 : 0 < s.Pd
  U0 : 0 < s.U
  Q0 : 0 < s.Q
  W0 : 0 < s.W
  cn : s.cN < (s.n + 1) * s.cD
  cells : ∀ c ∈ s.cells, cellOK s c = true
  cov : ∀ d < s.n + 3, 2 ≤ d → covP s d (start s d) s.strips = true

lemma sc_of_static (h : static s = true) : SC s := by
  simp only [static, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.mem_range] at h
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun d hd h2 => (h9 d hd).resolve_left (by omega)⟩

lemma ediv_le (x y : ℤ) (hy : 0 < y) : ((x / y : ℤ) : ℝ) ≤ (x : ℝ) / y := by
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  rw [le_div_iff₀ hy']
  exact_mod_cast Int.ediv_mul_le x hy.ne'

/-- every admissible state lies in a cell -/
lemma cover (sc : SC s) {a b : ℝ} (hab : AB s.n a b) {d : ℕ} (hd : 2 ≤ d) {p m : ℝ} (h1 : (d : ℝ) - s.cN / s.cD ≤ p) (h2 : -(s.n / (s.n - 1) : ℝ) ≤ p)
    (h3 : p ≤ 2) (hm : 0 ≤ m) (g1 : 0 ≤ p → m + (1 - b) * p ≤ a) (g2 : p ≤ 0 → m - b * p ≤ a) :
    ∃ c ∈ s.cells, c.d1 ≤ d ∧ d ≤ c.d2 ∧ InC s c p m := by
  have cD0 : (0 : ℝ) < s.cD := by exact_mod_cast sc.cD0
  have P0 : (0 : ℝ) < s.Pd := by exact_mod_cast sc.Pd0
  have U0 : (0 : ℝ) < s.U := by exact_mod_cast sc.U0
  have n3 := hab.n3
  have hc : (s.cN / s.cD : ℝ) < s.n + 1 := by rw [div_lt_iff₀ cD0]; exact_mod_cast sc.cn
  have hdn : d < s.n + 3 := by
    have : (d : ℝ) < s.n + 3 := by linarith
    exact_mod_cast this
  have hst : ((start s d : ℤ) : ℝ) ≤ p * s.Pd := by
    unfold start
    rw [Int.cast_max]
    refine max_le ?_ ?_
    · refine (ediv_le _ _ (by exact_mod_cast sc.cD0)).trans ?_
      push_cast
      have : ((d : ℝ) * s.cD - s.cN) * s.Pd / s.cD = (d - s.cN / s.cD) * s.Pd := by field_simp
      rw [this]; exact mul_le_mul_of_nonneg_right h1 P0.le
    · refine (ediv_le _ _ (by have := sc.n3; omega)).trans ?_
      push_cast
      have : -((s.n : ℝ) * s.Pd) / (s.n - 1) = -(s.n / (s.n - 1)) * s.Pd := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right h2 P0.le
  obtain ⟨h, t, hL, hd1, hd2, p0, p1, hcm⟩ := covP_sound d (p * s.Pd) (mul_le_mul_of_nonneg_right h3 P0.le) _ _ (sc.cov d hdn hd) hst
  have memc : ∀ c ∈ h :: t, c ∈ s.cells := fun c hc => List.mem_flatMap.2 ⟨_, hL, hc⟩
  have e0 : (0 : ℝ) < 3 * s.n - 2 := by linarith
  have hk := sc.cells h (memc h (by simp))
  simp only [cellOK, Bool.and_eq_true] at hk
  have hsg := hk.2.1
  have sgn : if h.pos then 0 ≤ p else p ≤ 0 := by
    cases hp : h.pos
    · simp only [hp, Bool.cond_false, decide_eq_true_eq] at hsg
      have : (h.p1 : ℝ) ≤ 0 := by exact_mod_cast hsg
      simp only [Bool.false_eq_true, if_false]
      by_contra hc; push Not at hc; nlinarith
    · simp only [hp, Bool.cond_true, decide_eq_true_eq] at hsg
      have : (0 : ℝ) ≤ h.p0 := by exact_mod_cast hsg.1
      simp only [if_true]
      by_contra hc; push Not at hc; nlinarith
  have tgt : m * s.U * (((3 * s.n - 2) * s.Pd : ℤ) : ℝ) ≤ (target s h : ℤ) := by
    unfold target
    have ha := hab.ha
    have hb := hab.hb
    cases hp : h.pos
    · rw [hp] at sgn
      simp only [Bool.false_eq_true, if_false] at sgn
      have g := g2 sgn
      have g' := mul_le_mul_of_nonneg_right g (show 0 ≤ (3 * s.n - 2 : ℝ) * s.Pd * s.U by positivity)
      have q := mul_le_mul_of_nonneg_left p1 (show 0 ≤ (2 * s.n - 2 : ℝ) * s.U by nlinarith)
      push_cast [Bool.cond_false]
      have e1 : (m - b * p) * ((3 * s.n - 2 : ℝ) * s.Pd * s.U) = m * s.U * ((3 * s.n - 2) * s.Pd) - (b * (3 * s.n - 2)) * (p * s.Pd * s.U) := by ring
      have e2 : a * ((3 * s.n - 2 : ℝ) * s.Pd * s.U) = (a * (3 * s.n - 2)) * (s.Pd * s.U) := by ring
      rw [e1, e2, ha, hb] at g'
      linarith
    · rw [hp] at sgn
      simp only [if_true] at sgn
      have g := g1 sgn
      have g' := mul_le_mul_of_nonneg_right g (show 0 ≤ (3 * s.n - 2 : ℝ) * s.Pd * s.U by positivity)
      have q := mul_le_mul_of_nonneg_left p0 (show 0 ≤ (s.n : ℝ) * s.U by positivity)
      push_cast [Bool.cond_true]
      have e1 : (m + (1 - b) * p) * ((3 * s.n - 2 : ℝ) * s.Pd * s.U) = m * s.U * ((3 * s.n - 2) * s.Pd) + ((3 * s.n - 2) - b * (3 * s.n - 2)) * (p * s.Pd * s.U) := by ring
      have e2 : a * ((3 * s.n - 2 : ℝ) * s.Pd * s.U) = (a * (3 * s.n - 2)) * (s.Pd * s.U) := by ring
      rw [e1, e2, ha, hb] at g'
      linarith
  obtain ⟨c, hc, ⟨c1, c2, c3, c4, c5⟩, m0, m1⟩ := covM_sound h _ _ (by push_cast; positivity) (m * s.U) tgt _ 0 hcm (by push_cast; positivity)
  exact ⟨c, memc c hc, by omega, by omega, ⟨by rw [c4]; exact p0, by rw [c5]; exact p1, m0, m1, by rw [c1]; exact sgn⟩⟩

lemma nn_sound (sc : SC s) {c : Cell} {f0 f1 f2 : ℤ} (h : nn s c f0 f1 f2 = true) {p m : ℝ} (hi : InC s c p m) :
    0 ≤ (f0 + f1 * p + f2 * m : ℝ) := by
  have P0 : (0 : ℝ) < s.Pd := by exact_mod_cast sc.Pd0
  have U0 : (0 : ℝ) < s.U := by exact_mod_cast sc.U0
  simp only [nn, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have cst : ∀ x y : ℤ, 0 ≤ f0 * (s.Pd * s.U) + f1 * (x * s.U) + f2 * (y * s.Pd) → (0 : ℝ) ≤ f0 * (s.Pd * s.U) + f1 * (x * s.U) + f2 * (y * s.Pd) :=
    fun x y h => by exact_mod_cast h
  have h1 := cst _ _ h1
  have h2 := cst _ _ h2
  have h3 := cst _ _ h3
  have h4 := cst _ _ h4
  have a1 : ∃ x : ℝ, (x = c.p0 ∨ x = c.p1) ∧ (f1 : ℝ) * (x * s.U) ≤ f1 * (p * s.Pd * s.U) := by
    rcases le_total 0 (f1 : ℝ) with h | h
    · exact ⟨_, Or.inl rfl, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi.p0 U0.le) h⟩
    · exact ⟨_, Or.inr rfl, mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_right hi.p1 U0.le) h⟩
  have a2 : ∃ x : ℝ, (x = c.m0 ∨ x = c.m1) ∧ (f2 : ℝ) * (x * s.Pd) ≤ f2 * (m * s.U * s.Pd) := by
    rcases le_total 0 (f2 : ℝ) with h | h
    · exact ⟨_, Or.inl rfl, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi.m0 P0.le) h⟩
    · exact ⟨_, Or.inr rfl, mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_right hi.m1 P0.le) h⟩
  obtain ⟨x, hx, hx'⟩ := a1
  obtain ⟨y, hy, hy'⟩ := a2
  have : (0 : ℝ) ≤ f0 * (s.Pd * s.U) + f1 * (x * s.U) + f2 * (y * s.Pd) := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> assumption
  refine nonneg_of_mul_nonneg_left (b := (s.Pd * s.U : ℝ)) ?_ (by positivity)
  linarith

/-- signs of the multipliers -/
lemma mult_ok (sc : SC s) {c : Cell} (hc : c ∈ s.cells) {p m : ℝ} (hi : InC s c p m) :
    (0 ≤ kaR s.Q c p ∧ kaR s.Q c p ≤ 1) ∧ 0 ≤ laR s.Q c p m ∧ 0 ≤ qR s.Q c p m ∧ 0 ≤ rR s.Q c p ∧ (c.pos = true → rR s.Q c p = 0) ∧
    (2 ≤ c.d1 ∧ c.d1 ≤ c.d2 ∧ c.p0 < c.p1 ∧ c.m0 < c.m1) ∧
    (c.hand = true → c.pos = false ∧ c.d2 + 1 ≤ s.n ∧ kaR s.Q c p = 1 ∧ laR s.Q c p m = 0 ∧ qR s.Q c p m = 0 ∧ rR s.Q c p = 0) := by
  have Q0 : (0 : ℝ) < s.Q := by exact_mod_cast sc.Q0
  have h := sc.cells c hc
  simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, h1, k1, k2, l, q, r, hh⟩ := h
  have k1 := nn_sound sc k1 hi
  have k2 := nn_sound sc k2 hi
  have l := nn_sound sc l hi
  have q := nn_sound sc q hi
  have r := nn_sound sc r hi
  push_cast at k1 k2 l q r
  refine ⟨⟨div_nonneg (by linarith) Q0.le, (div_le_one Q0).2 (by linarith)⟩, div_nonneg l Q0.le, div_nonneg q Q0.le, div_nonneg (by linarith) Q0.le, ?_, h0, ?_⟩
  · intro hp
    rw [hp] at h1
    simp only [Bool.cond_true, decide_eq_true_eq] at h1
    unfold rR; rw [h1.2.1, h1.2.2]; simp
  · intro hp
    rw [hp] at hh
    simp only [Bool.cond_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hh
    obtain ⟨hh1, hh2, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hh
    refine ⟨hh1, hh2, ?_, ?_, ?_, ?_⟩
    · unfold kaR; rw [e1, e2]; push_cast; field_simp; ring
    · unfold laR; rw [e3, e4, e5]; simp
    · unfold qR; rw [e6, e7, e8]; simp
    · unfold rR; rw [e9, e10]; simp

lemma okRowAux_sound {x : St} : ∀ {l : List St} {ts : List Tree}, okRowAux s x l ts = true →
    ∀ y ∈ l, (x.1.hand && y.1.hand) = false → ∃ T, okPair s x y T = true
  | [], _, _, y, hy, _ => by simp at hy
  | z :: l, ts, h, y, hy, hh => by
    cases hz : (x.1.hand && z.1.hand)
    · rcases ts with _ | ⟨t, ts⟩
      · simp [okRowAux, hz] at h
      · rw [okRowAux.eq_def] at h
        simp only [hz] at h
        simp only [Bool.and_eq_true] at h
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨t, h.1⟩
        · exact okRowAux_sound h.2 y hy hh
    · rw [okRowAux.eq_def] at h
      simp only [hz] at h
      rcases List.mem_cons.1 hy with rfl | hy
      · rw [hh] at hz; simp at hz
      · exact okRowAux_sound h y hy hh

lemma pair_ok (hs : Good s) {x y : St} (hx : x ∈ s.states) (hy : y ∈ s.states) (hh : (x.1.hand && y.1.hand) = false) :
    (∃ T, okPair s x y T = true) ∨ (∃ T, okPair s y x T = true) := by
  have key : ∀ i j (hi : i < s.states.length) (hj : j < s.states.length), i ≤ j → (s.states[i].1.hand && s.states[j].1.hand) = false →
      ∃ T, okPair s s.states[i] s.states[j] T = true := by
    intro i j hi hj hij hh
    obtain ⟨ts, h⟩ := hs.rows i hi
    rw [List.drop_eq_getElem_cons hi] at h
    refine okRowAux_sound h _ ?_ hh
    rw [← List.drop_eq_getElem_cons hi, List.mem_iff_getElem]
    exact ⟨j - i, by simp; omega, by simp [Nat.add_sub_cancel' hij]⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
  rcases le_total i j with h | h
  · exact Or.inl (key i j hi hj h hh)
  · exact Or.inr (key j i hj hi h (by rwa [Bool.and_comm]))

/-- the conditions on the two states and `t` in (EI) -/
structure Edg (s : Par) (a b : ℝ) (c c' : Cell) (p m p' m' t : ℝ) : Prop where
  Du : 0 < m + apR c p
  Dv : 0 < m' + apR c' p'
  t1 : -(1 / (s.n - 1) : ℝ) ≤ t
  t2 : t ≤ 2
  h1 : t ^ 2 ≤ muR c p m * muR c' p' m'
  h2 : (1 - t) ^ 2 ≤ nuR c p m * nuR c' p' m'
  g : GR b c p m ≤ a
  g' : GR b c' p' m' ≤ a

lemma Edg.symm {a b : ℝ} {c c' : Cell} {p m p' m' t : ℝ} (h : Edg s a b c c' p m p' m' t) : Edg s a b c' c p' m' p m t :=
  ⟨h.Dv, h.Du, h.t1, h.t2, by rw [mul_comm]; exact h.h1, by rw [mul_comm]; exact h.h2, h.g', h.g⟩

/-- (EI) at the extreme degrees -/
lemma EI0 (hs : Good s) {a b : ℝ} (hab : AB s.n a b) {x y : St} (hx : x ∈ s.states) (hy : y ∈ s.states) (hh : (x.1.hand && y.1.hand) = false)
    {p m p' m' t : ℝ} (hu : InC s x.1 p m) (hv : InC s y.1 p' m') (he : Edg s a b x.1 y.1 p m p' m' t) :
    0 ≤ eR a b s.Q x.1 p m x.2 y.2 (muR y.1 p' m') (nuR y.1 p' m') p' t + eR a b s.Q y.1 p' m' y.2 x.2 (muR x.1 p m) (nuR x.1 p m) p t := by
  have sc := sc_of_static hs.st
  have mem : ∀ z ∈ s.states, z.1 ∈ s.cells ∧ (z.2 = z.1.d1 ∨ z.2 = z.1.d2) := by
    intro z hz
    obtain ⟨c, hc, hz⟩ := List.mem_flatMap.1 hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> exact ⟨hc, by simp⟩
  have key : ∀ x y : St, x ∈ s.states → y ∈ s.states → (∃ T, okPair s x y T = true) → ∀ p m p' m' : ℝ, InC s x.1 p m → InC s y.1 p' m' →
      Edg s a b x.1 y.1 p m p' m' t →
      0 ≤ eR a b s.Q x.1 p m x.2 y.2 (muR y.1 p' m') (nuR y.1 p' m') p' t + eR a b s.Q y.1 p' m' y.2 x.2 (muR x.1 p m) (nuR x.1 p m) p t := by
    rintro x y hx hy ⟨T, hT⟩ p m p' m' hu hv he
    obtain ⟨-, -, -, -, -, ⟨a1, a2, a3, a4⟩, -⟩ := mult_ok sc (mem x hx).1 hu
    obtain ⟨-, -, -, -, -, ⟨b1, b2, b3, b4⟩, -⟩ := mult_ok sc (mem y hy).1 hv
    have dx : (0 : ℝ) < x.2 := by
      have : 0 < x.2 := by rcases (mem x hx).2 with h | h <;> omega
      exact_mod_cast this
    have dy : (0 : ℝ) < y.2 := by
      have : 0 < y.2 := by rcases (mem y hy).2 with h | h <;> omega
      exact_mod_cast this
    have n3 := sc.n3
    have n3' := hab.n3
    have hn1 : ((Nat.sub s.n 1 : ℕ) : ℝ) = s.n - 1 := by
      show ((s.n - 1 : ℕ) : ℝ) = _
      rw [Nat.cast_sub (by omega)]; simp
    have hn2 : ((Int.mul 2 (Int.sub (Int.ofNat s.n) 1) : ℤ) : ℝ) = 2 * (s.n - 1) := by
      show ((2 * ((s.n : ℤ) - 1) : ℤ) : ℝ) = _
      push_cast; ring
    have pos : (0 : ℝ) < s.n - 1 := by linarith
    obtain ⟨y1, y2, y3, y4, y5, y6, p1, p2, p3, p4, p5, p6, hF⟩ := chk_sound sc.W0 T hT ⟨sc.Pd0, a3⟩ ⟨sc.U0, a4⟩ ⟨sc.Pd0, b3⟩ ⟨sc.U0, b4⟩
      ⟨by show 0 < s.n - 1; omega, by
        have : ((-1 : ℤ) : ℝ) < ((Int.mul 2 (Int.sub (Int.ofNat s.n) 1) : ℤ) : ℝ) := by rw [hn2]; push_cast; linarith
        exact_mod_cast this⟩ (x4 := t)
      ⟨hu.p0, hu.p1⟩ ⟨hu.m0, hu.m1⟩ ⟨hv.p0, hv.p1⟩ ⟨hv.m0, hv.m1⟩ (by
        unfold InI
        simp only [hn1, hn2]
        have e : -(1 / (s.n - 1) : ℝ) * (s.n - 1) = -1 := by field_simp
        constructor
        · rw [← e.trans (by norm_num : (-1 : ℝ) = ((-1 : ℤ) : ℝ))]; exact mul_le_mul_of_nonneg_right he.t1 pos.le
        · exact mul_le_mul_of_nonneg_right he.t2 pos.le)
    have q1 : ((Int.ofNat s.n : ℤ) : ℝ) = s.n := Int.cast_natCast _
    have q2 : ((Int.ofNat s.Q : ℤ) : ℝ) = s.Q := Int.cast_natCast _
    have q3 : ((Int.ofNat x.2 : ℤ) : ℝ) = x.2 := Int.cast_natCast _
    have q4 : ((Int.ofNat y.2 : ℤ) : ℝ) = y.2 := Int.cast_natCast _
    have Q0 : (0 : ℝ) < s.Q := by exact_mod_cast sc.Q0
    rw [F1_eq _ _ _ _ _ _ a b _ _ _ _ _ _ _ _ _ _ _ (by rw [q2]; exact Q0.ne') (by rw [q1]; exact hab.ha) (by rw [q1]; exact hab.hb)
      he.Du.ne' he.Dv.ne' (by rw [q3]; exact dx.ne') (by rw [q4]; exact dy.ne'), q1, q2, q3, q4] at hF
    have e0 : (0 : ℝ) < 3 * s.n - 2 := by linarith
    have hF := nonneg_of_mul_nonneg_right hF (by positivity)
    have DD := mul_pos he.Du he.Dv
    have z1 := mul_nonneg (show 0 ≤ y1 + y5 * ((m + apR x.1 p) * (m' + apR y.1 p')) by positivity) (sub_nonneg.2 he.h1)
    have z2 := mul_nonneg (show 0 ≤ y2 + y6 * ((m + apR x.1 p) * (m' + apR y.1 p')) by positivity) (sub_nonneg.2 he.h2)
    have z3 := mul_nonneg p3 (sub_nonneg.2 he.g)
    have z4 := mul_nonneg p4 (sub_nonneg.2 he.g')
    refine nonneg_of_mul_nonneg_right (a := 4096 * ((m + apR x.1 p) * (m' + apR y.1 p'))) ?_ (by positivity)
    linarith
  rcases pair_ok hs hx hy hh with h | h
  · exact key x y hx hy h p m p' m' hu hv he
  · have := key y x hy hx h p' m' p m hv hu he.symm
    linarith

/-- **(EI)** -/
lemma EI (hs : Good s) {a b : ℝ} (hab : AB s.n a b) {c c' : Cell} (hc : c ∈ s.cells) (hc' : c' ∈ s.cells) {d d' : ℕ} (hd : c.d1 ≤ d ∧ d ≤ c.d2)
    (hd' : c'.d1 ≤ d' ∧ d' ≤ c'.d2) {p m p' m' t : ℝ} (hm : 0 ≤ m) (hm' : 0 ≤ m') (hu : InC s c p m) (hv : InC s c' p' m') (he : Edg s a b c c' p m p' m' t) :
    0 ≤ eR a b s.Q c p m d d' (muR c' p' m') (nuR c' p' m') p' t + eR a b s.Q c' p' m' d' d (muR c p m) (nuR c p m) p t := by
  have sc := sc_of_static hs.st
  obtain ⟨-, -, q0, -, -, ⟨a1, a2, -, -⟩, H⟩ := mult_ok sc hc hu
  obtain ⟨-, -, q0', -, -, ⟨b1, b2, -, -⟩, H'⟩ := mult_ok sc hc' hv
  cases hh : (c.hand && c'.hand)
  · -- interpolation from the four corners
    have base : ∀ e ∈ [c.d2, c.d1], ∀ e' ∈ [c'.d2, c'.d1], 0 ≤ eR a b s.Q c p m (e : ℕ) (e' : ℕ) (muR c' p' m') (nuR c' p' m') p' t
        + eR a b s.Q c' p' m' (e' : ℕ) (e : ℕ) (muR c p m) (nuR c p m) p t := by
      intro e he1 e' he2
      refine EI0 hs hab (x := (c, e)) (y := (c', e')) (List.mem_flatMap.2 ⟨c, hc, ?_⟩) (List.mem_flatMap.2 ⟨c', hc', ?_⟩) hh hu hv he
      · simpa using he1
      · simpa using he2
    have r : ∀ {x : ℕ}, 2 ≤ x → (0 : ℝ) < x := fun h => Nat.cast_pos.2 (by omega)
    have le : ∀ {x y : ℕ}, x ≤ y → (x : ℝ) ≤ y := fun h => Nat.cast_le.2 h
    have step : ∀ e' ∈ [c'.d2, c'.d1], 0 ≤ eR a b s.Q c p m d (e' : ℕ) (muR c' p' m') (nuR c' p' m') p' t
        + eR a b s.Q c' p' m' (e' : ℕ) d (muR c p m) (nuR c p m) p t := by
      intro e' he2
      refine deg_interp a b s.Q c c' p m p' m' d e' c.d1 c.d2 t (r a1) (le hd.1) (le hd.2) (r ?_) q0' (base _ (by simp) e' he2) (base _ (by simp) e' he2)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he2; omega
    have := deg_interp a b s.Q c' c p' m' p m d' d c'.d1 c'.d2 t (r b1) (le hd'.1) (le hd'.2) (r (by omega)) q0
      (by have := step c'.d1 (by simp); linarith) (by have := step c'.d2 (by simp); linarith)
    linarith
  · -- Lemma H
    simp only [Bool.and_eq_true] at hh
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H hh.1
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := H' hh.2
    have sg := hu.sg
    have sg' := hv.sg
    have Du := he.Du
    have Dv := he.Dv
    have k1 := he.h1
    have k2 := he.h2
    have g := he.g
    have g' := he.g'
    have b1 := hab.b1
    have aa : 1 / 2 ≤ a := by linarith [hab.ba]
    have hx : ∀ {e : ℕ} {P : ℝ}, 2 ≤ e → e + 1 ≤ s.n → 0 ≤ P → a * P ≤ b * P * (1 + 1 / e) := by
      intro e P e2 en P0
      have e2 : (2 : ℝ) ≤ e := by exact_mod_cast e2
      have en : (e : ℝ) + 1 ≤ s.n := by exact_mod_cast en
      have : a ≤ b * (1 + 1 / e) := by
        have h : b * (1 + 1 / (e : ℝ)) = b * (e + 1) / e := by field_simp
        rw [h, le_div_iff₀ (by linarith)]
        have := hab.abn
        have := hab.ab
        nlinarith [hab.ba]
      nlinarith
    simp only [h1, g1, Bool.false_eq_true, if_false, eR, apR, muR, nuR, GR, h3, h4, h5, h6, g3, g4, g5, g6] at sg sg' Du Dv k1 k2 g g' ⊢
    have x1 := hx (P := -p) (by omega) (by omega : d + 1 ≤ s.n) (by linarith)
    have x2 := hx (P := -p') (by omega) (by omega : d' + 1 ≤ s.n) (by linarith)
    have y1 : 0 ≤ b * -p := mul_nonneg (by linarith) (by linarith)
    have y2 : 0 ≤ b * -p' := mul_nonneg (by linarith) (by linarith)
    have := lemmaH aa hab.a1 hm hm' (show 0 ≤ -p by linarith) (show 0 ≤ -p' by linarith) Du Dv (by linarith) (by linarith) k1
      (by rw [← sub_eq_add_neg, ← sub_eq_add_neg]; exact k2)
    have z1 : (m + b * -p) * (1 + 1 / (d : ℝ)) = m + m / d + b * -p * (1 + 1 / d) := by ring
    have z2 : (m' + b * -p') * (1 + 1 / (d' : ℝ)) = m' + m' / d' + b * -p' * (1 + 1 / d') := by ring
    rw [z1, z2]
    linarith
end Cov

/-! ### Sums at a vertex -/

section Vertex
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {p : V → ℝ} {M N : Matrix V V ℝ}

/-- **(Q)**: `∑_{v ~ u} (1-t)²/D ≤ ∑_{v ~ u} (μ_v + (d_v - 1 - p_v)/d_u)`, `1 - t = 1 + M u v`. -/
lemma QQ (h : Pair G p M N) (u : V) (hd : 0 < G.degree u) {q : ℝ} (hq : 0 < q) (hN : N u u ≤ q) (hM : M u u ≤ q) :
    (∑ v ∈ G.neighborFinset u, (1 + M u v) ^ 2) / q ≤ ∑ v ∈ G.neighborFinset u, (M v v + ((G.degree v : ℝ) - 1 - p v) / G.degree u) := by
  set B := G.neighborFinset u with hB
  have hdc : (B.card : ℝ) = G.degree u := by simp [hB]
  set d : ℝ := (G.degree u : ℝ) with hdd
  have hd0 : 0 < d := by rw [hdd]; exact_mod_cast hd
  set T := ∑ v ∈ B, M u v with hT
  set s2 := ∑ v ∈ B, M u v ^ 2 with hs2
  have a := sum_le_card_trace (psd_sub h.hM u hq hM) B
  simp only [Matrix.sub_apply, Matrix.of_apply, Finset.sum_sub_distrib] at a
  have e1 : ∑ v ∈ B, ∑ w ∈ B, M v u * M w u / q = T ^ 2 / q := by
    rw [hT, sq, Finset.sum_mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun v _ => by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun w _ => by rw [h.Mc v u, h.Mc w u]
  have e2 : ∑ v ∈ B, M v u * M v u / q = s2 / q := by
    rw [hs2, Finset.sum_div]; exact Finset.sum_congr rfl fun v _ => by rw [h.Mc v u]; ring
  rw [e1, e2, hdc] at a
  -- the block sums
  have b : ∑ v ∈ B, ∑ w ∈ B, N v w + ∑ v ∈ B, p v - ∑ v ∈ B, ((G.degree v : ℝ) - 1) ≤ ∑ v ∈ B, ∑ w ∈ B, M v w := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    have huv : G.Adj v u := by have : G.Adj u v := by simpa [hB] using hv
                               exact this.symm
    have huB : u ∉ B := by simp [hB]
    have h1 : ∑ w ∈ B, M v w = ∑ w ∈ B, N v w + p v - ∑ w ∈ B, (if G.Adj v w then (1 : ℝ) else 0) := by
      have : ∑ w ∈ B, M v w = ∑ w ∈ B, (N v w + (if v = w then p v else 0) - if G.Adj v w then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun w _ => by linarith [h.ent v w]
      rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hv]
    have h2 : ∑ w ∈ B, (if G.Adj v w then (1 : ℝ) else 0) + 1 ≤ G.degree v := by
      have e : (G.degree v : ℝ) = ∑ w, if G.Adj v w then (1 : ℝ) else 0 := by
        rw [Finset.sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree]; congr 2; ext; simp
      rw [e]
      have : ∑ w ∈ insert u B, (if G.Adj v w then (1 : ℝ) else 0) = 1 + ∑ w ∈ B, (if G.Adj v w then (1 : ℝ) else 0) := by
        rw [Finset.sum_insert huB, if_pos huv]
      have h3 := Finset.sum_le_univ_sum_of_nonneg (s := insert u B) (f := fun w => if G.Adj v w then (1 : ℝ) else 0) fun _ => by
        split_ifs <;> norm_num
      rw [this] at h3; linarith
    linarith
  have c : (d + T) ^ 2 / q ≤ ∑ v ∈ B, ∑ w ∈ B, N v w := by
    have h1 := cs h.hN u hq hN (fun v => if v ∈ B then 1 else 0)
    have e : ∑ v, N v u * (if v ∈ B then (1:ℝ) else 0) = d + T := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter, hT]
      rw [← hdc, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v hv => by rw [h.Nc v u, h.adj (by simpa [hB] using hv)]; simp
    have e' : ∑ v, ∑ w, (if v ∈ B then (1:ℝ) else 0) * N v w * (if w ∈ B then 1 else 0) = ∑ v ∈ B, ∑ w ∈ B, N v w := by simp
    rwa [e, e'] at h1
  have e3 : ∑ v ∈ B, (1 + M u v) ^ 2 = d + 2 * T + s2 := by
    rw [Finset.sum_congr rfl fun v _ => show (1 + M u v) ^ 2 = 1 + 2 * M u v + M u v ^ 2 by ring]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; simp [hT, hs2, ← hdc]
  have e4 : ∑ v ∈ B, (M v v + ((G.degree v : ℝ) - 1 - p v) / d) = (d * ∑ v ∈ B, M v v + ∑ v ∈ B, ((G.degree v : ℝ) - 1) - ∑ v ∈ B, p v) / d := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib]; field_simp; ring
  rw [e3, e4, le_div_iff₀ hd0]
  have e5 : (d + 2 * T + s2) / q * d = (d + T) ^ 2 / q - T ^ 2 / q + d * (s2 / q) := by ring
  rw [e5]
  rw [mul_sub] at a
  linarith

/-- (K), (R), (Q), (R') at the vertex `u`, with multipliers. -/
lemma vertex_sum (h : Pair G p M N) (u : V) (hd : 0 < G.degree u) (a b Q : ℝ) (c : Cell) (m : ℝ)
    (hm : 0 ≤ m) (hmu : M u u = muR c (p u) m) (hnu : N u u = nuR c (p u) m) (hsg : if c.pos then 0 ≤ p u else p u ≤ 0) (D0 : 0 < m + apR c (p u))
    (hka1 : kaR Q c (p u) ≤ 1) (hla : 0 ≤ laR Q c (p u) m) (hq : 0 ≤ qR Q c (p u) m)
    (hr : 0 ≤ rR Q c (p u)) (hr0 : c.pos = true → rR Q c (p u) = 0) :
    ∑ v ∈ G.neighborFinset u, eR a b Q c (p u) m (G.degree u) (G.degree v) (M v v) (N v v) (p v) (-M u v)
    ≤ (G.degree u + 1) * GR b c (p u) m - a * G.degree u + (∑ w ∈ far G u, M u w ^ 2) / (m + apR c (p u)) := by
  set d : ℝ := (G.degree u : ℝ) with hdd
  have d0 : 0 < d := by rw [hdd]; exact_mod_cast hd
  set x := apR c (p u) with hx
  have x0 : 0 ≤ x := by
    rw [hx]; unfold apR; split_ifs at hsg ⊢ <;> linarith
  set D := m + x with hD
  have hprod : M u u * N u u = m * D := by
    rw [hmu, hnu, hD, hx]; unfold muR nuR apR; split_ifs <;> ring
  have hNle : N u u ≤ D := by rw [hnu, hD, hx]; unfold nuR apR; split_ifs at hsg ⊢ <;> linarith
  have hMle : M u u ≤ D := by rw [hmu, hD, hx]; unfold muR apR; split_ifs at hsg ⊢ <;> linarith
  set S0 := ∑ v ∈ G.neighborFinset u, (-M u v) * (1 - -M u v) with hS0
  set ξ := ∑ w ∈ far G u, M u w ^ 2 with hξ
  have ξ0 : 0 ≤ ξ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrow : S0 = m * D + ξ := by
    rw [← hprod, ← h.row u, hS0]; exact Finset.sum_congr rfl fun v _ => by ring
  set S1 := ∑ v ∈ G.neighborFinset u, (N v v + p v / d) with hS1
  set S2 := ∑ v ∈ G.neighborFinset u, (-M u v) ^ 2 with hS2
  set S3 := ∑ v ∈ G.neighborFinset u, (-M u v) with hS3
  set S4 := ∑ v ∈ G.neighborFinset u, (M v v + ((G.degree v : ℝ) - 1 - p v) / d) with hS4
  set S5 := ∑ v ∈ G.neighborFinset u, (1 - -M u v) ^ 2 with hS5
  have eS2 : ∑ v ∈ G.neighborFinset u, M u v ^ 2 = S2 := Finset.sum_congr rfl fun v _ => by ring
  have eS3 : (∑ v ∈ G.neighborFinset u, M u v) ^ 2 = S3 ^ 2 := by rw [hS3, Finset.sum_neg_distrib, neg_sq]
  have R1 : S2 / D ≤ S1 := by
    have := h.RR u hd D0 D0 hNle hMle
    rw [eS2, eS3] at this
    refine le_trans (le_of_eq ?_) this
    field_simp; ring
  have Q1 : S5 / D ≤ S4 := by
    have := QQ h u hd D0 hNle hMle
    have e : S5 = ∑ v ∈ G.neighborFinset u, (1 + M u v) ^ 2 := Finset.sum_congr rfl fun v _ => by ring
    rw [e]; exact this
  set s := (c.s : ℝ) / Q
  have R2 : c.pos = false → 0 ≤ m * S1 - m * S2 / D - x / D * (2 * s * S3 - s ^ 2 * d) := by
    intro hk
    have cs3 : 2 * s * S3 - s ^ 2 * d ≤ S3 ^ 2 / d := by
      rw [le_div_iff₀ d0]; nlinarith [sq_nonneg (S3 - s * d)]
    have hM' : M u u = m := by rw [hmu, muR, hk]; simp
    rcases hm.eq_or_lt with h0 | hpos
    · have t0 : S3 = 0 := Finset.sum_eq_zero fun v _ => by
        have := minor h.hM u v
        rw [hM', ← h0, zero_mul] at this
        have : M u v = 0 := by nlinarith [sq_nonneg (M u v)]
        rw [this, neg_zero]
      rw [t0]
      have e : m * S1 - m * S2 / D - x / D * (2 * s * 0 - s ^ 2 * d) = m * (S1 - S2 / D) + x / D * (s ^ 2 * d) := by ring
      rw [e]; exact add_nonneg (mul_nonneg hm (sub_nonneg.2 R1)) (by positivity)
    · have e := h.RR u hd D0 hpos hNle hM'.le
      rw [eS2, eS3] at e
      have e' := mul_le_mul_of_nonneg_left e hm
      have : m * ((S2 - S3 ^ 2 / d) / D + S3 ^ 2 / (d * m)) = m * S2 / D + x / D * (S3 ^ 2 / d) := by
        rw [hD] at D0 ⊢
        field_simp; ring
      rw [this] at e'
      have := mul_le_mul_of_nonneg_left cs3 (show 0 ≤ x / D by positivity)
      linarith
  have T1 : 0 ≤ rR Q c (p u) * (m * S1 - m * S2 / D - x / D * (2 * s * S3 - s ^ 2 * d)) := by
    cases hk : c.pos
    · exact mul_nonneg hr (R2 hk)
    · rw [hr0 hk, zero_mul]
  set ka := kaR Q c (p u)
  set la := laR Q c (p u) m
  set q := qR Q c (p u) m
  set r := rR Q c (p u)
  set g := GR b c (p u) m
  have key : ∑ v ∈ G.neighborFinset u, eR a b Q c (p u) m d (G.degree v) (M v v) (N v v) (p v) (-M u v)
      = d * (g * (1 + 1 / d) - a - ka * (m / d) - r * (x / D) * s ^ 2) + ka / D * S0 - (la + r * m) * S1 + (la + r * m) / D * S2
        - q * S4 + q / D * S5 + r * (x / D) * (2 * s) * S3 := by
    have hcard : d * (g * (1 + 1 / d) - a - ka * (m / d) - r * (x / D) * s ^ 2)
        = ∑ v ∈ G.neighborFinset u, (g * (1 + 1 / d) - a - ka * (m / d) - r * (x / D) * s ^ 2) := by
      rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    rw [hcard, hS0, hS1, hS2, hS3, hS4, hS5]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold eR
    simp only
    ring
  rw [key, hrow]
  have L1 := mul_nonneg hla (sub_nonneg.2 R1)
  have L3 := mul_nonneg hq (sub_nonneg.2 Q1)
  have L2 := mul_nonneg (sub_nonneg.2 hka1) (show 0 ≤ ξ / D by positivity)
  have em : ka / D * (m * D + ξ) = ka * m + ka * (ξ / D) := by field_simp
  have e1 : d * (g * (1 + 1 / d) - a - ka * (m / d) - r * (x / D) * s ^ 2) = (d + 1) * g - a * d - ka * m - r * (x / D) * s ^ 2 * d := by
    field_simp
  rw [em, e1]
  have q1 : la * (S1 - S2 / D) = la * S1 - la / D * S2 := by ring
  have q2 : (la + r * m) / D * S2 = la / D * S2 + r * (m * S2 / D) := by ring
  have q3 : q * (S4 - S5 / D) = q * S4 - q / D * S5 := by ring
  rw [q1] at L1
  rw [q3] at L3
  rw [q2]
  linarith
end Vertex
end Bdg
