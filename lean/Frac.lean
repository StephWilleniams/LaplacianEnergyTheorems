/- The inequality (L) for one strip: `tr (diagonal p - A)^+ ≥ (4/5) τ + b tr p` if all `p v ∈ ℤ - φ`. -/
import Edge2Real
import MatrixFacts

open Finset Matrix
open Kron LapEnergy

universe u

namespace Edge2

/-! ### The certificate gives (EI) -/

lemma okRowAux_sound {s : Strip} {x : St} : ∀ {l : List St} {ts : List Tree}, okRowAux s x l ts = true →
    ∀ y ∈ l, ∃ T, okPair s x.1 y.1 x.2 y.2 T = true
  | [], _, _, y, hy => by simp at hy
  | _ :: _, [], h, _, _ => by simp [okRowAux] at h
  | z :: l, t :: ts, h, y, hy => by
    simp only [okRowAux, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨t, h.1⟩
    · exact okRowAux_sound h.2 y hy

lemma pair_ok {s : Strip} (hs : Good s) {x y : St} (hx : x ∈ states s) (hy : y ∈ states s) :
    (∃ T, okPair s x.1 y.1 x.2 y.2 T = true) ∨ (∃ T, okPair s y.1 x.1 y.2 x.2 T = true) := by
  have key : ∀ i j (hi : i < (states s).length) (hj : j < (states s).length), i ≤ j →
      ∃ T, okPair s (states s)[i].1 (states s)[j].1 (states s)[i].2 (states s)[j].2 T = true := by
    intro i j hi hj hij
    obtain ⟨ts, h⟩ := hs.rows i hi
    rw [List.drop_eq_getElem_cons hi] at h
    refine okRowAux_sound h _ ?_
    rw [← List.drop_eq_getElem_cons hi, List.mem_iff_getElem]
    exact ⟨j - i, by simp; omega, by simp [Nat.add_sub_cancel' hij]⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
  rcases le_total i j with h | h
  · exact Or.inl (key i j hi hj h)
  · exact Or.inr (key j i hj hi h)

/-- The side conditions, over the reals. -/
structure SC (s : Strip) (φ : ℝ) : Prop where
  W0 : 0 < s.W
  U0 : (0 : ℝ) < s.U
  d0 : 0 < s.phi.d
  lu : s.phi.l < s.phi.u
  p1 : 9 / 32 ≤ φ
  p2 : φ ≤ 1 / 2
  b1 : (1 : ℝ) / 2 ≤ (s.B : ℝ) / 1000
  b2 : (s.B : ℝ) / 1000 ≤ 7 / 10
  c1 : 4 / 5 ≤ (s.B : ℝ) / 1000 * (1 + φ)
  c1' : 4 / 5 ≤ (1 - (s.B : ℝ) / 1000) * (3 - φ)
  c2 : ((s.B : ℝ) / 1000 - 1 / 2) * (3 - 2 * φ) ≤ 27 / 85
  c4 : 4 / 5 + (s.B : ℝ) / 1000 * (2 - φ) ≤ 2
  cells : ∀ c ∈ s.cells, cellOK s c = true
  /-- every admissible state lies in a cell -/
  cover : ∀ (k cl : ℕ) (m : ℝ), k ≤ 2 → cl ≤ 1 → 0 ≤ m →
    m + (if k = 0 then (s.B : ℝ) / 1000 * φ else (1 - (s.B : ℝ) / 1000) * (k - φ)) ≤ 4 / 5 →
    ∃ c ∈ s.cells, c.k = k ∧ c.cl = cl ∧ (c.x0 : ℝ) ≤ m * s.U ∧ m * s.U ≤ c.x1

lemma cov_sound (k cl : ℕ) (x : ℝ) : ∀ (l : List Cell) (cur : ℤ), x ≤ (cov k cl cur l : ℤ) →
    x ≤ cur ∨ ∃ c ∈ l, c.k = k ∧ c.cl = cl ∧ (c.x0 : ℝ) ≤ x ∧ x ≤ c.x1
  | [], cur, h => Or.inl h
  | c :: l, cur, h => by
    rw [cov] at h
    split_ifs at h with hc
    · rcases cov_sound k cl x l _ h with h' | ⟨c', hc', h'⟩
      · by_cases hx : x ≤ cur
        · exact Or.inl hx
        · refine Or.inr ⟨c, by simp, hc.1, hc.2.1, ?_, ?_⟩
          · have : (c.x0 : ℝ) ≤ cur := by exact_mod_cast hc.2.2
            linarith
          · push_cast at h'
            rcases le_max_iff.1 h' with h' | h'
            · exact absurd h' hx
            · exact h'
      · exact Or.inr ⟨c', by simp [hc'], h'⟩
    · rcases cov_sound k cl x l _ h with h' | ⟨c', hc', h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨c', by simp [hc'], h'⟩

lemma sc_of_static {s : Strip} (h : static s = true) {φ : ℝ} (hφ : InI φ s.phi) : SC s φ := by
  simp only [static, Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, and_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14, h15⟩ := h
  obtain ⟨q1, q2⟩ := hφ
  have d0 : (0 : ℝ) < s.phi.d := by exact_mod_cast h1
  have U0 : (0 : ℝ) < s.U := by exact_mod_cast h5
  have r3 : (9 : ℝ) * s.phi.d ≤ 32 * s.phi.l := by exact_mod_cast h3
  have r4 : (2 : ℝ) * s.phi.u ≤ s.phi.d := by exact_mod_cast h4
  have r7 : (500 : ℝ) ≤ s.B := by exact_mod_cast h7
  have r8 : (s.B : ℝ) ≤ 700 := by exact_mod_cast h8
  have r9 : (800 : ℝ) * s.phi.d ≤ s.B * (s.phi.d + s.phi.l) := by exact_mod_cast h9
  have r10 : (800 : ℝ) * s.phi.d ≤ (1000 - s.B) * (3 * s.phi.d - s.phi.u) := by exact_mod_cast h10
  have r11 : (85 : ℝ) * (s.B - 500) * (3 * s.phi.d - 2 * s.phi.l) ≤ 27000 * s.phi.d := by exact_mod_cast h11
  have r12 : (800 : ℝ) * s.phi.d + s.B * (2 * s.phi.d - s.phi.l) ≤ 2000 * s.phi.d := by exact_mod_cast h12
  set d : ℝ := (s.phi.d : ℝ) with hdd
  set b : ℝ := (s.B : ℝ) / 1000 with hb
  have hB : (s.B : ℝ) = 1000 * b := by rw [hb]; ring
  rw [hB] at r7 r8 r9 r10 r11 r12
  have canc : ∀ {x y : ℝ}, x * d ≤ y * d → x ≤ y := fun h => le_of_mul_le_mul_right h d0
  have b0 : 0 ≤ b := by linarith
  have b1' : 0 ≤ 1 - b := by linarith
  have m1 := mul_le_mul_of_nonneg_left q1 b0
  have m2 := mul_le_mul_of_nonneg_left q2 b1'
  have m3 := mul_le_mul_of_nonneg_left q1 (show 0 ≤ b - 1 / 2 by linarith)
  have x1 : 4 / 5 ≤ b * (1 + φ) := canc (by linarith)
  have x2 : 4 / 5 ≤ (1 - b) * (3 - φ) := canc (by linarith)
  have x3 : (b - 1 / 2) * (3 - 2 * φ) ≤ 27 / 85 := canc (by linarith)
  have x4 : 4 / 5 + b * (2 - φ) ≤ 2 := canc (by linarith)
  refine ⟨h6, U0, h1, h2, canc (by linarith), canc (by linarith), by linarith, by linarith, x1, x2, x3, x4, fun c hc => List.all_eq_true.1 h13 c hc, ?_⟩
  -- covering
  have main : ∀ k cl : ℕ, (s.cells.any fun c => decide (c.k = k ∧ c.cl = cl ∧ c.x0 ≤ 0 ∧ 0 ≤ c.x1)) = true → ∀ T : ℝ,
      T ≤ (cov k cl 0 s.cells : ℤ) → ∀ m : ℝ, 0 ≤ m → m * s.U ≤ T →
      ∃ c ∈ s.cells, c.k = k ∧ c.cl = cl ∧ (c.x0 : ℝ) ≤ m * s.U ∧ m * s.U ≤ c.x1 := by
    intro k cl ha T hT m hm hmT
    rcases cov_sound k cl (m * s.U) s.cells 0 (hmT.trans hT) with h | h
    · obtain ⟨c, hc, h'⟩ := List.any_eq_true.1 ha
      have h' := of_decide_eq_true h'
      have e : m * s.U = 0 := le_antisymm (by simpa using h) (by positivity)
      exact ⟨c, hc, h'.1, h'.2.1, by rw [e]; exact_mod_cast h'.2.2.1, by rw [e]; exact_mod_cast h'.2.2.2⟩
    · exact h
  have cl2 : ∀ cl ≤ 1, _ := fun cl hcl => show (((((s.cells.any fun c => decide (c.k = 0 ∧ c.cl = cl ∧ c.x0 ≤ 0 ∧ 0 ≤ c.x1)) = true ∧
      (s.cells.any fun c => decide (c.k = 1 ∧ c.cl = cl ∧ c.x0 ≤ 0 ∧ 0 ≤ c.x1)) = true) ∧
      (s.cells.any fun c => decide (c.k = 2 ∧ c.cl = cl ∧ c.x0 ≤ 0 ∧ 0 ≤ c.x1)) = true) ∧
      (s.U : ℤ) * (800 * s.phi.d - s.B * s.phi.l) ≤ cov 0 cl 0 s.cells * (1000 * s.phi.d)) ∧
      (s.U : ℤ) * (800 * s.phi.d - (1000 - s.B) * (s.phi.d - s.phi.u)) ≤ cov 1 cl 0 s.cells * (1000 * s.phi.d)) ∧
      (s.U : ℤ) * (800 * s.phi.d - (1000 - s.B) * (2 * s.phi.d - s.phi.u)) ≤ cov 2 cl 0 s.cells * (1000 * s.phi.d) by
    interval_cases cl
    · exact h14
    · exact h15
  intro k cl m hk hcl hm hG
  obtain ⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, f0⟩, f1⟩, f2⟩ := cl2 cl hcl
  have f0 : (s.U : ℝ) * (800 * d - s.B * s.phi.l) ≤ (cov 0 cl 0 s.cells : ℤ) * (1000 * d) := by
    have := (Int.cast_le (R := ℝ)).2 f0; push_cast at this; exact this
  have f1 : (s.U : ℝ) * (800 * d - (1000 - s.B) * (d - s.phi.u)) ≤ (cov 1 cl 0 s.cells : ℤ) * (1000 * d) := by
    have := (Int.cast_le (R := ℝ)).2 f1; push_cast at this; exact this
  have f2 : (s.U : ℝ) * (800 * d - (1000 - s.B) * (2 * d - s.phi.u)) ≤ (cov 2 cl 0 s.cells : ℤ) * (1000 * d) := by
    have := (Int.cast_le (R := ℝ)).2 f2; push_cast at this; exact this
  rw [hB] at f0 f1 f2
  have fin : ∀ (T Y : ℝ), (s.U : ℝ) * (1000 * Y) ≤ T * (1000 * d) → m * d ≤ Y → m * s.U ≤ T := by
    intro T Y h1 h2
    have := mul_le_mul_of_nonneg_left h2 U0.le
    exact canc (by linarith)
  rw [← hb] at hG
  have hGd := mul_le_mul_of_nonneg_right hG d0.le
  interval_cases k
  · refine main 0 cl g0 _ (le_refl _) m hm (fin _ (4 / 5 * d - b * s.phi.l) (by linarith) ?_)
    simp only [if_true] at hGd
    linarith
  · refine main 1 cl g1 _ (le_refl _) m hm (fin _ (4 / 5 * d - (1 - b) * (d - s.phi.u)) (by linarith) ?_)
    simp only [one_ne_zero, if_false, Nat.cast_one] at hGd
    linarith
  · refine main 2 cl g2 _ (le_refl _) m hm (fin _ (4 / 5 * d - (1 - b) * (2 * d - s.phi.u)) (by linarith) ?_)
    simp only [OfNat.ofNat_ne_zero, if_false, Nat.cast_ofNat] at hGd
    linarith

/-- (EI) for x = 1/degree at the end points. -/
lemma EI0 {s : Strip} (hs : Good s) {φ : ℝ} (hφ : InI φ s.phi) {x y : St} (hx : x ∈ states s) (hy : y ∈ states s)
    {mu mv t : ℝ} (hu : (x.1.x0 : ℝ) ≤ mu * s.U ∧ mu * s.U ≤ x.1.x1) (hv : (y.1.x0 : ℝ) ≤ mv * s.U ∧ mv * s.U ≤ y.1.x1)
    (Du : 0 < mu + apR x.1 φ) (Dv : 0 < mv + apR y.1 φ) (ht : -2 ≤ t ∧ t ≤ 2)
    (h1 : t ^ 2 ≤ muR x.1 φ mu * muR y.1 φ mv) (h2 : (1 - t) ^ 2 ≤ nuR x.1 φ mu * nuR y.1 φ mv)
    (h3 : GR (s.B / 1000) x.1 φ mu ≤ 4 / 5) (h4 : GR (s.B / 1000) y.1 φ mv ≤ 4 / 5) :
    0 ≤ eR (s.B / 1000) x.1 φ mu (x.2 / 6) (nuR y.1 φ mv) (pR y.1 φ) t
      + eR (s.B / 1000) y.1 φ mv (y.2 / 6) (nuR x.1 φ mu) (pR x.1 φ) t + 2 * KR x.1 y.1 mu mv * t ^ 3 := by
  have sc := sc_of_static hs.st hφ
  have mem : ∀ z ∈ states s, z.1 ∈ s.cells := by
    intro z hz
    obtain ⟨c, hc, hz⟩ := List.mem_flatMap.1 hz
    obtain ⟨X, -, rfl⟩ := List.mem_map.1 hz
    exact hc
  have cx : ∀ z ∈ states s, z.1.x0 < z.1.x1 := by
    intro z hz
    have := sc.cells _ (mem z hz)
    simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at this; tauto
  have U0 : 0 < s.U := by exact_mod_cast sc.U0
  have key : ∀ x y : St, x ∈ states s → y ∈ states s → (∃ T, okPair s x.1 y.1 x.2 y.2 T = true) → ∀ mu mv : ℝ,
      (x.1.x0 : ℝ) ≤ mu * s.U ∧ mu * s.U ≤ x.1.x1 → (y.1.x0 : ℝ) ≤ mv * s.U ∧ mv * s.U ≤ y.1.x1 →
      0 < mu + apR x.1 φ → 0 < mv + apR y.1 φ →
      t ^ 2 ≤ muR x.1 φ mu * muR y.1 φ mv → (1 - t) ^ 2 ≤ nuR x.1 φ mu * nuR y.1 φ mv →
      GR (s.B / 1000) x.1 φ mu ≤ 4 / 5 → GR (s.B / 1000) y.1 φ mv ≤ 4 / 5 →
      0 ≤ eR (s.B / 1000) x.1 φ mu (x.2 / 6) (nuR y.1 φ mv) (pR y.1 φ) t
        + eR (s.B / 1000) y.1 φ mv (y.2 / 6) (nuR x.1 φ mu) (pR x.1 φ) t + 2 * KR x.1 y.1 mu mv * t ^ 3 := by
    rintro x y hx hy ⟨T, hT⟩ mu mv hu hv Du Dv h1 h2 h3 h4
    obtain ⟨y1, y2, y3, y4, p1, p2, p3, p4, hF⟩ := chk_sound sc.W0 T hT ⟨sc.d0, sc.lu⟩ ⟨U0, cx x hx⟩ ⟨U0, cx y hy⟩
      ⟨one_pos, by norm_num⟩ hφ hu hv (t := t) ⟨by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩
    rw [F1_eq _ _ _ _ _ _ _ _ _ _ _ _ _ Du.ne' Dv.ne'] at hF
    have hF := nonneg_of_mul_nonneg_right hF (by norm_num)
    have z1 := mul_nonneg p1 (sub_nonneg.2 h1)
    have z2 := mul_nonneg p2 (sub_nonneg.2 h2)
    have z3 := mul_nonneg p3 (sub_nonneg.2 h3)
    have z4 := mul_nonneg p4 (sub_nonneg.2 h4)
    refine nonneg_of_mul_nonneg_right (a := (mu + apR x.1 φ) * (mv + apR y.1 φ)) ?_ (mul_pos Du Dv)
    linarith
  rcases pair_ok hs hx hy with h | h
  · exact key x y hx hy h mu mv hu hv Du Dv h1 h2 h3 h4
  · have := key y x hy hx h mv mu hv hu Dv Du (by rwa [mul_comm]) (by rwa [mul_comm]) h4 h3
    have e : KR y.1 x.1 mv mu = KR x.1 y.1 mu mv := by
      simp only [KR]
      rw [dotW_comm Prod.fst Prod.fst, dotW_comm Prod.snd Prod.fst y.1.w, dotW_comm Prod.fst Prod.snd y.1.w,
        dotW_comm Prod.snd Prod.snd]; ring
    rw [e] at this; linarith

lemma eR_affine (b : ℝ) (C : Cell) (φ m x νv pv t : ℝ) :
    eR b C φ m x νv pv t = (1 - 3 * x) * eR b C φ m 0 νv pv t + 3 * x * eR b C φ m (1 / 3) νv pv t := by
  unfold eR; ring

/-- (EI) for all degrees `≥ 2`. -/
lemma EI {s : Strip} (hs : Good s) {φ : ℝ} (hφ : InI φ s.phi) {c c' : Cell} (hc : c ∈ s.cells) (hc' : c' ∈ s.cells)
    {mu mv t xu xv : ℝ} (hxu : (c.cl = 0 ∧ xu = 1 / 2) ∨ (c.cl ≠ 0 ∧ 0 ≤ xu ∧ xu ≤ 1 / 3))
    (hxv : (c'.cl = 0 ∧ xv = 1 / 2) ∨ (c'.cl ≠ 0 ∧ 0 ≤ xv ∧ xv ≤ 1 / 3))
    (hu : (c.x0 : ℝ) ≤ mu * s.U ∧ mu * s.U ≤ c.x1) (hv : (c'.x0 : ℝ) ≤ mv * s.U ∧ mv * s.U ≤ c'.x1)
    (Du : 0 < mu + apR c φ) (Dv : 0 < mv + apR c' φ) (ht : -2 ≤ t ∧ t ≤ 2)
    (h1 : t ^ 2 ≤ muR c φ mu * muR c' φ mv) (h2 : (1 - t) ^ 2 ≤ nuR c φ mu * nuR c' φ mv)
    (h3 : GR (s.B / 1000) c φ mu ≤ 4 / 5) (h4 : GR (s.B / 1000) c' φ mv ≤ 4 / 5) :
    0 ≤ eR (s.B / 1000) c φ mu xu (nuR c' φ mv) (pR c' φ) t
      + eR (s.B / 1000) c' φ mv xv (nuR c φ mu) (pR c φ) t + 2 * KR c c' mu mv * t ^ 3 := by
  have base : ∀ X ∈ Xs c.cl, ∀ X' ∈ Xs c'.cl, 0 ≤ eR (s.B / 1000) c φ mu ((X : ℤ) / 6) (nuR c' φ mv) (pR c' φ) t
      + eR (s.B / 1000) c' φ mv ((X' : ℤ) / 6) (nuR c φ mu) (pR c φ) t + 2 * KR c c' mu mv * t ^ 3 := by
    intro X hX X' hX'
    have m1 : (c, X) ∈ states s := List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨X, hX, rfl⟩⟩
    have m2 : (c', X') ∈ states s := List.mem_flatMap.2 ⟨c', hc', List.mem_map.2 ⟨X', hX', rfl⟩⟩
    exact EI0 hs hφ m1 m2 hu hv Du Dv ht h1 h2 h3 h4
  -- first the degree of v
  have step : ∀ X ∈ Xs c.cl, 0 ≤ eR (s.B / 1000) c φ mu ((X : ℤ) / 6) (nuR c' φ mv) (pR c' φ) t
      + eR (s.B / 1000) c' φ mv xv (nuR c φ mu) (pR c φ) t + 2 * KR c c' mu mv * t ^ 3 := by
    intro X hX
    rcases hxv with ⟨h, rfl⟩ | ⟨h, h0, h5⟩
    · have := base X hX 3 (by simp [Xs, h])
      norm_num at this ⊢; linarith
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h
      have a := base X hX 2 (by simp [Xs, hn])
      have a' := base X hX 0 (by simp [Xs, hn])
      rw [eR_affine _ c' φ mv xv]
      norm_num at a a' ⊢
      nlinarith [mul_nonneg h0 a, mul_nonneg (show 0 ≤ 1 - 3 * xv by linarith) a']
  rcases hxu with ⟨h, rfl⟩ | ⟨h, h0, h5⟩
  · have := step 3 (by simp [Xs, h])
    norm_num at this ⊢; linarith
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h
    have a := step 2 (by simp [Xs, hn])
    have a' := step 0 (by simp [Xs, hn])
    rw [eR_affine _ c φ mu xu]
    norm_num at a a' ⊢
    nlinarith [mul_nonneg h0 a, mul_nonneg (show 0 ≤ 1 - 3 * xu by linarith) a']

end Edge2
