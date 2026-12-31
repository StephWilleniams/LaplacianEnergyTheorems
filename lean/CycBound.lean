/- Labelled cycles: the trace norm of `diag(k_i - c) - A(C_m)` is at least `2 τ(C_m)`, except for `C₅` with all labels 2. -/
import CycTools

open Matrix Finset LapEnergy

namespace Cyc

lemma X_congr {n : ℕ} {cyc : Bool} {p p' : ℕ → ℝ} (h : ∀ i < n, p i = p' i) : X n cyc p = X n cyc p' := by
  ext i j; simp only [X, Matrix.of_apply]; rw [h i i.2]

/-- perfect matching of consecutive vertices -/
lemma tn_even {n : ℕ} (cyc : Bool) (p : ℕ → ℝ) (hn : Even n) : (n : ℝ) ≤ tn (X n cyc p) := by
  let σ : Fin n → Fin n := fun i => if h : i.val % 2 = 0 then ⟨i + 1, by obtain ⟨r, hr⟩ := hn; have := i.2; omega⟩ else ⟨i - 1, by have := i.2; omega⟩
  have ne : ∀ v, σ v ≠ v := by intro v h; have := congrArg Fin.val h; simp only [σ] at this; split_ifs at this <;> simp at this <;> omega
  have := tn_match (X_herm n cyc p) σ (fun v => by
      apply Fin.ext; simp only [σ]
      by_cases h : v.val % 2 = 0
      · have h' : ¬ (v.val + 1) % 2 = 0 := by omega
        simp [h, h']
      · have h' : (v.val - 1) % 2 = 0 := by omega
        simp [h, h']; omega) (fun v h => by
      simp only [X, Matrix.of_apply]
      rw [if_neg (Ne.symm h), if_pos, zero_sub]
      rw [con_iff]; simp only [σ]; split_ifs with h
      · left; rfl
      · right; left; show v.val - 1 + 1 = v.val; omega)
  simp only [ne, if_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
  exact this

lemma con_self {n : ℕ} {cyc : Bool} (h : cyc = true → 3 ≤ n) (i : ℕ) : con n cyc i i = false := by
  rw [← Bool.not_eq_true, con_iff]
  rintro (h' | h' | ⟨h0, h'⟩)
  · omega
  · omega
  · have := h h0; omega

/-- the last vertex is not matched -/
lemma tn_odd {n : ℕ} (cyc : Bool) (hc : cyc = true → 3 ≤ n) (p : ℕ → ℝ) (hn : Odd n) : (n : ℝ) - 1 + p (n - 1) ≤ tn (X n cyc p) := by
  obtain ⟨r, rfl⟩ := hn
  let σ : Fin (2 * r + 1) → Fin (2 * r + 1) := fun i => if h : i.val = 2 * r then i else if h : i.val % 2 = 0 then ⟨i + 1, by have := i.2; omega⟩ else ⟨i - 1, by have := i.2; omega⟩
  have fix : ∀ v, σ v = v ↔ v = Fin.last (2 * r) := by
    intro v
    simp only [σ, Fin.ext_iff, Fin.val_last]
    split_ifs with h h'
    · simp [h]
    · simp [h]
    · simp only [h, iff_false]; omega
  have := tn_match (X_herm _ cyc p) σ (fun v => by
      apply Fin.ext; simp only [σ]
      by_cases h0 : v.val = 2 * r
      · simp [h0]
      by_cases h : v.val % 2 = 0
      · have h' : ¬ (v.val + 1) % 2 = 0 := by omega
        have h2 : ¬ v.val + 1 = 2 * r := by omega
        simp [h, h', h0, h2]
      · have h' : (v.val - 1) % 2 = 0 := by omega
        have h2 : ¬ v.val - 1 = 2 * r := by omega
        simp [h, h', h0, h2]; omega) (fun v h => by
      simp only [X, Matrix.of_apply]
      rw [if_neg (Ne.symm h), if_pos, zero_sub]
      have hv : ¬ v.val = 2 * r := fun e => h ((fix v).2 (Fin.ext e))
      rw [con_iff]; simp only [σ, hv, dif_neg, not_false_eq_true]; split_ifs with h
      · left; rfl
      · right; left; show v.val - 1 + 1 = v.val; omega)
  refine le_trans (le_of_eq ?_) this
  rw [← Finset.add_sum_erase _ _ (mem_univ (Fin.last (2 * r))), if_pos ((fix _).2 rfl), Finset.sum_congr rfl fun v hv => if_neg (fun h => (Finset.ne_of_mem_erase hv) ((fix v).1 h))]
  have e : X (2 * r + 1) cyc p (Fin.last (2 * r)) (Fin.last (2 * r)) = p (2 * r) := by
    simp only [X, Matrix.of_apply, if_true, con_self hc]; simp
  rw [e, Finset.sum_const, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]
  simp; ring

/-- cyclic shift -/
lemma tn_rot {n : ℕ} (hn : 0 < n) (p : ℕ → ℝ) (s : ℕ) : tn (X n true fun i => p ((i + s) % n)) = tn (X n true p) := by
  haveI : NeZero n := ⟨hn.ne'⟩
  let e : Fin n ≃ Fin n := Equiv.addRight (Fin.ofNat n s)
  have he : ∀ i : Fin n, (e i).val = (i.val + s) % n := fun i => by simp [e, Fin.val_add, Fin.ofNat]
  rw [← tn_submatrix (X_herm n true p) e]; congr 1
  ext i j
  simp only [X, Matrix.of_apply, Matrix.submatrix_apply, he, e.injective.eq_iff]
  congr 1
  have key : con n true i j = con n true ((i + s) % n) ((j + s) % n) := by
    have c : ∀ a b : Fin n, con n true a b = true ↔ (a.val + 1) % n = b ∨ (b.val + 1) % n = a := by
      intro a b
      have ha := a.2; have hb := b.2
      rw [con_iff]
      have hm : ∀ x < n, (x + 1 < n ∧ (x + 1) % n = x + 1) ∨ (x + 1 = n ∧ (x + 1) % n = 0) := by
        intro x hx
        rcases Nat.lt_or_ge (x + 1) n with h | h
        · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
        · have e : x + 1 = n := by omega
          exact Or.inr ⟨e, by rw [e, Nat.mod_self]⟩
      have h1 := hm a ha
      have h2 := hm b hb
      generalize (a.val + 1) % n = x at *
      generalize (b.val + 1) % n = y at *
      generalize a.val = a' at *
      generalize b.val = b' at *
      simp only [true_and]; omega
    have c' : ∀ a b : Fin n, con n true a b = true ↔ a + 1 = b ∨ b + 1 = a := by
      intro a b; rw [c]; simp only [Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    rw [← he, ← he, Bool.eq_iff_iff, c', c']
    simp only [e, Equiv.coe_addRight]
    constructor
    · rintro (h | h)
      · left; rw [← h]; abel
      · right; rw [← h]; abel
    · rintro (h | h)
      · left; have : i + 1 + Fin.ofNat n s = j + Fin.ofNat n s := by rw [← h]; abel
        exact add_right_cancel this
      · right; have : j + 1 + Fin.ofNat n s = i + Fin.ofNat n s := by rw [← h]; abel
        exact add_right_cancel this
  rw [key]

/-- the reflection `I - (2/n) J` -/
lemma tn_J {n : ℕ} (hn : 3 ≤ n) (p : ℕ → ℝ) : (n - 2 : ℝ) * ∑ i : Fin n, p i + 4 * n ≤ n * tn (X n true p) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (if i = j then (n : ℝ) else 0) - 2
  have hS : S.IsHermitian := by ext i j; simp [S, eq_comm]
  have h2 : S * S = ((n : ℝ) ^ 2) • 1 := by
    ext i j
    rw [Matrix.mul_apply]
    have : ∀ k, S i k * S k j = (if i = k then (if k = j then (n : ℝ) ^ 2 else 0) else 0) - 2 * (if i = k then (n : ℝ) else 0) - 2 * (if k = j then (n : ℝ) else 0) + 4 := by
      intro k; simp only [S, Matrix.of_apply]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  have T := tn_refl (X_herm n true p) hS n0 h2
  refine le_trans (le_of_eq ?_) T
  haveI : NeZero n := ⟨by omega⟩
  have row : ∀ i : Fin n, ∑ j : Fin n, (if con n true i j then (1 : ℝ) else 0) = 2 := by
    intro i
    have hi := i.2
    let a : Fin n := if h : i.val + 1 < n then ⟨i + 1, h⟩ else ⟨0, by omega⟩
    let b : Fin n := if h : i.val = 0 then ⟨n - 1, by omega⟩ else ⟨i - 1, by omega⟩
    have hab : a ≠ b := by
      intro h; have := congrArg Fin.val h; simp only [a, b] at this; split_ifs at this <;> simp at this <;> omega
    have : ∀ j : Fin n, (if con n true i j then (1 : ℝ) else 0) = (if j = a then 1 else 0) + if j = b then 1 else 0 := by
      intro j
      have hj := j.2
      have e : con n true i j = true ↔ j = a ∨ j = b := by
        rw [con_iff]; simp only [a, b, Fin.ext_iff, true_and]; split_ifs <;> dsimp only <;> omega
      by_cases h1 : j = a
      · rw [if_pos (e.2 (Or.inl h1)), if_pos h1, if_neg (by rw [h1]; exact hab)]; norm_num
      · by_cases h2 : j = b
        · rw [if_pos (e.2 (Or.inr h2)), if_neg h1, if_pos h2]; norm_num
        · rw [if_neg (fun h => (e.1 h).elim h1 h2), if_neg h1, if_neg h2]; norm_num
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib]; simp; norm_num
  have : (X n true p * S).trace = ∑ i : Fin n, ((n - 2 : ℝ) * p i + 4) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have cii : con n true i i = false := con_self (fun _ => hn) i
    rw [Matrix.mul_apply]
    have : ∀ k : Fin n, X n true p i k * S k i = (if i = k then (n - 2 : ℝ) * p i else 0) + 2 * (if con n true i k then (1 : ℝ) else 0) := by
      intro k; simp only [X, S, Matrix.of_apply]
      by_cases h : i = k
      · subst h; rw [cii]; simp; ring
      · simp only [h, Ne.symm h, if_false]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_add_distrib, ← Finset.mul_sum, row]
    simp; norm_num
  rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]; simp; ring

/-- bit pattern -/
lemma exists_pattern (n : ℕ) (z : ℕ → ℕ) (hz : ∀ i < n, z i ≤ 1) : ∃ q < 2 ^ n, ∀ i < n, zb q i = z i := by
  induction n with
  | zero => exact ⟨0, by norm_num, by simp⟩
  | succ n ih =>
    obtain ⟨q, hq, h⟩ := ih fun i hi => hz i (by omega)
    refine ⟨q + 2 ^ n * z n, ?_, fun i hi => ?_⟩
    · have := Nat.mul_le_mul_left (2 ^ n) (hz n (by omega)); rw [pow_succ]; omega
    · unfold zb
      rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ hq]
      rcases Nat.lt_or_ge i n with h1 | h1
      · rw [if_pos h1]; exact h i h1
      · have : i = n := by omega
        subst this
        rw [if_neg (lt_irrefl _), Nat.sub_self]
        have := hz i (by omega)
        interval_cases hh : z i <;> simp

lemma c5_ok {q : ℕ} (h0 : 1 ≤ q) (h1 : q < 32) {δ : ℝ} (d0 : 0 ≤ δ) (d1 : δ < 1) : 6 ≤ tn (X 5 true fun i => δ + zb q i) := by
  have := okRange_sound c5_0 q h0 (by simpa using h1) d0 d1
  push_cast at this; linarith
lemma c7_ok {q : ℕ} (h1 : q < 128) {δ : ℝ} (d0 : 0 ≤ δ) (d1 : δ < 1) : 8 ≤ tn (X 7 true fun i => δ + zb q i) := by
  have : (((8 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * δ) ≤ tn (X 7 true fun i => δ + zb q i) := by
    rcases Nat.lt_or_ge q 32 with h | h
    · exact okRange_sound c7_0 q (by omega) (by simpa using h) d0 d1
    rcases Nat.lt_or_ge q 64 with h' | h'
    · exact okRange_sound c7_1 q h (by simpa using h') d0 d1
    rcases Nat.lt_or_ge q 96 with h | h
    · exact okRange_sound c7_2 q h' (by simpa using h) d0 d1
    · exact okRange_sound c7_3 q h (by simpa using h1) d0 d1
  push_cast at this; linarith
lemma p8_ok {q : ℕ} (h1 : q < 256) {δ : ℝ} (d0 : 0 ≤ δ) (d1 : δ < 1) : 9 - δ ≤ tn (X 8 false fun i => δ + zb q i) := by
  have : (((9 : ℤ) : ℝ) + (((-1) : ℤ) : ℝ) * δ) ≤ tn (X 8 false fun i => δ + zb q i) := by
    obtain ⟨r, hr⟩ : ∃ r, r = q / 32 := ⟨_, rfl⟩
    have : r < 8 := by omega
    interval_cases r
    · exact okRange_sound p8_0 q (by omega) (by simp; omega) d0 d1
    · exact okRange_sound p8_1 q (by omega) (by simp; omega) d0 d1
    · exact okRange_sound p8_2 q (by omega) (by simp; omega) d0 d1
    · exact okRange_sound p8_3 q (by omega) (by simp; omega) d0 d1
    · exact okRange_sound p8_4 q (by omega) (by simp; omega) d0 d1
    · exact okRange_sound p8_5 q (by omega) (by simp; omega) d0 d1
    · exact okRange_sound p8_6 q (by omega) (by simp; omega) d0 d1
    · exact okRange_sound p8_7 q (by omega) (by simp; omega) d0 d1
  push_cast at this; linarith

/-- a path of `s` vertices and the rest of the cycle -/
lemma tn_split {s r : ℕ} (hs : 0 < s) (hr : Odd r) (p : ℕ → ℝ) : tn (X s false p) + ((r : ℝ) - 1 + p (s + r - 1)) ≤ tn (X (s + r) true p) := by
  have r0 : 0 < r := hr.pos
  have h := tn_pinch (X_herm (s + r) true p) (Fin.castAdd r) (Fin.natAdd s) (Fin.castAdd_injective s r) (Fin.natAdd_injective r s)
    (fun i j h => by have := congrArg Fin.val h; simp at this; omega)
  have e1 : (X (s + r) true p).submatrix (Fin.castAdd r) (Fin.castAdd r) = X s false p := by
    ext i j
    simp only [X, Matrix.of_apply, Matrix.submatrix_apply, Fin.ext_iff, Fin.val_castAdd]
    have : con (s + r) true i j = con s false i j := by rw [Bool.eq_iff_iff, con_iff, con_iff]; simp only [true_and, Bool.false_eq_true, false_and, or_false]; omega
    simp only [this]
  have e2 : (X (s + r) true p).submatrix (Fin.natAdd s) (Fin.natAdd s) = X r false fun i => p (s + i) := by
    ext i j
    simp only [X, Matrix.of_apply, Matrix.submatrix_apply, Fin.ext_iff, Fin.val_natAdd]
    have : con (s + r) true (s + i) (s + j) = con r false i j := by rw [Bool.eq_iff_iff, con_iff, con_iff]; simp only [true_and, Bool.false_eq_true, false_and, or_false]; omega
    simp only [this, Nat.add_right_inj]
  rw [e1, e2] at h
  have := tn_odd false (by simp) (fun i => p (s + i)) hr
  try simp only at this
  rw [show s + (r - 1) = s + r - 1 by omega] at this
  linarith

/-- **The cycle bound.** -/
theorem tn_cycle {m : ℕ} (hm : 3 ≤ m) (k : ℕ → ℕ) (hk : ∀ i < m, 2 ≤ k i) {c : ℝ} (c0 : 0 ≤ c) (c2 : c ≤ 2) (h5 : m = 5 → ∃ i < 5, k i ≠ 2) :
    2 * (((m + 1) / 2 : ℕ) : ℝ) ≤ tn (X m true fun i => (k i : ℝ) - c) := by
  have m3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  rcases Nat.even_or_odd m with he | ho
  · refine le_trans (le_of_eq ?_) (tn_even true _ he)
    obtain ⟨r, rfl⟩ := he
    rw [show (r + r + 1) / 2 = r by omega]; push_cast; ring
  have e0 : 2 * (((m + 1) / 2 : ℕ) : ℝ) = m + 1 := by
    obtain ⟨r, rfl⟩ := ho
    rw [show (2 * r + 1 + 1) / 2 = r + 1 by omega]; push_cast; ring
  rw [e0]
  have kr : ∀ i < m, (2 : ℝ) ≤ k i := fun i hi => by exact_mod_cast hk i hi
  have J := tn_J hm fun i => (k i : ℝ) - c
  have m0 : (0 : ℝ) < m := by linarith
  have sum_ge : (m : ℝ) * (2 - c) ≤ ∑ i : Fin m, ((k i : ℝ) - c) := by
    have := Finset.card_nsmul_le_sum (univ : Finset (Fin m)) (fun i => (k i : ℝ) - c) (2 - c) fun i _ => by linarith [kr i i.2]
    simpa using this
  -- δ ≥ 1
  rcases le_total c 1 with hc | hc
  · refine le_of_mul_le_mul_left (le_trans ?_ J) m0
    have := mul_le_mul_of_nonneg_left sum_ge (show (0 : ℝ) ≤ m - 2 by linarith)
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ m - 2 by linarith) (mul_nonneg m0.le (sub_nonneg.2 hc))]
  rcases hc.eq_or_lt with rfl | hc
  · refine le_of_mul_le_mul_left (le_trans ?_ J) m0
    have := mul_le_mul_of_nonneg_left sum_ge (show (0 : ℝ) ≤ m - 2 by linarith)
    nlinarith
  -- a label ≥ 4
  by_cases h4 : ∃ u < m, 4 ≤ k u
  · obtain ⟨u, hu, h4⟩ := h4
    have h4 : (4 : ℝ) ≤ k u := by exact_mod_cast h4
    have := tn_odd true (fun _ => hm) (fun i => (k ((i + (u + 1)) % m) : ℝ) - c) ho
    rw [tn_rot (by omega) (fun i => (k i : ℝ) - c) (u + 1)] at this
    try simp only at this
    rw [show m - 1 + (u + 1) = u + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hu] at this
    linarith
  push Not at h4
  have z1 : ∀ i < m, k i - 2 ≤ 1 := fun i hi => by have := h4 i hi; omega
  have ez : ∀ i < m, (k i : ℝ) - c = (2 - c) + ((k i - 2 : ℕ) : ℝ) := fun i hi => by rw [Nat.cast_sub (hk i hi)]; push_cast; ring
  have d0 : 0 ≤ 2 - c := by linarith
  have d1 : 2 - c < 1 := by linarith
  have pat : ∀ (n : ℕ) (cyc : Bool) (f : ℕ → ℕ), (∀ i < n, f i < m) → ∃ q < 2 ^ n, X n cyc (fun i => (k (f i) : ℝ) - c) = X n cyc (fun i => (2 - c) + zb q i) ∧ ∀ i < n, zb q i = ((k (f i) - 2 : ℕ) : ℝ) := by
    intro n cyc f hf
    obtain ⟨q, hq, h⟩ := exists_pattern n (fun i => k (f i) - 2) fun i hi => z1 _ (hf i hi)
    exact ⟨q, hq, X_congr fun i hi => by rw [h i hi]; exact ez _ (hf i hi), h⟩
  rcases (show m = 3 ∨ m = 5 ∨ m = 7 ∨ 9 ≤ m by obtain ⟨r, rfl⟩ := ho; omega) with rfl | rfl | rfl | h9
  · -- triangle
    refine le_of_mul_le_mul_left (le_trans ?_ J) m0
    push_cast at sum_ge ⊢
    linarith
  · obtain ⟨q, hq, h, hz⟩ := pat 5 true id fun i hi => hi
    simp only [id] at h hz
    obtain ⟨i, hi, hi2⟩ := h5 rfl
    rw [h]
    refine le_trans (by norm_num) (c5_ok (q := q) ?_ (by simpa using hq) d0 d1)
    by_contra hq0
    have hq0 : q = 0 := by omega
    have := hz i hi
    rw [hq0] at this
    have e : k i - 2 = 0 := by exact_mod_cast (show ((k i - 2 : ℕ) : ℝ) = 0 by rw [← this]; simp [zb])
    have := hk i hi; omega
  · obtain ⟨q, hq, h, -⟩ := pat 7 true id fun i hi => hi
    simp only [id] at h
    rw [h]
    exact le_trans (by norm_num) (c7_ok (by simpa using hq) d0 d1)
  · by_cases hz : ∃ u < m, k u = 3
    · obtain ⟨u, hu, h3⟩ := hz
      obtain ⟨r, rfl⟩ : ∃ r, m = 8 + r := ⟨m - 8, by omega⟩
      have hr : Odd r := by obtain ⟨t, ht⟩ := ho; exact ⟨t - 4, by omega⟩
      have r0 : 0 < r := hr.pos
      obtain ⟨q, hq, h, -⟩ := pat 8 false (fun i => (i + (u + 1)) % (8 + r)) fun i _ => Nat.mod_lt _ (by omega)
      have := tn_split (s := 8) (by norm_num) hr (fun i => (k ((i + (u + 1)) % (8 + r)) : ℝ) - c)
      rw [tn_rot (by omega) (fun i => (k i : ℝ) - c) (u + 1), h] at this
      try simp only at this
      rw [show 8 + r - 1 + (u + 1) = u + (8 + r) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hu, h3] at this
      have := p8_ok (by simpa using hq) d0 d1
      push_cast at *; linarith
    · push Not at hz
      have k2 : ∀ i < m, k i = 2 := fun i hi => by have := h4 i hi; have := hk i hi; have := hz i hi; omega
      have zb0 : ∀ i, zb 0 i = 0 := fun i => by simp [zb]
      rcases (show m = 9 ∨ 11 ≤ m by obtain ⟨r, rfl⟩ := ho; omega) with rfl | h11
      · rw [X_congr (p' := fun i => (2 - c) + zb 0 i) fun i hi => by rw [k2 i hi, zb0]; push_cast; ring]
        have := okRange_sound c9_0 0 le_rfl (by simp) d0 d1
        push_cast at this ⊢; linarith
      · obtain ⟨r, rfl⟩ : ∃ r, m = 10 + r := ⟨m - 10, by omega⟩
        have hr : Odd r := by obtain ⟨t, ht⟩ := ho; exact ⟨t - 5, by omega⟩
        have h1 := tn_split (s := 10) (by norm_num) hr (fun i => (k i : ℝ) - c)
        rw [X_congr (n := 10) (p' := fun i => (2 - c) + zb 0 i) fun i hi => by rw [k2 i (by omega), zb0]; push_cast; ring] at h1
        have h2 := okRange_sound p10_0 0 le_rfl (by simp) d0 d1
        rw [k2 _ (by have := hr.pos; omega)] at h1
        push_cast at h1 h2 ⊢; linarith
end Cyc
#print axioms Cyc.tn_cycle
