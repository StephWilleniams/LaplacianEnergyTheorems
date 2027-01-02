/- The inequalities (C1), (C2), (C3) for cotrees, in natural numbers. -/
import Cotree

namespace LapEnergy
namespace CT

/-- `ν(c) = Σ (c - λ)^+` over the eigenvalues other than one 0, for integers `c` -/
def nu (t : CT) (c : ℕ) : ℕ := (t.sp.map fun x => c - x).sum

lemma nu_leaf (c : ℕ) : leaf.nu c = 0 := rfl
lemma nu_union (s t : CT) (c : ℕ) : (union s t).nu c = c + s.nu c + t.nu c := by simp [nu, sp]; ring
lemma nu_shift (l : List ℕ) (a c : ℕ) : ((l.map (· + a)).map fun x => c - x) = l.map fun x => (c - a) - x := by
  rw [List.map_map]; refine List.map_congr_left fun x _ => ?_; simp only [Function.comp]; omega
lemma nu_join (s t : CT) (c : ℕ) : (join s t).nu c = (c - (s.n + t.n)) + s.nu (c - t.n) + t.nu (c - s.n) := by
  simp only [nu, sp, List.map_cons, List.map_append, List.sum_cons, List.sum_append]; rw [nu_shift, nu_shift]; ring

/-- elementary facts -/
structure Bas (n α z : ℕ) (ν : ℕ → ℕ) : Prop where
  n1 : 1 ≤ n
  a1 : 1 ≤ α
  an : α ≤ n
  t2 : 2 * n ≤ z + 2 * α
  t6 : 4 * n ≤ z + 6 * α
  t3 : 5 * n ≤ 2 * z + 6 * α
  t32 : 3 * n ≤ 2 * z + 3 * α
  up : z + n ≤ n * n
  v0 : ν 0 = 0
  one : n = 1 → z = 0 ∧ ∀ c, ν c = 0
  low : ∀ c, c * n ≤ c + ν c + z

lemma len (t : CT) : t.sp.length + 1 = t.n := by
  induction t with
  | leaf => rfl
  | union s t hs ht => simp [sp, n]; omega
  | join s t hs ht => simp [sp, n]; omega

lemma low_list (l : List ℕ) (c : ℕ) : c * l.length ≤ (l.map fun x => c - x).sum + l.sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ]; omega

lemma sum_shift' (l : List ℕ) (a : ℕ) : (l.map (· + a)).sum = l.sum + a * l.length := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.mul_succ]; omega

/-- trace -/
lemma sum_sp (t : CT) : t.sp.sum = t.z := by
  induction t with
  | leaf => rfl
  | union s t hs ht => simp [sp, z, hs, ht]
  | join s t hs ht =>
    simp only [sp, z, List.sum_cons, List.sum_append, sum_shift', hs, ht]
    have h1 := len s; have h2 := len t
    rw [← h1, ← h2]; ring

lemma bas (t : CT) : Bas t.n t.α t.z t.nu := by
  have low : ∀ (t : CT) (c : ℕ), c * t.n ≤ c + t.nu c + t.z := fun t c => by
    have := low_list t.sp c; rw [sum_sp] at this
    rw [← len t, Nat.mul_succ]; show _ ≤ c + (t.sp.map fun x => c - x).sum + t.z; omega
  have v0 : ∀ t : CT, t.nu 0 = 0 := fun t => by simp [nu]
  have one : ∀ t : CT, t.n = 1 → ∀ c, t.nu c = 0 := fun t h c => by
    have := len t; have : t.sp = [] := List.length_eq_zero_iff.1 (by omega)
    simp [nu, this]
  suffices h : 1 ≤ t.n ∧ 1 ≤ t.α ∧ t.α ≤ t.n ∧ 2 * t.n ≤ t.z + 2 * t.α ∧ 4 * t.n ≤ t.z + 6 * t.α ∧ 5 * t.n ≤ 2 * t.z + 6 * t.α ∧ 3 * t.n ≤ 2 * t.z + 3 * t.α ∧ t.z + t.n ≤ t.n * t.n by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, v0 t, fun h => ⟨by rw [h] at h8; omega, one t h⟩, low t⟩
  induction t with
  | leaf => decide
  | union s t hs ht =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hs
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := ht
    simp only [n, α, z]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by nlinarith⟩
  | join s t hs ht =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hs
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := ht
    simp only [n, α, z]
    generalize s.n = a at *; generalize t.n = b at *
    generalize s.α = x at *; generalize t.α = y at *
    generalize s.z = p at *; generalize t.z = q at *
    have m1 := le_max_left x y
    have m2 := le_max_right x y
    have m3 : max x y ≤ a + b := max_le (by omega) (by omega)
    generalize max x y = m at *
    have ab1 : a ≤ a * b := Nat.le_mul_of_pos_right a b1
    have ab2 : b ≤ a * b := Nat.le_mul_of_pos_left b a1
    have key : (a = 1 ∧ b = 1) ∨ 2 * b ≤ a * b ∨ 2 * a ≤ a * b := by
      rcases Nat.lt_or_ge a 2 with h | h
      · rcases Nat.lt_or_ge b 2 with h' | h'
        · left; omega
        · right; right; rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left a h'
      · right; left; exact Nat.mul_le_mul_right b h
    refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, by omega, by nlinarith⟩
    · rcases key with ⟨rfl, rfl⟩ | h | h <;> omega
    · rcases key with ⟨rfl, rfl⟩ | h | h <;> omega

/-- the inequalities (C3), (C1), (C2) -/
structure Ine (n α z : ℕ) (ν : ℕ → ℕ) : Prop where
  c31 : 7 * n + 7 ≤ 14 * (1 + ν 1) + 2 * z + 6 * α
  c32 : 9 * n + 14 ≤ 14 * (2 + ν 2) + 2 * z + 6 * α
  c11 : 6 * n ≤ 7 * (1 + ν 1) + z + 6 * α
  c12 : 23 * n ≤ 21 * (2 + ν 2) + 3 * z + 18 * α
  c13 : ∀ c, 3 ≤ c → (c + 6) * n ≤ 7 * (c + ν c) + z + 6 * α
  c21 : 9 * n ≤ 7 * (1 + ν 1) + 3 * z + 6 * α
  c22 : 12 * n ≤ 7 * (2 + ν 2) + 3 * z + 6 * α
  c23 : 15 * n ≤ 7 * (3 + ν 3) + 3 * z + 6 * α

/-- (E) -/
lemma Bas.E {n α z : ℕ} {ν : ℕ → ℕ} (h : Bas n α z ν) {c : ℕ} (hc : c ≤ n) : 6 * n + c * n ≤ 7 * (c + ν c) + z + 7 * (n - c) := by
  have := h.low c
  rcases Nat.lt_or_ge (c * n) (z + c + 1) with h1 | h1 <;> omega

section join
variable {a b x y p q m : ℕ} {μ ν : ℕ → ℕ} (hs : Bas a x p μ) (ht : Bas b y q ν) (is : Ine a x p μ) (it : Ine b y q ν) (hab : a ≤ b) (m1 : x ≤ m) (m2 : y ≤ m)
include hs ht is it hab m1 m2

lemma join_small : 7 * (a + b) + 7 ≤ 14 * (1 + ((1 - (a + b)) + μ (1 - b) + ν (1 - a))) + 2 * (p + q + 2 * (a * b)) + 6 * m ∧
    9 * (a + b) + 14 ≤ 14 * (2 + ((2 - (a + b)) + μ (2 - b) + ν (2 - a))) + 2 * (p + q + 2 * (a * b)) + 6 * m ∧
    6 * (a + b) ≤ 7 * (1 + ((1 - (a + b)) + μ (1 - b) + ν (1 - a))) + (p + q + 2 * (a * b)) + 6 * m ∧
    23 * (a + b) ≤ 21 * (2 + ((2 - (a + b)) + μ (2 - b) + ν (2 - a))) + 3 * (p + q + 2 * (a * b)) + 18 * m ∧
    9 * (a + b) ≤ 7 * (1 + ((1 - (a + b)) + μ (1 - b) + ν (1 - a))) + 3 * (p + q + 2 * (a * b)) + 6 * m ∧
    12 * (a + b) ≤ 7 * (2 + ((2 - (a + b)) + μ (2 - b) + ν (2 - a))) + 3 * (p + q + 2 * (a * b)) + 6 * m ∧
    15 * (a + b) ≤ 7 * (3 + ((3 - (a + b)) + μ (3 - b) + ν (3 - a))) + 3 * (p + q + 2 * (a * b)) + 6 * m := by
  obtain ⟨sn1, sa1, san, st2, st6, st3, st32, sup, sv0, sone, slow⟩ := hs
  obtain ⟨tn1, ta1, tan, tt2, tt6, tt3, tt32, tup, tv0, tone, tlow⟩ := ht
  have t31 := it.c31; have t11 := it.c11; have t21 := it.c21; have t22 := it.c22
  have l1 := tlow 1; have l2 := tlow 2; have k1 := slow 1
  rcases (show a = 1 ∨ a = 2 ∨ 3 ≤ a by omega) with ha | ha | ha
  · subst ha
    obtain ⟨rfl, μ0⟩ := sone rfl
    simp only [μ0]
    rcases (show b = 1 ∨ b = 2 ∨ 3 ≤ b by omega) with hb | hb | hb
    · subst hb
      obtain ⟨rfl, ν0⟩ := tone rfl
      simp only [ν0]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · subst hb
      norm_num [tv0]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · have e1 : 1 - (1 + b) = 0 := by omega
      have e2 : 2 - (1 + b) = 0 := by omega
      have e3 : 3 - (1 + b) = 0 := by omega
      simp only [e1, e2, e3, Nat.sub_self, tv0, show 2 - 1 = 1 from rfl, show 3 - 1 = 2 from rfl]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · subst ha
    have e1 : 1 - (2 + b) = 0 := by omega
    have e2 : 2 - (2 + b) = 0 := by omega
    have e3 : 3 - (2 + b) = 0 := by omega
    have f1 : 1 - b = 0 := by omega
    have f2 : 2 - b = 0 := by omega
    simp only [e1, e2, e3, f1, f2, sv0, tv0, show 1 - 2 = 0 from rfl, Nat.sub_self, show 3 - 2 = 1 from rfl]
    rcases (show b = 2 ∨ b = 3 ∨ b = 4 ∨ 5 ≤ b by omega) with hb | hb | hb | hb
    · subst hb
      simp only [show 3 - 2 = 1 from rfl]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · subst hb
      simp only [Nat.sub_self, sv0]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · subst hb
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · have k3 : 3 * b ≤ a * b := Nat.mul_le_mul_right b ha
    have k4 : 11 * (a + b) ≤ 4 * (a * b) + 30 := by
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ha
      obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (ha.trans hab)
      nlinarith [Nat.zero_le (u * v)]
    have z0 : ∀ i ≤ 3, i - (a + b) = 0 ∧ i - a = 0 ∧ i - b = 0 := fun i hi => by omega
    simp only [(z0 1 (by omega)).1, (z0 1 (by omega)).2.1, (z0 1 (by omega)).2.2, (z0 2 (by omega)).1, (z0 2 (by omega)).2.1, (z0 2 (by omega)).2.2,
      (z0 3 (by omega)).1, (z0 3 (by omega)).2.1, (z0 3 (by omega)).2.2, sv0, tv0]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

set_option maxHeartbeats 2000000 in
lemma join_large (c : ℕ) (hc : 3 ≤ c) : (c + 6) * (a + b) ≤ 7 * (c + ((c - (a + b)) + μ (c - b) + ν (c - a))) + (p + q + 2 * (a * b)) + 6 * m := by
  have hs' := hs; have ht' := ht
  obtain ⟨sn1, sa1, san, st2, st6, st3, st32, sup, sv0, sone, slow⟩ := hs
  obtain ⟨tn1, ta1, tan, tt2, tt6, tt3, tt32, tup, tv0, tone, tlow⟩ := ht
  rcases Nat.lt_or_ge c a with h1 | h1
  · -- c < a
    rw [show c - (a + b) = 0 by omega, show c - b = 0 by omega, show c - a = 0 by omega, sv0, tv0]
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt h1
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_lt (h1.trans_le hab)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
    nlinarith [Nat.zero_le (u * v), Nat.zero_le (d * u), Nat.zero_le (d * v)]
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h1
  rw [show a + e - a = e by omega]
  rcases Nat.lt_or_ge (a + e) b with h2 | h2
  · -- a ≤ c < b
    rw [show a + e - (a + b) = 0 by omega, show a + e - b = 0 by omega, sv0]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h2
    rcases (show 3 ≤ e ∨ e = 0 ∨ e = 1 ∨ e = 2 by omega) with he | he | he | he
    · have := it.c13 e he
      subst hd; nlinarith
    · subst he
      rw [tv0]
      rcases (show a = 3 ∨ 4 ≤ a by omega) with ha | ha
      · subst ha
        rcases (show b = 4 ∨ b = 5 ∨ 6 ≤ b by omega) with hb | hb | hb
        · subst hb; omega
        · subst hb; omega
        · omega
      · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ha
        subst hd; nlinarith [Nat.zero_le (u * d)]
    · subst he
      have c1 := it.c11; have c3 := it.c31
      rcases (show a = 2 ∨ a = 3 ∨ 4 ≤ a by omega) with ha | ha | ha
      · subst ha; omega
      · subst ha; omega
      · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ha
        subst hd; nlinarith [Nat.zero_le (u * d)]
    · subst he
      have c1 := it.c12; have c3 := it.c32
      rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ 4 ≤ a by omega) with ha | ha | ha | ha
      · subst ha; omega
      · subst ha; omega
      · subst ha; omega
      · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ha
        subst hd; nlinarith [Nat.zero_le (u * d)]
  -- b ≤ c
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le h2
  rw [show a + e - b = f by omega]
  rcases Nat.lt_or_ge (a + e) (a + b) with h3 | h3
  · rw [show a + e - (a + b) = 0 by omega]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (show e < b by omega)
    have hfa : a = f + d + 1 := by omega
    rcases Nat.lt_or_ge e 3 with he | he
    · -- both small
      have T : ∀ i ≤ 2, (5 + 2 * i) * b + 7 * i ≤ 14 * (i + ν i) + 2 * q + 6 * y := by
        intro i hi; interval_cases i
        · rw [tv0]; omega
        · have := it.c31; omega
        · have := it.c32; omega
      have S : ∀ i ≤ 2, (5 + 2 * i) * a + 7 * i ≤ 14 * (i + μ i) + 2 * p + 6 * x := by
        intro i hi; interval_cases i
        · rw [sv0]; omega
        · have := is.c31; omega
        · have := is.c32; omega
      have t := T e (by omega)
      have s := S f (by omega)
      subst hd; subst hfa; nlinarith
    · have t := it.c13 e he
      have s := hs'.E (c := f) (by omega)
      rw [show a - f = d + 1 by omega] at s
      subst hd; subst hfa; nlinarith
  · -- n ≤ c
    obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ e by omega)
    have l1 := slow f; have l2 := tlow (b + g)
    have hfe : f = a + g := by omega
    subst hfe
    rw [show a + (b + g) - (a + b) = g by omega]
    nlinarith [Nat.zero_le (a * b), Nat.zero_le (g * a), Nat.zero_le (g * b)]
end join

lemma ine (t : CT) : Ine t.n t.α t.z t.nu := by
  induction t with
  | leaf => exact ⟨by decide, by decide, by decide, by decide, fun c hc => by simp [n, α, z, nu_leaf]; omega, by decide, by decide, by decide⟩
  | union s t hs ht =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hs
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := ht
    refine ⟨?_, ?_, ?_, ?_, fun c hc => ?_, ?_, ?_, ?_⟩ <;> simp only [n, α, z, nu_union]
    · omega
    · omega
    · omega
    · omega
    · have h1 := a5 c hc; have h2 := b5 c hc; rw [Nat.mul_add]; omega
    · omega
    · omega
    · omega
  | join s t hs ht =>
    have m1 : s.α ≤ (join s t).α := le_max_left _ _
    have m2 : t.α ≤ (join s t).α := le_max_right _ _
    have en : (join s t).n = s.n + t.n := rfl
    have ez : (join s t).z = s.z + t.z + 2 * (s.n * t.n) := rfl
    have bs := bas s; have bt := bas t
    generalize (join s t).α = m at *
    rcases le_total s.n t.n with h | h
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := join_small bs bt hs ht h m1 m2
      have h8 := join_large bs bt hs ht h m1 m2
      exact ⟨by rw [en, ez, nu_join]; exact h1, by rw [en, ez, nu_join]; exact h2, by rw [en, ez, nu_join]; exact h3, by rw [en, ez, nu_join]; exact h4,
        fun c hc => by rw [en, ez, nu_join]; exact h8 c hc, by rw [en, ez, nu_join]; exact h5, by rw [en, ez, nu_join]; exact h6, by rw [en, ez, nu_join]; exact h7⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := join_small bt bs ht hs h m2 m1
      have h8 := join_large bt bs ht hs h m2 m1
      have en' : (join s t).n = t.n + s.n := by rw [en, Nat.add_comm]
      have ez' : (join s t).z = t.z + s.z + 2 * (t.n * s.n) := by rw [ez, Nat.mul_comm t.n, Nat.add_comm t.z]
      have ev : ∀ c, (join s t).nu c = (c - (t.n + s.n)) + t.nu (c - s.n) + s.nu (c - t.n) := fun c => by rw [nu_join, Nat.add_comm t.n s.n]; omega
      exact ⟨by rw [en', ez', ev]; exact h1, by rw [en', ez', ev]; exact h2, by rw [en', ez', ev]; exact h3, by rw [en', ez', ev]; exact h4,
        fun c hc => by rw [en', ez', ev]; exact h8 c hc, by rw [en', ez', ev]; exact h5, by rw [en', ez', ev]; exact h6, by rw [en', ez', ev]; exact h7⟩
end CT
end LapEnergy
#print axioms LapEnergy.CT.ine
