/- Soundness of the arithmetic of Kron.lean. -/
import Mathlib
import Kron

open Finset

namespace Kron

/-! ### Digits -/

/-- the numbers with bit `W-1` set in each slot, recursively -/
lemma mask_eq (W K : ℕ) (hW : 0 < W) : mask W K = (∑ k ∈ range K, (2 ^ W) ^ k) * 2 ^ (W - 1) := by
  have h2 : 2 ≤ 2 ^ W := by simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) hW
  show ((2 ^ (W * K) - 1) / (2 ^ W - 1)) * 2 ^ (W - 1) = _
  rw [Nat.geomSum_eq h2, pow_mul]

lemma mask_testBit (W K : ℕ) (hW : 0 < W) : ∀ k < K, (mask W K).testBit (W * k + (W - 1)) = true := by
  rw [mask_eq W K hW]
  induction K with
  | zero => intro k hk; omega
  | succ K ih =>
    intro k hk
    have e : (∑ k ∈ range (K + 1), (2 ^ W) ^ k) * 2 ^ (W - 1)
        = 2 ^ W * ((∑ k ∈ range K, (2 ^ W) ^ k) * 2 ^ (W - 1)) + 2 ^ (W - 1) := by
      rw [Finset.sum_range_succ', Finset.sum_congr rfl fun k _ => pow_succ' (2 ^ W) k, ← Finset.mul_sum]; ring
    have hlt : 2 ^ (W - 1) < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [e, Nat.testBit_two_pow_mul_add _ hlt]
    cases k with
    | zero => rw [if_pos (by omega)]; simp
    | succ k =>
      rw [if_neg (by rw [Nat.mul_succ]; omega),
        show W * (k + 1) + (W - 1) - W = W * k + (W - 1) by rw [Nat.mul_succ]; omega]
      exact ih k (by omega)

/-- If all digits are small and the top bit of each slot is clear, all digits are nonnegative. -/
lemma digits_nonneg (W : ℕ) (hW : 0 < W) (K : ℕ) : ∀ (C : ℕ → ℤ) (n : ℕ), (∀ k, |C k| < 2 ^ (W - 1)) →
    (n : ℤ) = ∑ k ∈ range K, C k * (2 ^ W) ^ k → (∀ k < K, n.testBit (W * k + (W - 1)) = false) →
    ∀ k < K, 0 ≤ C k := by
  have hB : (2 : ℤ) ^ W = 2 * 2 ^ (W - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hBn : (2 : ℕ) ^ W = 2 * 2 ^ (W - 1) := by exact_mod_cast hB
  have hpos : (0 : ℤ) < 2 ^ (W - 1) := by positivity
  induction K with
  | zero => intro _ _ _ _ _ k hk; omega
  | succ K ih =>
    intro C n hC hn ht
    rw [Finset.sum_range_succ'] at hn
    simp only [pow_zero, mul_one, pow_succ, ← mul_assoc, ← Finset.sum_mul] at hn
    set R := ∑ k ∈ range K, C (k + 1) * (2 ^ W) ^ k with hR
    have hC0 := abs_lt.1 (hC 0)
    have h0 : 0 ≤ C 0 := by
      by_contra hneg
      push Not at hneg
      have hm : (n % 2 ^ W : ℕ) = (C 0 + 2 ^ W).toNat := by
        zify
        rw [Int.toNat_of_nonneg (by linarith), hn]
        rw [show R * 2 ^ W + C 0 = (C 0 + 2 ^ W) + 2 ^ W * (R - 1) by ring, Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (by linarith) (by linarith)]
      have h1 : 2 ^ (W - 1) ≤ n % 2 ^ W := by
        rw [hm]; zify; rw [Int.toNat_of_nonneg (by linarith)]; linarith
      have h2 : (n % 2 ^ W).testBit (W - 1) = true := by
        have hlt : n % 2 ^ W < 2 ^ W := Nat.mod_lt _ (by positivity)
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : n % 2 ^ W / 2 ^ (W - 1) = 1 := by
          rw [Nat.div_eq_iff (by positivity)]; constructor <;> omega
        rw [this]; rfl
      rw [Nat.testBit_mod_two_pow] at h2
      have h3 := ht 0 (by omega)
      simp only [mul_zero, zero_add] at h3
      rw [h3] at h2; simp at h2
    have hdiv : ((n / 2 ^ W : ℕ) : ℤ) = R := by
      push_cast; rw [hn, show R * 2 ^ W + C 0 = C 0 + R * 2 ^ W by ring, Int.add_mul_ediv_right _ _ (by positivity),
        Int.ediv_eq_zero_of_lt h0 (by linarith)]; ring
    have := ih (fun k => C (k + 1)) (n / 2 ^ W) (fun k => hC _) hdiv (fun k hk => by
      have h := ht (k + 1) (by omega)
      rw [Nat.testBit_div_two_pow, ← h]; congr 1; rw [Nat.mul_succ]; omega)
    intro k hk
    cases k with
    | zero => exact h0
    | succ k => exact this k (by omega)

/-! ### Polynomials as lists of terms (exponents, coefficient) -/

abbrev Tm := (ℕ → ℕ) × ℤ

variable {R : Type*} [CommRing R]

/-- value of a list of terms in `n` variables -/
def ev (n : ℕ) (z : ℕ → R) (l : List Tm) : R := (l.map fun t => (t.2 : R) * ∏ i ∈ range n, z i ^ t.1 i).sum
def nrm (l : List Tm) : ℕ := (l.map fun t => t.2.natAbs).sum

@[simp] lemma ev_append (n : ℕ) (z : ℕ → R) (l l' : List Tm) : ev n z (l ++ l') = ev n z l + ev n z l' := by simp [ev]
lemma nrm_append (l l' : List Tm) : nrm (l ++ l') = nrm l + nrm l' := by simp [nrm]

def negT (l : List Tm) : List Tm := l.map fun t => (t.1, -t.2)
lemma ev_neg (n : ℕ) (z : ℕ → R) (l : List Tm) : ev n z (negT l) = - ev n z l := by
  induction l with
  | nil => simp [ev, negT]
  | cons a l ih => simp only [ev, negT, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; push_cast; ring
lemma nrm_neg (l : List Tm) : nrm (negT l) = nrm l := by simp [nrm, negT, Function.comp_def]

def mul1 (a : Tm) (l : List Tm) : List Tm := l.map fun t => (fun i => a.1 i + t.1 i, a.2 * t.2)
def mulT : List Tm → List Tm → List Tm
  | [], _ => []
  | a :: l, l' => mul1 a l' ++ mulT l l'
lemma ev_mul1 (n : ℕ) (z : ℕ → R) (a : Tm) (l : List Tm) :
    ev n z (mul1 a l) = ((a.2 : R) * ∏ i ∈ range n, z i ^ a.1 i) * ev n z l := by
  induction l with
  | nil => simp [ev, mul1]
  | cons b l ih =>
    simp only [ev, mul1, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]
    simp only [pow_add, Finset.prod_mul_distrib]; push_cast; ring
lemma ev_mul (n : ℕ) (z : ℕ → R) (l l' : List Tm) : ev n z (mulT l l') = ev n z l * ev n z l' := by
  induction l with
  | nil => simp [ev, mulT]
  | cons a l ih => rw [mulT, ev_append, ev_mul1, ih]; simp only [ev, List.map_cons, List.sum_cons]; ring
lemma nrm_mul1 (a : Tm) (l : List Tm) : nrm (mul1 a l) = a.2.natAbs * nrm l := by
  induction l with
  | nil => simp [nrm, mul1]
  | cons b l ih => simp only [nrm, mul1, List.map_cons, List.sum_cons] at ih ⊢; rw [ih, Int.natAbs_mul]; ring
lemma nrm_mul (l l' : List Tm) : nrm (mulT l l') = nrm l * nrm l' := by
  induction l with
  | nil => simp [nrm, mulT]
  | cons a l ih => rw [mulT, nrm_append, nrm_mul1, ih]; simp only [nrm, List.map_cons, List.sum_cons]; ring
lemma mem_mul {l l' : List Tm} {t : Tm} (h : t ∈ mulT l l') : ∃ a ∈ l, ∃ b ∈ l', t.1 = fun i => a.1 i + b.1 i := by
  induction l with
  | nil => simp [mulT] at h
  | cons a l ih =>
    rw [mulT, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
      exact ⟨a, by simp, b, hb, rfl⟩
    · obtain ⟨a', ha', b, hb, e⟩ := ih h
      exact ⟨a', by simp [ha'], b, hb, e⟩

/-! ### The relation between the four evaluations -/

lemma Z.int_val (k : ℤ) : ((Z.int k).p : ℤ) - (Z.int k).n = k := by
  cases k with
  | ofNat m => show ((m : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = _; simp
  | negSucc m => show ((0 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) = _; rw [Int.negSucc_eq]; push_cast; ring

/-- degree vectors -/
def gops : Ops (ℕ → ℕ) := ⟨fun a b i => max (a i) (b i), fun a b i => max (a i) (b i), fun a b i => a i + b i, fun _ _ => 0⟩
def rops : Ops ℝ := ⟨(· + ·), (· - ·), (· * ·), fun n => (n : ℝ)⟩

/-- `x` (packed integer), `b` (norm bound), `g` (degrees) and `r` (value at the real point `z`) come from the same
polynomial in `n` variables. -/
def Rep (n : ℕ) (S : ℕ → ℕ) (z : ℕ → ℝ) (x : Z) (b : ℕ) (g : ℕ → ℕ) (r : ℝ) : Prop :=
  ∃ l : List Tm, (x.p : ℤ) - x.n = ev n (fun i => (2 : ℤ) ^ S i) l ∧ r = ev n z l ∧ nrm l ≤ b ∧ ∀ t ∈ l, ∀ i, t.1 i ≤ g i

variable {n : ℕ} {S : ℕ → ℕ} {z : ℕ → ℝ} {x x' : Z} {b b' : ℕ} {g g' : ℕ → ℕ} {r r' : ℝ}

lemma sub_sub_cast (a b : ℕ) : ((a - b : ℕ) : ℤ) - ((b - a : ℕ) : ℤ) = a - b := by omega

lemma Rep.add (h : Rep n S z x b g r) (h' : Rep n S z x' b' g' r') :
    Rep n S z (zops.add x x') (bops.add b b') (gops.add g g') (rops.add r r') := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  obtain ⟨l', h1', h2', h3', h4'⟩ := h'
  refine ⟨l ++ l', ?_, ?_, ?_, ?_⟩
  · rw [ev_append, ← h1, ← h1']
    show ((x.p + x'.p - (x.n + x'.n) : ℕ) : ℤ) - ((x.n + x'.n - (x.p + x'.p) : ℕ) : ℤ) = _
    rw [sub_sub_cast]; push_cast; ring
  · rw [ev_append, ← h2, ← h2']; rfl
  · rw [nrm_append]; exact Nat.add_le_add h3 h3'
  · intro t ht i
    rcases List.mem_append.1 ht with h | h
    · exact (h4 t h i).trans (le_max_left _ _)
    · exact (h4' t h i).trans (le_max_right _ _)

lemma Rep.sub (h : Rep n S z x b g r) (h' : Rep n S z x' b' g' r') :
    Rep n S z (zops.sub x x') (bops.sub b b') (gops.sub g g') (rops.sub r r') := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  obtain ⟨l', h1', h2', h3', h4'⟩ := h'
  refine ⟨l ++ negT l', ?_, ?_, ?_, ?_⟩
  · rw [ev_append, ev_neg, ← h1, ← h1']
    show ((x.p + x'.n - (x.n + x'.p) : ℕ) : ℤ) - ((x.n + x'.p - (x.p + x'.n) : ℕ) : ℤ) = _
    rw [sub_sub_cast]; push_cast; ring
  · rw [ev_append, ev_neg, ← h2, ← h2']; exact sub_eq_add_neg _ _
  · rw [nrm_append, nrm_neg]; exact Nat.add_le_add h3 h3'
  · intro t ht i
    rcases List.mem_append.1 ht with h | h
    · exact (h4 t h i).trans (le_max_left _ _)
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
      exact (h4' s hs i).trans (le_max_right _ _)

lemma Rep.mul (h : Rep n S z x b g r) (h' : Rep n S z x' b' g' r') :
    Rep n S z (zops.mul x x') (bops.mul b b') (gops.mul g g') (rops.mul r r') := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  obtain ⟨l', h1', h2', h3', h4'⟩ := h'
  refine ⟨mulT l l', ?_, ?_, ?_, ?_⟩
  · rw [ev_mul, ← h1, ← h1']
    show ((x.p * x'.p + x.n * x'.n - (x.p * x'.n + x.n * x'.p) : ℕ) : ℤ)
      - ((x.p * x'.n + x.n * x'.p - (x.p * x'.p + x.n * x'.n) : ℕ) : ℤ) = _
    rw [sub_sub_cast]; push_cast; ring
  · rw [ev_mul, ← h2, ← h2']; rfl
  · rw [nrm_mul]; exact Nat.mul_le_mul h3 h3'
  · intro t ht i
    obtain ⟨a, ha, c, hc, e⟩ := mem_mul ht
    rw [e]; exact Nat.add_le_add (h4 a ha i) (h4' c hc i)

lemma Rep.int (k : ℤ) : Rep n S z (zops.int k) (bops.int k) (gops.int k) (rops.int k) := by
  refine ⟨[(fun _ => 0, k)], ?_, ?_, ?_, ?_⟩
  · simp only [ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, Finset.prod_const_one]
    exact (Z.int_val k).trans (by simp)
  · simp [ev, rops]
  · simp [nrm, bops]
  · intro t ht i; simp at ht; subst ht; exact le_refl _

/-- the degree vector of the variable `j` -/
def gvar (j : ℕ) : ℕ → ℕ := fun i => if i = j then 1 else 0

lemma prod_single (j : ℕ) (hj : j < n) (y : ℕ → R) : ∏ i ∈ range n, y i ^ (gvar j i) = y j := by
  rw [Finset.prod_eq_single j]
  · simp [gvar]
  · intro i _ hij; simp [gvar, hij]
  · intro h; exact absurd (Finset.mem_range.2 hj) h

/-- numerator of a variable -/
lemma Rep.num (B : Iv) (j : ℕ) (hj : j < n) :
    Rep n S z (B.num (S j)) B.bnum (gvar j) (B.l + B.u * z j) := by
  have hi := Z.int_val
  have hmul : ∀ a b : Z, ((Z.mul a b).p : ℤ) - (Z.mul a b).n = ((a.p : ℤ) - a.n) * (b.p - b.n) := by
    intro a b
    show ((a.p * b.p + a.n * b.n - (a.p * b.n + a.n * b.p) : ℕ) : ℤ)
      - ((a.p * b.n + a.n * b.p - (a.p * b.p + a.n * b.n) : ℕ) : ℤ) = _
    rw [sub_sub_cast]; push_cast; ring
  have hadd : ∀ a b : Z, ((Z.add a b).p : ℤ) - (Z.add a b).n = ((a.p : ℤ) - a.n) + (b.p - b.n) := by
    intro a b
    show ((a.p + b.p - (a.n + b.n) : ℕ) : ℤ) - ((a.n + b.n - (a.p + b.p) : ℕ) : ℤ) = _
    rw [sub_sub_cast]; push_cast; ring
  refine ⟨[(fun _ => 0, B.l), (gvar j, B.u)], ?_, ?_, ?_, ?_⟩
  · rw [Iv.num, hadd, hmul, hi, hi]
    simp only [ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, Finset.prod_const_one,
      prod_single j hj]
    show B.l + B.u * (((2 ^ S j : ℕ) : ℤ) - (0 : ℕ)) = _
    push_cast; ring
  · simp only [ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, Finset.prod_const_one,
      prod_single j hj]; ring
  · simp [nrm, Iv.bnum]
  · intro t ht i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact Nat.zero_le _
    · exact le_refl _

lemma Rep.den (B : Iv) (j : ℕ) (hj : j < n) :
    Rep n S z (B.den (S j)) B.bden (gvar j) (B.d * (1 + z j)) := by
  refine ⟨[(fun _ => 0, B.d), (gvar j, B.d)], ?_, ?_, ?_, ?_⟩
  · simp only [ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, Finset.prod_const_one,
      prod_single j hj]
    show ((B.d * (1 + 2 ^ S j) : ℕ) : ℤ) - (0 : ℕ) = _
    push_cast; ring
  · simp only [ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, Finset.prod_const_one,
      prod_single j hj]; push_cast; ring
  · simp [nrm, Iv.bden]; omega
  · intro t ht i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact Nat.zero_le _
    · exact le_refl _

/-! ### The final test -/

/-- slot number of a vector of exponents for the declared degrees `g` -/
def enc : List ℕ → (ℕ → ℕ) → ℕ
  | [], _ => 0
  | a :: g, e => e 0 + (a + 1) * enc g fun i => e (i + 1)
/-- number of slots -/
def slots : List ℕ → ℕ
  | [] => 1
  | a :: g => (a + 1) * slots g
/-- stride of variable `i` -/
def stride : List ℕ → ℕ → ℕ
  | [], _ => 0
  | _ :: _, 0 => 1
  | a :: g, i + 1 => (a + 1) * stride g i

lemma enc_eq (g : List ℕ) : ∀ e, enc g e = ∑ i ∈ range g.length, stride g i * e i := by
  induction g with
  | nil => intro e; simp [enc]
  | cons a g ih =>
    intro e
    rw [enc, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [stride, one_mul, mul_assoc]; ring

lemma enc_lt (g : List ℕ) : ∀ e, (∀ i < g.length, e i ≤ g.getD i 0) → enc g e < slots g := by
  induction g with
  | nil => intro e _; simp [enc, slots]
  | cons a g ih =>
    intro e h
    have h0 := h 0 (by simp)
    have := ih (fun i => e (i + 1)) fun i hi => by simpa using h (i + 1) (by simpa using hi)
    simp only [List.getD_cons_zero] at h0
    rw [enc, slots]
    calc _ < (a + 1) + (a + 1) * enc g (fun i => e (i + 1)) := by omega
      _ = (a + 1) * (enc g (fun i => e (i + 1)) + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this

lemma enc_inj (g : List ℕ) : ∀ e e', (∀ i < g.length, e i ≤ g.getD i 0) → (∀ i < g.length, e' i ≤ g.getD i 0) →
    enc g e = enc g e' → ∀ i < g.length, e i = e' i := by
  induction g with
  | nil => intro _ _ _ _ _ i hi; simp at hi
  | cons a g ih =>
    intro e e' h h' heq
    have h0 := h 0 (by simp)
    have h0' := h' 0 (by simp)
    simp only [List.getD_cons_zero] at h0 h0'
    rw [enc, enc] at heq
    have m := congrArg (· % (a + 1)) heq
    have d := congrArg (· / (a + 1)) heq
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show e 0 < a + 1 by omega),
      Nat.mod_eq_of_lt (show e' 0 < a + 1 by omega)] at m
    simp only [Nat.add_mul_div_left _ _ (Nat.succ_pos a), Nat.div_eq_of_lt (show e 0 < a + 1 by omega),
      Nat.div_eq_of_lt (show e' 0 < a + 1 by omega), zero_add] at d
    have := ih _ _ (fun i hi => by simpa using h (i + 1) (by simpa using hi))
      (fun i hi => by simpa using h' (i + 1) (by simpa using hi)) d
    intro i hi
    cases i with
    | zero => exact m
    | succ i => exact this i (by simpa using hi)

/-- **Soundness of the test.** -/
theorem nonneg_of_ok {W : ℕ} {G : List ℕ} (hW : 0 < W) (hz : ∀ i, 0 ≤ z i)
    (h : Rep G.length (fun i => W * stride G i) z x b g r) (hg : ∀ i < G.length, g i ≤ G.getD i 0)
    (hok : ok W (mask W (slots G)) x b = true) : 0 ≤ r := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  simp only [ok, Bool.and_eq_true] at hok
  obtain ⟨hb, hx, hl⟩ := hok
  have hb : b + 1 ≤ 2 ^ (W - 1) := Nat.le_of_ble_eq_true hb
  have hx : x.n ≤ x.p := Nat.le_of_ble_eq_true hx
  have hl : (x.p - x.n) &&& mask W (slots G) = 0 := Nat.eq_of_beq_eq_true hl
  have hdeg : ∀ t ∈ l, ∀ i < G.length, t.1 i ≤ G.getD i 0 := fun t ht i hi => (h4 t ht i).trans (hg i hi)
  set C : ℕ → ℤ := fun k => ((l.filter fun t => enc G t.1 = k).map fun t => t.2).sum with hC
  -- small digits
  have hCb : ∀ k, |C k| < 2 ^ (W - 1) := by
    intro k
    have a1 : ∀ m : List Tm, |(m.map fun t => t.2).sum| ≤ (nrm m : ℤ) := by
      intro m
      induction m with
      | nil => simp [nrm]
      | cons a m ih =>
        simp only [List.map_cons, List.sum_cons, nrm] at ih ⊢
        push_cast; push_cast at ih
        exact (abs_add_le _ _).trans (add_le_add (le_refl _) ih)
    have a2 : nrm (l.filter fun t => enc G t.1 = k) ≤ nrm l :=
      (List.filter_sublist.map _).sum_le_sum (by simp)
    have a3 := a1 (l.filter fun t => enc G t.1 = k)
    have a4 : ((nrm l : ℕ) : ℤ) < 2 ^ (W - 1) := by
      have : nrm l < 2 ^ (W - 1) := by omega
      exact_mod_cast this
    exact lt_of_le_of_lt (a3.trans (by exact_mod_cast a2)) a4
  -- regrouping by slots
  have group : ∀ {R : Type} [CommRing R] (y : ℕ → R) (m : List Tm), (∀ t ∈ m, enc G t.1 < slots G) →
      (m.map fun t => (t.2 : R) * y (enc G t.1)).sum
        = ∑ k ∈ range (slots G), (((m.filter fun t => enc G t.1 = k).map fun t => t.2).sum : ℤ) * y k := by
    intro R _ y m
    induction m with
    | nil => intro _; simp
    | cons a m ih =>
      intro hm
      rw [List.map_cons, List.sum_cons, ih fun t ht => hm t (by simp [ht])]
      have e : ∀ k, (((a :: m).filter fun t => enc G t.1 = k).map fun t => t.2).sum
          = (if enc G a.1 = k then a.2 else 0) + ((m.filter fun t => enc G t.1 = k).map fun t => t.2).sum := by
        intro k
        by_cases h : enc G a.1 = k <;> simp [h]
      simp only [e]; push_cast
      simp only [add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single (enc G a.1)]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro h; exact absurd (Finset.mem_range.2 (hm a (by simp))) h
  have hlt : ∀ t ∈ l, enc G t.1 < slots G := fun t ht => enc_lt G t.1 (hdeg t ht)
  have hN : ((x.p - x.n : ℕ) : ℤ) = ∑ k ∈ range (slots G), C k * (2 ^ W) ^ k := by
    rw [Nat.cast_sub hx, h1, ← Int.cast_id (n := ∑ k ∈ range (slots G), C k * (2 ^ W) ^ k)]
    have := group (R := ℤ) (fun k => (2 ^ W) ^ k) l hlt
    simp only [Int.cast_id] at this ⊢
    rw [← this, ev]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    rw [enc_eq, ← pow_mul, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
    simp only [Int.cast_id]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, mul_assoc]
  have hnn := digits_nonneg W hW (slots G) C _ hCb hN (fun k hk => by
    have h5 := congrArg (fun m => Nat.testBit m (W * k + (W - 1))) hl
    simpa [Nat.testBit_land, mask_testBit W (slots G) hW k hk] using h5)
  -- the real value
  classical
  set m : ℕ → ℝ := fun k => if h : ∃ t ∈ l, enc G t.1 = k then ∏ i ∈ range G.length, z i ^ (h.choose.1 i) else 0
  have hm : ∀ t ∈ l, m (enc G t.1) = ∏ i ∈ range G.length, z i ^ t.1 i := by
    intro t ht
    have hex : ∃ s ∈ l, enc G s.1 = enc G t.1 := ⟨t, ht, rfl⟩
    simp only [m, dite_eq_left hex]
    have hs := hex.choose_spec
    exact Finset.prod_congr rfl fun i hi => by
      rw [enc_inj G _ _ (hdeg _ hs.1) (hdeg t ht) hs.2 i (Finset.mem_range.1 hi)]
  have hm0 : ∀ k, 0 ≤ m k := by
    intro k; simp only [m]; split_ifs
    · exact Finset.prod_nonneg fun i _ => pow_nonneg (hz i) _
    · exact le_refl _
  have hr : r = ∑ k ∈ range (slots G), (C k : ℝ) * m k := by
    rw [h2, ← group (R := ℝ) m l hlt, ev]
    congr 1
    exact List.map_congr_left fun t ht => by rw [hm t ht]
  rw [hr]
  exact Finset.sum_nonneg fun k hk => mul_nonneg (by exact_mod_cast hnn k (Finset.mem_range.1 hk)) (hm0 k)

end Kron
#print axioms Kron.nonneg_of_ok
