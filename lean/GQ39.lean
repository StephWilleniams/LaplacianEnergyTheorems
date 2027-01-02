/- GQ(3,9): common neighbours of two and three vertices, and `α ≤ 16`. -/
import GQ39Rows
import Union
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000

open Matrix Finset

namespace LapEnergy
namespace G39

def nb (u : Fin 112) : ℕ := nbl.getD u 0
def sp (u : Fin 112) : ℕ := spl.getD u 0

lemma go_eq : ∀ (l : List ℕ) (m : ℕ), go l m = ∑ i ∈ range l.length, if m.testBit i then l.getD i 0 else 0
  | [], m => by simp [go]
  | a :: l, m => by
    rw [go, go_eq l, List.length_cons, Finset.sum_range_succ']
    simp only [Nat.testBit_succ, List.getD_cons_succ, List.getD_cons_zero, Nat.testBit_zero, decide_eq_true_eq]
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h, add_comm]
lemma go_fin {l : List ℕ} (hl : l.length = 112) (m : ℕ) : go l m = ∑ i : Fin 112, if m.testBit i then l.getD i 0 else 0 := by
  rw [go_eq, hl, Finset.sum_range]

lemma adjOk_sound (a u : ℕ) : ∀ (l : List ℕ) (i m : ℕ), adjOk a u l i m = true → ∀ j < l.length, (m.testBit j = true ↔ i + j ≠ u ∧ dot a (l.getD j 0) % 3 = 0)
  | [], _, _, _, j, hj => by simp at hj
  | b :: l, i, m, h, j, hj => by
    rw [adjOk, Bool.and_eq_true, beq_iff_eq] at h
    rcases j with _ | j
    · have h1 := h.1
      rw [Nat.testBit_zero, decide_eq_true_eq, List.getD_cons_zero, add_zero]
      constructor
      · intro hm
        rw [hm] at h1
        have h1 : (!(Nat.beq i u) && Nat.beq (dot a b % 3) 0) = true := h1.symm.trans (by decide)
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
        exact ⟨fun hh => by rw [hh] at h1; simp at h1, Nat.eq_of_beq_eq_true h1.2⟩
      · rintro ⟨h2, h3⟩
        have : (!(Nat.beq i u) && Nat.beq (dot a b % 3) 0) = true := by
          have h4 : Nat.beq i u = false := by
            rw [Bool.eq_false_iff]; exact fun hh => h2 (Nat.eq_of_beq_eq_true hh)
          rw [h3, h4]; rfl
        rw [this] at h1; exact Nat.eq_of_beq_eq_true h1
    · have := adjOk_sound a u l (i + 1) (m / 2) h.2 j (by simpa using hj)
      rw [Nat.testBit_succ, this, List.getD_cons_succ, show i + 1 + j = i + (j + 1) by ring]

lemma lens : pts.length = 112 ∧ nbl.length = 112 ∧ spl.length = 112 ∧ pwl.length = 112 ∧ ∀ i : Fin 112, pwl.getD i 0 = 32 ^ i.val := by decide +kernel

lemma row1' (u : Fin 112) : adjOk (pts.getD u 0) u pts 0 (nb u) = true ∧ go (List.replicate 112 1) (nb u) = 30 ∧ go pwl (nb u) = sp u ∧
    go spl (nb u) + 8 * sp u = 10 * J + 20 * 32 ^ u.val := by
  have h := r1 u u.2
  simp only [row1, Bool.and_eq_true] at h
  exact ⟨h.1, Nat.eq_of_beq_eq_true h.2.1, Nat.eq_of_beq_eq_true h.2.2.1, Nat.eq_of_beq_eq_true h.2.2.2⟩

lemma adj_iff (u v : Fin 112) : gq39.Adj u v ↔ (nb u).testBit v = true := by
  have h := adjOk_sound _ _ _ _ _ (row1' u).1 v (by rw [lens.1]; exact v.2)
  rw [h, zero_add]
  have : gq39.Adj u v ↔ u ≠ v ∧ (∑ i, pt u i * pt v i) % 3 = 0 := Iff.rfl
  rw [this, dot_eq]
  constructor
  · rintro ⟨a, b⟩; exact ⟨fun hh => a (Fin.ext hh.symm), b⟩
  · rintro ⟨a, b⟩; exact ⟨fun hh => a (by rw [hh]), b⟩

lemma row4aux_sound (u mu su : ℕ) : ∀ (l l' : List ℕ) (v m : ℕ), l.length = l'.length → row4aux u mu su l l' v m = true → ∀ j < l.length,
    u = v + j ∨ m.testBit j = true ∨ go spl (mu &&& l.getD j 0) + 3 * su + 3 * l'.getD j 0 = 4 * J + 2 * go pwl (mu &&& l.getD j 0) + 6 * (32 ^ u + 32 ^ (v + j))
  | [], _, _, _, _, _, j, hj => by simp at hj
  | _ :: _, [], _, _, h, _, _, _ => by simp at h
  | mv :: l, sv :: l', v, m, hl, h, j, hj => by
    rw [row4aux, Bool.and_eq_true] at h
    rcases j with _ | j
    · have h1 := h.1
      simp only [Bool.or_eq_true] at h1
      rcases h1 with h1 | h1 | h1
      · left; rw [add_zero]; exact Nat.eq_of_beq_eq_true h1
      · right; left; rw [Nat.testBit_zero, decide_eq_true_eq]; exact Nat.eq_of_beq_eq_true h1
      · right; right; rw [List.getD_cons_zero, List.getD_cons_zero, add_zero]; exact Nat.eq_of_beq_eq_true h1
    · have := row4aux_sound u mu su l l' (v + 1) (m / 2) (by simpa using hl) h.2 j (by simpa using hj)
      rw [Nat.testBit_succ, List.getD_cons_succ, List.getD_cons_succ, show v + (j + 1) = v + 1 + j by ring]; exact this

lemma F4 (u v : Fin 112) (huv : u ≠ v) (h : ¬ gq39.Adj u v) :
    go spl (nb u &&& nb v) + 3 * sp u + 3 * sp v = 4 * J + 2 * go pwl (nb u &&& nb v) + 6 * (32 ^ u.val + 32 ^ v.val) := by
  have := row4aux_sound _ _ _ _ _ _ _ (by rw [lens.2.1, lens.2.2.1]) (r4 u u.2) v (by rw [lens.2.1]; exact v.2)
  rw [zero_add] at this
  exact (this.resolve_left (fun hh => huv (Fin.ext hh))).resolve_left (fun hh => h ((adj_iff u v).2 hh))

lemma digits (n : ℕ) : ∀ a b : ℕ → ℕ, (∀ i < n, a i < 32) → (∀ i < n, b i < 32) → ∑ i ∈ range n, a i * 32 ^ i = ∑ i ∈ range n, b i * 32 ^ i → ∀ i < n, a i = b i := by
  induction n with
  | zero => intro a b _ _ _ i hi; omega
  | succ n ih =>
    intro a b ha hb h i hi
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at h
    have e : ∀ c : ℕ → ℕ, ∑ i ∈ range n, c (i + 1) * 32 ^ (i + 1) = 32 * ∑ i ∈ range n, c (i + 1) * 32 ^ i := fun c => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, e, pow_zero, mul_one, mul_one] at h
    have a0 := ha 0 (by omega)
    have b0 := hb 0 (by omega)
    rcases i with _ | i
    · omega
    · exact ih (fun i => a (i + 1)) (fun i => b (i + 1)) (fun i hi => ha _ (by omega)) (fun i hi => hb _ (by omega)) (by omega) i (by omega)

lemma digits_fin {a b : Fin 112 → ℕ} (ha : ∀ i, a i < 32) (hb : ∀ i, b i < 32) (h : ∑ i, a i * 32 ^ i.val = ∑ i, b i * 32 ^ i.val) : a = b := by
  have key := digits 112 (fun i => if h : i < 112 then a ⟨i, h⟩ else 0) (fun i => if h : i < 112 then b ⟨i, h⟩ else 0)
    (fun i hi => by simp only [hi, dif_pos]; exact ha _) (fun i hi => by simp only [hi, dif_pos]; exact hb _) (by
      rw [Finset.sum_range, Finset.sum_range]; simpa using h)
  funext i
  have := key i i.2
  simpa using this

/-- number of common neighbours of two and of three vertices -/
def T2 (u z : Fin 112) : ℕ := ∑ c, if gq39.Adj u c ∧ gq39.Adj c z then 1 else 0
def T3 (u v z : Fin 112) : ℕ := ∑ c, if (gq39.Adj u c ∧ gq39.Adj v c) ∧ gq39.Adj c z then 1 else 0

lemma go_pwl (m : ℕ) (P : Fin 112 → Prop) [DecidablePred P] (h : ∀ c : Fin 112, m.testBit c.val = true ↔ P c) :
    go pwl m = ∑ z : Fin 112, (if P z then 1 else 0) * 32 ^ z.val := by
  rw [go_fin lens.2.2.2.1]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [lens.2.2.2.2]
  by_cases hc : P c
  · rw [if_pos ((h c).2 hc), if_pos hc, one_mul]
  · rw [if_neg (fun hh => hc ((h c).1 hh)), if_neg hc, zero_mul]
lemma sp_eq (u : Fin 112) : sp u = ∑ z : Fin 112, (if gq39.Adj u z then 1 else 0) * 32 ^ z.val := by
  rw [← (row1' u).2.2.1]; exact go_pwl _ _ fun c => (adj_iff u c).symm
lemma J_eq : J = ∑ z : Fin 112, 32 ^ z.val := by decide +kernel

lemma go_spl (m : ℕ) (P : Fin 112 → Prop) [DecidablePred P] (h : ∀ c : Fin 112, m.testBit c.val = true ↔ P c) :
    go spl m = ∑ z : Fin 112, (∑ c, if P c ∧ gq39.Adj c z then 1 else 0) * 32 ^ z.val := by
  rw [go_fin lens.2.2.1]
  have : ∀ c : Fin 112, (if m.testBit c.val then spl.getD c 0 else 0) = ∑ z : Fin 112, (if P c ∧ gq39.Adj c z then 1 else 0) * 32 ^ z.val := by
    intro c
    by_cases hc : P c
    · rw [if_pos ((h c).2 hc)]
      have : spl.getD c 0 = sp c := rfl
      rw [this, sp_eq]; simp only [hc, true_and]
    · rw [if_neg (fun hh => hc ((h c).1 hh))]; simp only [hc, false_and, if_false, zero_mul, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun c _ => this c, Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => by rw [Finset.sum_mul]

lemma deg_nat (u : Fin 112) : ∑ c, (if gq39.Adj u c then 1 else 0) = 30 := by
  rw [← (row1' u).2.1, go_fin (by simp)]
  refine Finset.sum_congr rfl fun c _ => ?_
  have : (List.replicate 112 1).getD c.val 0 = 1 := by
    exact (by decide +kernel : ∀ c : Fin 112, (List.replicate 112 1).getD c.val 0 = 1) c
  rw [this]; simp only [adj_iff]

lemma T2_eq (u z : Fin 112) : T2 u z = if u = z then 30 else if gq39.Adj u z then 2 else 10 := by
  have h := (row1' u).2.2.2
  rw [go_spl (nb u) (fun c => gq39.Adj u c) (fun c => (adj_iff u c).symm), sp_eq, J_eq] at h
  have h' : ∑ z, T2 u z * 32 ^ z.val + 8 * ∑ z, (if gq39.Adj u z then 1 else 0) * 32 ^ z.val = 10 * ∑ z : Fin 112, 32 ^ z.val + 20 * 32 ^ u.val := h
  have h3 : ∑ z, (if u = z then 30 else if gq39.Adj u z then 2 else 10) * 32 ^ z.val + 8 * ∑ z, (if gq39.Adj u z then 1 else 0) * 32 ^ z.val
      = 10 * ∑ z : Fin 112, 32 ^ z.val + 20 * 32 ^ u.val := by
    have : 20 * 32 ^ u.val = ∑ z : Fin 112, (if u = z then 20 else 0) * 32 ^ z.val := by simp
    rw [this, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases a : u = z
    · subst a; simp; ring
    · by_cases b : gq39.Adj u z <;> simp [a, b]; ring
  have h2 := Nat.add_right_cancel (h'.trans h3.symm)
  have key := digits_fin (a := fun z => T2 u z) (b := fun z => if u = z then 30 else if gq39.Adj u z then 2 else 10) (fun z => ?_) (fun z => by split_ifs <;> norm_num) h2
  · exact congrFun key z
  · have : T2 u z ≤ 30 := by
      rw [← deg_nat u]
      refine Finset.sum_le_sum fun c _ => ?_
      by_cases a : gq39.Adj u c <;> by_cases b : gq39.Adj c z <;> simp [a, b]
    exact lt_of_le_of_lt this (by norm_num)

/-- common neighbours of `u`, `v` (not adjacent) and `z`: 4 if `z` is another vertex adjacent to neither, 0 if `z` is adjacent to both -/
lemma T3_eq {u v : Fin 112} (huv : u ≠ v) (h1 : ¬ gq39.Adj u v) (z : Fin 112) :
    T3 u v z + 3 * (if gq39.Adj u z then 1 else 0) + 3 * (if gq39.Adj v z then 1 else 0)
      = 4 + 2 * (if gq39.Adj u z ∧ gq39.Adj v z then 1 else 0) + 6 * ((if u = z then 1 else 0) + if v = z then 1 else 0) := by
  have h := F4 u v huv h1
  have bits : ∀ c : Fin 112, (nb u &&& nb v).testBit c.val = true ↔ gq39.Adj u c ∧ gq39.Adj v c := fun c => by
    rw [Nat.testBit_and, Bool.and_eq_true, ← adj_iff, ← adj_iff]
  rw [go_spl _ (fun c => gq39.Adj u c ∧ gq39.Adj v c) bits, go_pwl _ (fun c => gq39.Adj u c ∧ gq39.Adj v c) bits, sp_eq, sp_eq, J_eq] at h
  have pu : ∀ x : Fin 112, 32 ^ x.val = ∑ z : Fin 112, (if x = z then 1 else 0) * 32 ^ z.val := fun x => by simp
  have T3le : ∀ z, T3 u v z ≤ 10 := fun z => by
    have := T2_eq u v
    rw [if_neg huv, if_neg h1] at this
    rw [← this]
    refine Finset.sum_le_sum fun c _ => ?_
    by_cases a : gq39.Adj u c <;> by_cases b : gq39.Adj v c <;> by_cases d : gq39.Adj c z <;> simp [a, b, d, gq39.adj_comm c v]
  have key := digits_fin (a := fun z => T3 u v z + 3 * (if gq39.Adj u z then 1 else 0) + 3 * (if gq39.Adj v z then 1 else 0))
    (b := fun z => 4 + 2 * (if gq39.Adj u z ∧ gq39.Adj v z then 1 else 0) + 6 * ((if u = z then 1 else 0) + if v = z then 1 else 0))
    (fun z => by have := T3le z; split_ifs <;> omega) (fun z => by split_ifs <;> omega) (by
      have l : ∑ z : Fin 112, (T3 u v z + 3 * (if gq39.Adj u z then 1 else 0) + 3 * (if gq39.Adj v z then 1 else 0)) * 32 ^ z.val
          = ∑ z : Fin 112, T3 u v z * 32 ^ z.val + 3 * ∑ z : Fin 112, (if gq39.Adj u z then 1 else 0) * 32 ^ z.val + 3 * ∑ z : Fin 112, (if gq39.Adj v z then 1 else 0) * 32 ^ z.val := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ => by ring
      have r : ∑ z : Fin 112, (4 + 2 * (if gq39.Adj u z ∧ gq39.Adj v z then 1 else 0) + 6 * ((if u = z then 1 else 0) + if v = z then 1 else 0)) * 32 ^ z.val
          = 4 * ∑ z : Fin 112, 32 ^ z.val + 2 * ∑ z : Fin 112, (if gq39.Adj u z ∧ gq39.Adj v z then 1 else 0) * 32 ^ z.val + 6 * (32 ^ u.val + 32 ^ v.val) := by
        rw [pu u, pu v, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ => by ring
      rw [l, r]; exact h)
  exact congrFun key z

/-! ### `α ≤ 16` -/
/-- adjacency as a real number -/
def e (u v : Fin 112) : ℝ := if gq39.Adj u v then 1 else 0
lemma e_symm (u v : Fin 112) : e u v = e v u := by unfold e; simp only [gq39.adj_comm]
lemma e01 (u v : Fin 112) : e u v * e u v = e u v := by unfold e; split_ifs <;> norm_num

lemma sum1 (o : Fin 112) : ∑ x, e x o = 30 := by
  have := deg_nat o
  simp only [e_symm _ o]; unfold e; exact_mod_cast this
lemma sum2 (o o' : Fin 112) : ∑ x, e x o * e x o' = T2 o o' := by
  unfold T2 e; push_cast
  exact Finset.sum_congr rfl fun x _ => by by_cases a : gq39.Adj o x <;> by_cases b : gq39.Adj x o' <;> simp [a, b, gq39.adj_comm x o]
lemma sum3 (o o' p : Fin 112) : ∑ x, e x o * e x o' * e x p = T3 o o' p := by
  unfold T3 e; push_cast
  exact Finset.sum_congr rfl fun x _ => by
    by_cases a : gq39.Adj o x <;> by_cases b : gq39.Adj o' x <;> by_cases c : gq39.Adj x p <;> simp [a, b, c, gq39.adj_comm x o, gq39.adj_comm x o']

theorem alpha_le : gq39.indepNum ≤ 16 := by
  by_contra hc
  push Not at hc
  obtain ⟨I, hI⟩ := gq39.exists_isNIndepSet_indepNum
  obtain ⟨O, hOI, hO⟩ := Finset.exists_subset_card_eq (s := I) (n := 17) (by rw [hI.card_eq]; exact hc)
  have ind : ∀ a ∈ O, ∀ b ∈ O, ¬ gq39.Adj a b := fun a ha b hb h => hI.isIndepSet (hOI ha) (hOI hb) h.ne h
  let t : Fin 112 → ℝ := fun x => ∑ o ∈ O, e x o
  have cO : ((O.card : ℕ) : ℝ) = 17 := by rw [hO]; norm_num
  have t0 : ∀ x ∈ O, t x = 0 := fun x hx => Finset.sum_eq_zero fun o ho => by unfold e; rw [if_neg (ind x hx o ho)]
  -- `t x` is the size of `O ∩ N(x)`
  have tn : ∀ x, t x = ((O.filter fun o => gq39.Adj x o).card : ℝ) := fun x => by simp only [t, e, Finset.sum_boole]
  -- `t ≤ 10`
  have t10 : ∀ x, t x ≤ 10 := by
    intro x
    rw [tn]
    set A := O.filter fun o => gq39.Adj x o with hA
    have mA : ∀ o ∈ A, o ∈ O ∧ gq39.Adj x o := fun o ho => mem_filter.1 ho
    -- closed triangles through `x`: disjoint sets of size 3 in `N(x)`
    let Q : Fin 112 → Finset (Fin 112) := fun o => insert o (univ.filter fun c => gq39.Adj x c ∧ gq39.Adj c o)
    have cQ : ∀ o ∈ A, (Q o).card = 3 := fun o ho => by
      rw [Finset.card_insert_of_notMem (by simp)]
      have := T2_eq x o
      rw [if_neg (mA o ho).2.ne, if_pos (mA o ho).2, T2, ← Finset.card_filter] at this
      rw [this]
    have dj : ∀ o ∈ A, ∀ o' ∈ A, o ≠ o' → Disjoint (Q o) (Q o') := by
      intro o ho o' ho' hne
      have hn := ind o (mA o ho).1 o' (mA o' ho').1
      have h3 := T3_eq hne hn x
      have ax := (mA o ho).2.symm
      have ax' := (mA o' ho').2.symm
      simp only [ax, ax', and_self, if_true, ax.ne, ax'.ne, if_false] at h3
      have h3 : T3 o o' x = 0 := by omega
      have h4 : ∀ c, ¬ ((gq39.Adj o c ∧ gq39.Adj o' c) ∧ gq39.Adj c x) := fun c hc => by
        have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).1 h3 c (mem_univ c)
        rw [if_pos hc] at this; exact one_ne_zero this
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      simp only [Q, Finset.mem_insert, mem_filter, mem_univ, true_and] at hc1 hc2
      rcases hc1 with rfl | ⟨b1, b2⟩ <;> rcases hc2 with h | ⟨d1, d2⟩
      · exact hne h
      · exact hn d2
      · subst h; exact hn b2.symm
      · exact h4 c ⟨⟨b2.symm, d2.symm⟩, b1.symm⟩
    have hU : (A.biUnion Q).card ≤ 30 := by
      have : A.biUnion Q ⊆ univ.filter fun c => gq39.Adj x c := by
        intro c hc
        obtain ⟨o, ho, hc⟩ := Finset.mem_biUnion.1 hc
        simp only [Q, Finset.mem_insert, mem_filter, mem_univ, true_and] at hc
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        rcases hc with rfl | hc
        · exact (mA _ ho).2
        · exact hc.1
      refine (Finset.card_le_card this).trans (le_of_eq ?_)
      rw [Finset.card_filter]; exact deg_nat x
    rw [Finset.card_biUnion dj, Finset.sum_congr rfl cQ, Finset.sum_const, smul_eq_mul] at hU
    exact_mod_cast (by omega : A.card ≤ 10)
  -- the polynomial `(10 - t)(t - 5)(t - 6) ≥ 0`
  have pos : ∀ x, 0 ≤ (10 - t x) * ((t x - 5) * (t x - 6)) := fun x => by
    refine mul_nonneg (by linarith [t10 x]) ?_
    rw [tn]
    generalize (O.filter fun o => gq39.Adj x o).card = k
    rcases Nat.lt_or_ge k 6 with h | h
    · have : (k : ℝ) ≤ 5 := by exact_mod_cast Nat.lt_succ_iff.1 h
      nlinarith
    · have : (6 : ℝ) ≤ k := by exact_mod_cast h
      nlinarith
  -- moments
  have m1 : ∑ x, t x = 510 := by
    simp only [t]; rw [Finset.sum_comm]; simp only [sum1, Finset.sum_const, nsmul_eq_mul, cO]; norm_num
  have v2 : ∀ o ∈ O, ∀ o' ∈ O, (T2 o o' : ℝ) = 10 + if o = o' then 20 else 0 := fun o ho o' ho' => by
    rw [T2_eq]; by_cases h : o = o'
    · simp [h]; norm_num
    · simp [h, ind o ho o' ho']
  have cs : ∀ o ∈ O, ∀ y : ℝ, ∑ o' ∈ O, (if o = o' then y else 0) = y := fun o ho y => by rw [Finset.sum_ite_eq, if_pos ho]
  have m2 : ∑ x, t x ^ 2 = 3230 := by
    have : ∀ x, t x ^ 2 = ∑ o ∈ O, ∑ o' ∈ O, e x o * e x o' := fun x => by simp only [t]; rw [sq, Finset.sum_mul_sum]
    simp only [this]
    rw [Finset.sum_comm]
    have : ∀ o ∈ O, ∑ x, ∑ o' ∈ O, e x o * e x o' = 190 := fun o ho => by
      rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl fun o' ho' => by rw [sum2, v2 o ho o' ho'], Finset.sum_add_distrib, cs o ho, Finset.sum_const, nsmul_eq_mul, cO]; norm_num
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, cO]; norm_num
  have m3 : ∑ x, t x ^ 3 = 24990 := by
    have : ∀ x, t x ^ 3 = ∑ o ∈ O, ∑ o' ∈ O, ∑ p ∈ O, e x o * e x o' * e x p := fun x => by
      simp only [t]; rw [pow_succ, sq, Finset.sum_mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun o _ => by rw [Finset.sum_mul_sum]
    simp only [this]
    rw [Finset.sum_comm]
    have : ∀ o ∈ O, ∑ x, ∑ o' ∈ O, ∑ p ∈ O, e x o * e x o' * e x p = 1470 := fun o ho => by
      rw [Finset.sum_comm]
      have : ∀ o' ∈ O, ∑ x, ∑ p ∈ O, e x o * e x o' * e x p = 80 + if o = o' then 110 else 0 := fun o' ho' => by
        rw [Finset.sum_comm]
        by_cases hoo : o = o'
        · subst hoo
          rw [if_pos rfl, Finset.sum_congr rfl fun p hp => by rw [Finset.sum_congr rfl fun x _ => by rw [e01], sum2, v2 o ho p hp], Finset.sum_add_distrib, cs o ho,
            Finset.sum_const, nsmul_eq_mul, cO]; norm_num
        · rw [if_neg hoo]
          have : ∀ p ∈ O, ∑ x, e x o * e x o' * e x p = 4 + (if o = p then 6 else 0) + if o' = p then 6 else 0 := fun p hp => by
            rw [sum3]
            have := T3_eq hoo (ind o ho o' ho') p
            simp only [ind o ho p hp, ind o' ho' p hp, false_and, if_false] at this
            have : T3 o o' p = 4 + 6 * ((if o = p then 1 else 0) + if o' = p then 1 else 0) := by omega
            rw [this]; push_cast; split_ifs <;> norm_num
          rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_add_distrib, cs o ho, cs o' ho', Finset.sum_const, nsmul_eq_mul, cO]; norm_num
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, cs o ho, Finset.sum_const, nsmul_eq_mul, cO]; norm_num
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, cO]; norm_num
  -- the sum over the vertices outside `O` is negative
  have tot : ∑ x ∈ Oᶜ, (10 - t x) * ((t x - 5) * (t x - 6)) = -60 := by
    have a := Finset.sum_add_sum_compl O fun x => (10 - t x) * ((t x - 5) * (t x - 6))
    have b : ∑ x ∈ O, (10 - t x) * ((t x - 5) * (t x - 6)) = 5100 := by
      rw [Finset.sum_congr rfl fun x hx => by rw [t0 x hx], Finset.sum_const, nsmul_eq_mul, cO]; norm_num
    have c : ∑ x, (10 - t x) * ((t x - 5) * (t x - 6)) = 5040 := by
      have : ∀ x, (10 - t x) * ((t x - 5) * (t x - 6)) = 300 - 140 * t x + 21 * t x ^ 2 - t x ^ 3 := fun x => by ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, m1, m2, m3]
      simp; norm_num
    linarith
  have := Finset.sum_nonneg fun x (_ : x ∈ Oᶜ) => pos x
  rw [tot] at this; norm_num at this
end G39
end LapEnergy
#print axioms LapEnergy.G39.alpha_le
