/- Trivially perfect graphs: `tr (L - c I)^+ ≥ τ + β tr(L - c I)` with `β = 1 - 1/m`, `m = ⌈c⌉`, by induction over vertex sets. -/
import ClsTools

open Matrix Finset

universe u

namespace LapEnergy
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- the projection onto the vectors on `S` with sum 0 -/
noncomputable def QJ (S : Finset V) : Matrix V V ℝ := Matrix.of fun u v => if u ∈ S ∧ v ∈ S then (if u = v then 1 else 0) - 1 / (S.card : ℝ) else 0

lemma QJ_row (S : Finset V) (u : V) : ∑ v, QJ S u v = 0 := by
  unfold QJ
  simp only [Matrix.of_apply]
  by_cases hu : u ∈ S
  · have c0 : (S.card : ℝ) ≠ 0 := by have := Finset.card_pos.2 ⟨u, hu⟩; positivity
    have : ∀ v, (if u ∈ S ∧ v ∈ S then (if u = v then (1 : ℝ) else 0) - 1 / S.card else 0) = (if u = v then 1 else 0) - if v ∈ S then 1 / (S.card : ℝ) else 0 := by
      intro v; by_cases hv : v ∈ S
      · simp [hu, hv]
      · have : u ≠ v := fun h => hv (h ▸ hu)
        simp [hv, this]
    rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos (mem_univ _), Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp; simp
  · simp [hu]

lemma QJ_prj (S : Finset V) : Prj S (QJ S) := by
  have sy : ∀ u v, QJ S u v = QJ S v u := fun u v => by simp only [QJ, Matrix.of_apply, and_comm (a := u ∈ S), eq_comm (a := u)]
  have su : ∀ u v, u ∉ S → QJ S u v = 0 := fun u v hu => by simp [QJ, hu]
  refine ⟨sy, ?_, su⟩
  ext u v
  rw [Matrix.mul_apply]
  by_cases hu : u ∈ S
  · by_cases hv : v ∈ S
    · have : ∀ w, QJ S u w * QJ S w v = QJ S u w * (if w = v then 1 else 0) - QJ S u w * (1 / (S.card : ℝ)) := by
        intro w
        by_cases hw : w ∈ S
        · rw [show QJ S w v = (if w = v then 1 else 0) - 1 / (S.card : ℝ) by simp [QJ, hw, hv]]; ring
        · rw [sy u w, su w u hw]; ring
      rw [Finset.sum_congr rfl fun w _ => this w, Finset.sum_sub_distrib, ← Finset.sum_mul, QJ_row]; simp
    · rw [sy u v, su v u hv]; exact Finset.sum_eq_zero fun w _ => by rw [sy w v, su v w hv, mul_zero]
  · rw [su u v hu]; exact Finset.sum_eq_zero fun w _ => by rw [su u w hu, zero_mul]

lemma QJ_F (S : Finset V) (hS : S.Nonempty) (c : ℝ) : Fq G S c (QJ S) = E2 G S - c * ((S.card : ℝ) - 1) := by
  have c0 : (S.card : ℝ) ≠ 0 := by have := Finset.card_pos.2 hS; positivity
  unfold Fq E2
  have a : ∀ u ∈ S, ∀ v ∈ S, (if G.Adj u v then QJ S u u - QJ S u v else 0) = if G.Adj u v then (1 : ℝ) else 0 := by
    intro u hu v hv
    split_ifs with h
    · simp [QJ, hu, hv, h.ne]
    · rfl
  have b : ∀ u ∈ S, QJ S u u = 1 - 1 / (S.card : ℝ) := fun u hu => by simp [QJ, hu]
  rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl (a u hu), Finset.sum_congr rfl b, Finset.sum_const, nsmul_eq_mul]
  congr 2; field_simp

/-- `-|B|` at `r`, 1 on `B` -/
noncomputable def wv (r : V) (B : Finset V) (v : V) : ℝ := if v = r then -(B.card : ℝ) else if v ∈ B then 1 else 0
lemma wv_r (r : V) (B : Finset V) : wv r B r = -(B.card : ℝ) := if_pos rfl
lemma wv_B {r : V} {B : Finset V} (hr : r ∉ B) {v : V} (hv : v ∈ B) : wv r B v = 1 := by
  unfold wv; rw [if_neg (fun h => hr (by rw [← h]; exact hv)), if_pos hv]
lemma wv_0 {r : V} {B : Finset V} {v : V} (h : v ≠ r) (hv : v ∉ B) : wv r B v = 0 := by unfold wv; rw [if_neg h, if_neg hv]

/-- rank one projection for a vertex `r` joined to all of `B` -/
noncomputable def QW (r : V) (B : Finset V) : Matrix V V ℝ := Matrix.of fun u v => wv r B u * wv r B v / (B.card * (B.card + 1))

lemma sum_rB (r : V) (B : Finset V) (hr : r ∉ B) (f : V → ℝ) (h0 : ∀ v, v ≠ r → v ∉ B → f v = 0) : ∑ v, f v = f r + ∑ v ∈ B, f v := by
  rw [← Finset.sum_subset (Finset.subset_univ (insert r B)) (fun v _ hv => h0 v (fun h => hv (by simp [h])) (fun h => hv (by simp [h]))), Finset.sum_insert hr]

lemma QW_prj (r : V) (B : Finset V) (hr : r ∉ B) (hB : B.Nonempty) : Prj (insert r B) (QW r B) := by
  have b0 : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.2 hB
  refine ⟨fun u v => by simp only [QW, Matrix.of_apply]; ring, ?_, fun u v hu => ?_⟩
  · ext u v
    rw [Matrix.mul_apply]
    simp only [QW, Matrix.of_apply]
    rw [sum_rB r B hr _ (fun w h1 h2 => by rw [wv_0 h1 h2]; simp), wv_r]
    have : ∀ w ∈ B, wv r B u * wv r B w / (B.card * (B.card + 1)) * (wv r B w * wv r B v / (B.card * (B.card + 1))) = wv r B u * wv r B v / (B.card * (B.card + 1)) ^ 2 := by
      intro w hw; rw [wv_B hr hw]; field_simp
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    field_simp
  · simp only [Finset.mem_insert, not_or] at hu; simp only [QW, Matrix.of_apply]; rw [wv_0 hu.1 hu.2]; simp

lemma QW_row (r : V) (B : Finset V) (hr : r ∉ B) (u : V) : ∑ v, QW r B u v = 0 := by
  simp only [QW, Matrix.of_apply]
  rw [← Finset.sum_div, ← Finset.mul_sum, sum_rB r B hr _ (fun w h1 h2 => wv_0 h1 h2), wv_r, Finset.sum_congr rfl fun w hw => wv_B hr hw]
  simp

section join
variable {r : V} {B : Finset V} (hr : r ∉ B) (hu : ∀ v ∈ B, G.Adj r v)
include hr hu

lemma E2_insert : E2 G (insert r B) = E2 G B + 2 * B.card := by
  unfold E2
  have a : ∀ u ∈ B, ∑ v ∈ insert r B, (if G.Adj u v then (1 : ℝ) else 0) = 1 + ∑ v ∈ B, (if G.Adj u v then (1 : ℝ) else 0) := fun u hu' => by
    rw [Finset.sum_insert hr, if_pos (hu u hu').symm]
  have b : ∑ v ∈ B, (if G.Adj r v then (1 : ℝ) else 0) = B.card := by rw [Finset.sum_congr rfl fun v hv => if_pos (hu v hv)]; simp
  rw [Finset.sum_insert hr, Finset.sum_insert hr, if_neg (G.irrefl), b, Finset.sum_congr rfl a, Finset.sum_add_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul]; ring

lemma Fq_insert (c : ℝ) {P : Matrix V V ℝ} (hP : Prj B P) (h0 : ∀ u, ∑ v, P u v = 0) (hB : B.Nonempty) :
    Prj (insert r B) (P + QW r B) ∧ (∀ u, ∑ v, (P + QW r B) u v = 0) ∧ Fq G (insert r B) c (P + QW r B) = Fq G B (c - 1) P + ((B.card : ℝ) + 1 - c) := by
  have b0 : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.2 hB
  have hQ := QW_prj r B hr hB
  have sB : ∀ u, ∑ v ∈ B, P u v = 0 := fun u => by
    rw [← h0 u]; exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hP.supp' u v hv
  refine ⟨(hP.mono (Finset.subset_insert _ _)).add (T := B) hQ ?_, fun u => ?_, ?_⟩
  · ext u v
    rw [Matrix.mul_apply, sum_rB r B hr _ (fun w _ h2 => by rw [hP.supp' u w h2, zero_mul]), hP.supp' u r hr, zero_mul, zero_add]
    have : ∀ w ∈ B, P u w * QW r B w v = P u w * (wv r B v / (B.card * (B.card + 1))) := by
      intro w hw; simp only [QW, Matrix.of_apply]; rw [wv_B hr hw, one_mul]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, sB, zero_mul]; rfl
  · simp only [Matrix.add_apply, Finset.sum_add_distrib, h0, QW_row r B hr, add_zero]
  · have q1 : QW r B r r = B.card / (B.card + 1) := by simp only [QW, Matrix.of_apply, wv_r]; field_simp
    have q2 : ∀ v ∈ B, QW r B r v = -(1 / (B.card + 1)) := fun v hv => by
      simp only [QW, Matrix.of_apply, wv_r]; rw [wv_B hr hv]; field_simp
    have q3 : ∀ u ∈ B, QW r B u r = -(1 / (B.card + 1)) := fun u hu => by rw [hQ.symm]; exact q2 u hu
    have q4 : ∀ u ∈ B, ∀ v ∈ B, QW r B u v = 1 / (B.card * (B.card + 1)) := fun u hu v hv => by
      simp only [QW, Matrix.of_apply]; rw [wv_B hr hu, wv_B hr hv, one_mul]
    unfold Fq
    rw [Finset.sum_insert hr, Finset.sum_insert hr, Finset.sum_insert hr, if_neg (G.irrefl)]
    simp only [Matrix.add_apply]
    have a1 : ∑ v ∈ B, (if G.Adj r v then P r r + QW r B r r - (P r v + QW r B r v) else 0) = B.card := by
      rw [Finset.sum_congr rfl fun v hv => by rw [if_pos (hu v hv), q1, q2 v hv, hP.supp r r hr, hP.supp r v hr], Finset.sum_const, nsmul_eq_mul]
      field_simp; ring
    have a2 : ∀ u ∈ B, ∑ v ∈ insert r B, (if G.Adj u v then P u u + QW r B u u - (P u v + QW r B u v) else 0) = P u u + 1 / B.card + ∑ v ∈ B, (if G.Adj u v then P u u - P u v else 0) := by
      intro u hu'
      rw [Finset.sum_insert hr, if_pos (hu u hu').symm, q3 u hu', q4 u hu' u hu', hP.supp' u r hr]
      congr 1
      · field_simp; ring
      · exact Finset.sum_congr rfl fun v hv => by rw [q4 u hu' v hv]; split_ifs <;> ring
    have a3 : ∑ u ∈ B, (P u u + QW r B u u) = ∑ u ∈ B, P u u + 1 / (B.card + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_congr (s₁ := B) (f := fun u => QW r B u u) rfl fun u hu' => q4 u hu' u hu', Finset.sum_const, nsmul_eq_mul]
      congr 1; field_simp
    rw [a1, Finset.sum_congr rfl a2, a3, q1, hP.supp r r hr, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp; ring
end join

/-- every non-empty subset of `S` has a vertex joined to all others, or is a disjoint union of two non-empty parts without edges between them -/
def TPset (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ T ⊆ S, T.Nonempty → (∃ r ∈ T, ∀ v ∈ T, v ≠ r → G.Adj r v) ∨ ∃ A B, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = T ∧ ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y

/-- the induction: `S` is a trivially perfect graph below a path of `j` ancestors, `c = C - j` -/
lemma tp_ind {m : ℕ} {C : ℝ} (hm : (m : ℝ) - 1 < C) (hm' : C ≤ m) (m1 : 1 ≤ m) (k : ℕ) : ∀ (S : Finset V) (j : ℕ), S.card = k → S.Nonempty → TPset G S → (j : ℝ) ≤ C →
    ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧ ∃ Q, Prj S Q ∧ (∀ u, ∑ v, Q u v = 0) ∧
      ((S.card : ℝ) - I.card) + (1 - 1 / m) * (E2 G S - (C - j) * S.card) + j * (C - j + 1 - S.card) / m ≤ Fq G S (C - j) Q := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast m1
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro S j hk hne hTP hj
  rcases hTP S (Finset.Subset.refl _) hne with ⟨r, hr, huniv⟩ | ⟨A, B, hA, hB, hd, rfl, hAB⟩
  · by_cases h1 : S = {r}
    · subst h1
      refine ⟨{r}, Finset.Subset.refl _, by simp, 0, Prj.zero _, by simp, ?_⟩
      have e : E2 G {r} = 0 := by simp [E2]
      have f : Fq G {r} (C - j) (0 : Matrix V V ℝ) = 0 := by simp [Fq]
      rw [e, f, Finset.card_singleton]; push_cast
      have : ((j : ℝ) - (m - 1)) * (C - j) ≤ 0 := by
        rcases (sub_nonneg.2 hj).eq_or_lt with h | h
        · rw [← h]; simp
        · have : j < m := by exact_mod_cast (show (j : ℝ) < m by linarith)
          have : (j : ℝ) + 1 ≤ m := by exact_mod_cast this
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) h.le
      have e2 : ((1 : ℝ) - 1) + (1 - 1 / m) * (0 - (C - j) * 1) + j * (C - j + 1 - 1) / m = ((j : ℝ) - (m - 1)) * (C - j) / m := by field_simp; ring
      rw [e2]; exact div_nonpos_of_nonpos_of_nonneg this m0.le
    · let B := S.erase r
      have rB : r ∉ B := Finset.notMem_erase r S
      have SB : S = insert r B := (Finset.insert_erase hr).symm
      have Bne : B.Nonempty := by
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
        exact h1 (by rw [SB, h]; rfl)
      have hu : ∀ v ∈ B, G.Adj r v := fun v hv => huniv v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv)
      have cS : (S.card : ℝ) = B.card + 1 := by rw [SB, Finset.card_insert_of_notMem rB]; push_cast; ring
      have b1 : (1 : ℝ) ≤ B.card := by exact_mod_cast Finset.card_pos.2 Bne
      have eS : E2 G S = E2 G B + 2 * B.card := by rw [SB]; exact E2_insert rB hu
      rcases le_total (C - j) 1 with hc | hc
      · -- the vector of ones
        refine ⟨{r}, Finset.singleton_subset_iff.2 hr, by simp, QJ S, QJ_prj S, QJ_row S, ?_⟩
        rw [QJ_F S hne, cS, eS, Finset.card_singleton]; push_cast
        have e0 : 0 ≤ E2 G B := Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by split_ifs <;> norm_num
        have j1 : (m : ℝ) - 1 ≤ j := by
          have : m < j + 2 := by exact_mod_cast (show (m : ℝ) < j + 2 by linarith)
          have : (m : ℝ) ≤ j + 1 := by exact_mod_cast (by omega : m ≤ j + 1)
          linarith
        have hc0 : 0 ≤ C - j := sub_nonneg.2 hj
        generalize C - (j : ℝ) = c at *
        generalize (B.card : ℝ) = n at *
        have k1 := mul_nonneg (sub_nonneg.2 j1) (show 0 ≤ n - c by linarith)
        have k2 := mul_nonneg (show 0 ≤ n by linarith) (sub_nonneg.2 hc)
        rw [← sub_nonneg]
        have e : E2 G B + 2 * n - c * (n + 1 - 1) - (n + 1 - 1 + (1 - 1 / m) * (E2 G B + 2 * n - c * (n + 1)) + j * (c + 1 - (n + 1)) / m)
            = (E2 G B + ((j : ℝ) - (m - 1)) * (n - c) + n * (1 - c)) / m := by field_simp; ring
        rw [e]; exact div_nonneg (by linarith) m0.le
      · obtain ⟨I, hI, iI, P, hP, h0, H⟩ := ih B.card (by rw [← hk]; exact Finset.card_erase_lt_of_mem hr) B (j + 1) rfl Bne
          (fun T hT => hTP T (hT.trans (Finset.erase_subset _ _))) (by push_cast; linarith)
        obtain ⟨p1, p2, p3⟩ := Fq_insert (G := G) rB hu (C - j) hP h0 Bne
        rw [← SB] at p1 p3
        refine ⟨I, hI.trans (Finset.erase_subset _ _), iI, P + QW r B, p1, p2, ?_⟩
        rw [p3, eS, cS]
        push_cast at H
        rw [show C - ((j : ℝ) + 1) = C - j - 1 by ring] at H
        generalize C - (j : ℝ) = c at *
        generalize (B.card : ℝ) = n at *
        have e : (n + 1 - I.card) + (1 - 1 / m) * (E2 G B + 2 * n - c * (n + 1)) + j * (c + 1 - (n + 1)) / m
            = (n - I.card) + (1 - 1 / m) * (E2 G B - (c - 1) * n) + (j + 1) * (c - 1 + 1 - n) / m + (n + 1 - c) := by field_simp; ring
        rw [e]; linarith
  · have cAB := Finset.card_union_of_disjoint hd
    have a1 := Finset.card_pos.2 hA
    have b1 := Finset.card_pos.2 hB
    obtain ⟨I, hI, iI, P, hP, h0, H⟩ := ih A.card (by omega) A j rfl hA (fun T hT => hTP T (hT.trans Finset.subset_union_left)) hj
    obtain ⟨J, hJ, iJ, Q, hQ, h0', H'⟩ := ih B.card (by omega) B j rfl hB (fun T hT => hTP T (hT.trans Finset.subset_union_right)) hj
    refine ⟨I ∪ J, Finset.union_subset_union hI hJ, indep_union hI hJ iI iJ hAB, P + Q,
      (hP.mono Finset.subset_union_left).add (T := B) (hQ.mono Finset.subset_union_right) (hP.mul_disj hQ hd), fun u => by simp only [Matrix.add_apply, Finset.sum_add_distrib, h0, h0', add_zero], ?_⟩
    rw [Fq_union hd hAB hP hQ, E2_union hd hAB, cAB, Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left hI (Finset.disjoint_of_subset_right hJ hd))]
    push_cast
    have hc0 : 0 ≤ C - j := sub_nonneg.2 hj
    have k1 : 0 ≤ (j : ℝ) * (C - j + 1) / m := by positivity
    generalize C - (j : ℝ) = c at *
    have e : (j : ℝ) * (c + 1 - (A.card + B.card)) / m = j * (c + 1 - A.card) / m + j * (c + 1 - B.card) / m - j * (c + 1) / m := by ring
    rw [e]; linarith

/-- trivially perfect sets satisfy the inequality with `β = 1 - 1/m` -/
theorem Wset_of_TP {m : ℕ} {c : ℝ} (hm : (m : ℝ) - 1 < c) (hm' : c ≤ m) (m1 : 1 ≤ m) {S : Finset V} (hS : S.Nonempty) (h : TPset G S) : Wset G 1 (1 - 1 / m) c S := by
  have m1' : (1 : ℝ) ≤ m := by exact_mod_cast m1
  obtain ⟨I, hI, iI, Q, hQ, -, H⟩ := tp_ind (G := G) hm hm' m1 _ S 0 rfl hS h (by push_cast; linarith)
  refine ⟨I, hI, iI, Q, hQ, ?_⟩
  simpa using H
end LapEnergy
#print axioms LapEnergy.Wset_of_TP
