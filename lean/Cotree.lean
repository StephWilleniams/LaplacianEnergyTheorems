/- Cographs: cotrees, their Laplacian spectrum, and the theorem that a set without induced P₄ comes from a cotree. -/
import ClassesA

open Matrix Finset

universe u

namespace LapEnergy

/-- cotrees: a cograph is built from single vertices by disjoint unions and joins -/
inductive CT where
  | leaf
  | union (s t : CT)
  | join (s t : CT)

namespace CT
/-- number of vertices -/
def n : CT → ℕ
  | leaf => 1
  | union s t => n s + n t
  | join s t => n s + n t
/-- independence number -/
def α : CT → ℕ
  | leaf => 1
  | union s t => α s + α t
  | join s t => max (α s) (α t)
/-- degree sum -/
def z : CT → ℕ
  | leaf => 0
  | union s t => z s + z t
  | join s t => z s + z t + 2 * (n s * n t)
/-- Laplacian eigenvalues, without one eigenvalue 0 -/
def sp : CT → List ℕ
  | leaf => []
  | union s t => 0 :: (sp s ++ sp t)
  | join s t => (n s + n t) :: ((sp s).map (· + n t) ++ (sp t).map (· + n s))

/-- `Σ (λ - c)^+` -/
noncomputable def phi (l : List ℕ) (c : ℝ) : ℝ := (l.map fun x : ℕ => max ((x : ℝ) - c) 0).sum
lemma phi_append (l m : List ℕ) (c : ℝ) : phi (l ++ m) c = phi l c + phi m c := by simp [phi]
lemma phi_cons (x : ℕ) (l : List ℕ) (c : ℝ) : phi (x :: l) c = max ((x : ℝ) - c) 0 + phi l c := by simp [phi]
lemma phi_shift (l : List ℕ) (a : ℕ) (c : ℝ) : phi (l.map (· + a)) c = phi l (c - a) := by
  unfold phi; rw [List.map_map]; congr 1; refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp]; push_cast; congr 1; ring
end CT

section
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `|B|` on `A`, `-|A|` on `B` -/
noncomputable def w2 (A B : Finset V) (v : V) : ℝ := if v ∈ A then (B.card : ℝ) else if v ∈ B then -(A.card : ℝ) else 0
noncomputable def QA (A B : Finset V) : Matrix V V ℝ := Matrix.of fun u v => w2 A B u * w2 A B v / (A.card * B.card * (A.card + B.card))

section two
variable {A B : Finset V} (hd : Disjoint A B) (hA : A.Nonempty) (hB : B.Nonempty)
include hd

lemma w2_A {v : V} (h : v ∈ A) : w2 A B v = B.card := if_pos h
lemma w2_B {v : V} (h : v ∈ B) : w2 A B v = -(A.card : ℝ) := by unfold w2; rw [if_neg (Finset.disjoint_right.1 hd h), if_pos h]
omit hd in
lemma w2_0 {v : V} (h : v ∉ A) (h' : v ∉ B) : w2 A B v = 0 := by unfold w2; rw [if_neg h, if_neg h']

lemma sum_AB (f : V → ℝ) (h0 : ∀ v, v ∉ A → v ∉ B → f v = 0) : ∑ v, f v = ∑ v ∈ A, f v + ∑ v ∈ B, f v := by
  rw [← Finset.sum_union hd]
  exact (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => h0 v (fun h => hv (Finset.mem_union_left _ h)) (fun h => hv (Finset.mem_union_right _ h))).symm

lemma QA_row (u : V) : ∑ v, QA A B u v = 0 := by
  simp only [QA, Matrix.of_apply]
  rw [← Finset.sum_div, ← Finset.mul_sum, sum_AB hd _ (fun v h1 h2 => w2_0 h1 h2), Finset.sum_congr rfl fun v hv => w2_A hd hv, Finset.sum_congr (s₁ := B) rfl fun v hv => w2_B hd hv]
  simp; left; right; ring

include hA hB
lemma QA_prj : Prj (A ∪ B) (QA A B) := by
  have a0 : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.2 hA
  have b0 : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.2 hB
  refine ⟨fun u v => by simp only [QA, Matrix.of_apply]; ring, ?_, fun u v hu => ?_⟩
  · ext u v
    rw [Matrix.mul_apply]
    simp only [QA, Matrix.of_apply]
    have : ∀ w, w2 A B u * w2 A B w / (A.card * B.card * (A.card + B.card)) * (w2 A B w * w2 A B v / (A.card * B.card * (A.card + B.card)))
        = w2 A B u * w2 A B v / (A.card * B.card * (A.card + B.card)) ^ 2 * (w2 A B w * w2 A B w) := by intro w; field_simp
    rw [Finset.sum_congr rfl fun w _ => this w, ← Finset.mul_sum, sum_AB hd _ (fun v h1 h2 => by rw [w2_0 h1 h2, zero_mul]),
      Finset.sum_congr rfl fun v hv => by rw [w2_A hd hv], Finset.sum_congr (s₁ := B) rfl fun v hv => by rw [w2_B hd hv]]
    simp only [Finset.sum_const, nsmul_eq_mul]
    field_simp; ring
  · simp only [Finset.mem_union, not_or] at hu; simp only [QA, Matrix.of_apply]; rw [w2_0 hu.1 hu.2]; simp

/-- `x = 1` for a join, `x = 0` for a disjoint union -/
lemma QA_F {x : ℝ} (hx : ∀ u ∈ A, ∀ v ∈ B, (if G.Adj u v then (1 : ℝ) else 0) = x) (c : ℝ) : Fq G (A ∪ B) c (QA A B) = x * (A.card + B.card) - c := by
  have a0 : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.2 hA
  have b0 : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.2 hB
  have hx' : ∀ u ∈ B, ∀ v ∈ A, (if G.Adj u v then (1 : ℝ) else 0) = x := fun u hu v hv => by rw [← hx v hv u hu]; simp only [G.adj_comm]
  have qAA : ∀ u ∈ A, ∀ v ∈ A, QA A B u v = B.card / (A.card * (A.card + B.card)) := fun u hu v hv => by
    simp only [QA, Matrix.of_apply]; rw [w2_A hd hu, w2_A hd hv]; field_simp
  have qBB : ∀ u ∈ B, ∀ v ∈ B, QA A B u v = A.card / (B.card * (A.card + B.card)) := fun u hu v hv => by
    simp only [QA, Matrix.of_apply]; rw [w2_B hd hu, w2_B hd hv]; field_simp
  have qAB : ∀ u ∈ A, ∀ v ∈ B, QA A B u v = -1 / (A.card + B.card) := fun u hu v hv => by
    simp only [QA, Matrix.of_apply]; rw [w2_A hd hu, w2_B hd hv]; field_simp
  have qBA : ∀ u ∈ B, ∀ v ∈ A, QA A B u v = -1 / (A.card + B.card) := fun u hu v hv => by rw [(QA_prj hd hA hB).symm]; exact qAB v hv u hu
  unfold Fq
  rw [Finset.sum_union hd, Finset.sum_union hd]
  have r1 : ∀ u ∈ A, ∑ v ∈ A ∪ B, (if G.Adj u v then QA A B u u - QA A B u v else 0) = x * (B.card / A.card) := by
    intro u hu
    rw [Finset.sum_union hd, Finset.sum_eq_zero (s := A) fun v hv => by rw [qAA u hu u hu, qAA u hu v hv]; simp, zero_add]
    have : ∀ v ∈ B, (if G.Adj u v then QA A B u u - QA A B u v else 0) = x * (1 / A.card) := by
      intro v hv; rw [qAA u hu u hu, qAB u hu v hv, ← hx u hu v hv]; split_ifs
      · field_simp; ring
      · simp
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
  have r2 : ∀ u ∈ B, ∑ v ∈ A ∪ B, (if G.Adj u v then QA A B u u - QA A B u v else 0) = x * (A.card / B.card) := by
    intro u hu
    rw [Finset.sum_union hd, Finset.sum_eq_zero (s := B) fun v hv => by rw [qBB u hu u hu, qBB u hu v hv]; simp, add_zero]
    have : ∀ v ∈ A, (if G.Adj u v then QA A B u u - QA A B u v else 0) = x * (1 / B.card) := by
      intro v hv; rw [qBB u hu u hu, qBA u hu v hv, ← hx' u hu v hv]; split_ifs
      · field_simp; ring
      · simp
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
  rw [Finset.sum_congr rfl r1, Finset.sum_congr rfl r2, Finset.sum_congr rfl fun u hu => qAA u hu u hu, Finset.sum_congr (s₁ := B) rfl fun u hu => qBB u hu u hu]
  simp only [Finset.sum_const, nsmul_eq_mul]
  field_simp; ring
end two

/-- the value of a projection with zero row sums on `A`, seen in the join of `A` and `B` -/
lemma Fq_join {A B : Finset V} (hd : Disjoint A B) (h : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y) {P : Matrix V V ℝ} (hP : Prj A P) (c : ℝ) : Fq G (A ∪ B) c P = Fq G A (c - B.card) P := by
  unfold Fq
  have a1 : ∑ u ∈ B, ∑ v ∈ A ∪ B, (if G.Adj u v then P u u - P u v else 0) = 0 := Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v _ => by
    rw [hP.supp u u (Finset.disjoint_right.1 hd hu), hP.supp u v (Finset.disjoint_right.1 hd hu)]; simp
  have a2 : ∑ u ∈ B, P u u = 0 := Finset.sum_eq_zero fun u hu => hP.supp u u (Finset.disjoint_right.1 hd hu)
  rw [Finset.sum_union hd, Finset.sum_union hd, a1, a2]
  have a3 : ∀ u ∈ A, ∑ v ∈ A ∪ B, (if G.Adj u v then P u u - P u v else 0) = ∑ v ∈ A, (if G.Adj u v then P u u - P u v else 0) + B.card * P u u := by
    intro u hu
    rw [Finset.sum_union hd]; congr 1
    rw [Finset.sum_congr rfl fun v hv => by rw [if_pos (h u hu v hv), hP.supp' u v (Finset.disjoint_right.1 hd hv), sub_zero], Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl a3, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- the graph on `S` has the numbers and the spectrum of the cotree `t` -/
structure Rep (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (t : CT) : Prop where
  card : S.card = t.n
  ne : S.Nonempty
  ind : ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧ I.card = t.α
  deg : E2 G S = t.z
  spec : ∀ c : ℝ, ∃ Q, Prj S Q ∧ (∀ u, ∑ v, Q u v = 0) ∧ Fq G S c Q = CT.phi t.sp c

lemma Rep.leaf (v : V) : Rep G {v} .leaf :=
  ⟨by simp [CT.n], by simp, ⟨{v}, by simp, by simp, by simp [CT.α]⟩, by simp [E2, CT.z], fun c => ⟨0, Prj.zero _, by simp, by simp [Fq, CT.phi, CT.sp]⟩⟩

lemma row_add {P Q : Matrix V V ℝ} (hP : ∀ u, ∑ v, P u v = 0) (hQ : ∀ u, ∑ v, Q u v = 0) : ∀ u, ∑ v, (P + Q) u v = 0 := fun u => by
  simp only [Matrix.add_apply, Finset.sum_add_distrib, hP, hQ, add_zero]

/-- a projection with zero row sums on `A` is orthogonal to the vector `w2` -/
lemma mul_QA {A B S : Finset V} (hd : Disjoint A B) {P : Matrix V V ℝ} (hP : Prj S P) (h0 : ∀ u, ∑ v, P u v = 0) (hS : S = A ∨ S = B) : P * QA A B = 0 := by
  ext u v
  rw [Matrix.mul_apply]
  have key : ∀ x : ℝ, (∀ w ∈ S, w2 A B w = x) → ∑ w, P u w * QA A B w v = 0 := by
    intro x hx
    have : ∀ w, P u w * QA A B w v = P u w * (x * w2 A B v / (A.card * B.card * (A.card + B.card))) := by
      intro w
      by_cases hw : w ∈ S
      · simp only [QA, Matrix.of_apply]; rw [hx w hw]
      · rw [hP.supp' u w hw]; ring
    rw [Finset.sum_congr rfl fun w _ => this w, ← Finset.sum_mul, h0, zero_mul]
  rcases hS with rfl | rfl
  · exact key _ fun w hw => w2_A hd hw
  · exact key _ fun w hw => w2_B hd hw

lemma Rep.union {A B : Finset V} {s t : CT} (hA : Rep G A s) (hB : Rep G B t) (hd : Disjoint A B) (h : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) : Rep G (A ∪ B) (.union s t) := by
  refine ⟨by rw [Finset.card_union_of_disjoint hd, hA.card, hB.card]; rfl, hA.ne.mono Finset.subset_union_left, ?_, ?_, ?_⟩
  · obtain ⟨I, hI, iI, cI⟩ := hA.ind
    obtain ⟨J, hJ, iJ, cJ⟩ := hB.ind
    exact ⟨I ∪ J, Finset.union_subset_union hI hJ, indep_union hI hJ iI iJ h, by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left hI (Finset.disjoint_of_subset_right hJ hd)), cI, cJ]; rfl⟩
  · rw [E2_union hd h, hA.deg, hB.deg]; simp [CT.z]
  · intro c
    obtain ⟨P, hP, p0, fP⟩ := hA.spec c
    obtain ⟨Q, hQ, q0, fQ⟩ := hB.spec c
    have hPQ : Prj (A ∪ B) (P + Q) := (hP.mono Finset.subset_union_left).add (T := B) (hQ.mono Finset.subset_union_right) (hP.mul_disj hQ hd)
    have F : Fq G (A ∪ B) c (P + Q) = CT.phi s.sp c + CT.phi t.sp c := by rw [Fq_union hd h hP hQ, fP, fQ]
    have hφ : CT.phi (CT.union s t).sp c = max (0 - c) 0 + (CT.phi s.sp c + CT.phi t.sp c) := by
      show CT.phi (0 :: (s.sp ++ t.sp)) c = _; rw [CT.phi_cons, CT.phi_append]; simp
    rcases le_total 0 c with hc | hc
    · exact ⟨P + Q, hPQ, row_add p0 q0, by rw [F, hφ, max_eq_right (by linarith), zero_add]⟩
    · refine ⟨P + Q + QA A B, hPQ.add (T := A) (QA_prj hd hA.ne hB.ne) ?_, row_add (row_add p0 q0) (QA_row hd), ?_⟩
      · rw [Matrix.add_mul, mul_QA hd hP p0 (Or.inl rfl), mul_QA hd hQ q0 (Or.inr rfl), add_zero]
      · rw [Fq_add, F, QA_F hd hA.ne hB.ne (x := 0) (fun u hu v hv => if_neg (h u hu v hv)), hφ, max_eq_left (by linarith)]; ring

lemma Rep.join {A B : Finset V} {s t : CT} (hA : Rep G A s) (hB : Rep G B t) (hd : Disjoint A B) (h : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y) : Rep G (A ∪ B) (.join s t) := by
  refine ⟨by rw [Finset.card_union_of_disjoint hd, hA.card, hB.card]; rfl, hA.ne.mono Finset.subset_union_left, ?_, ?_, ?_⟩
  · obtain ⟨I, hI, iI, cI⟩ := hA.ind
    obtain ⟨J, hJ, iJ, cJ⟩ := hB.ind
    rcases le_total s.α t.α with h | h
    · exact ⟨J, hJ.trans Finset.subset_union_right, iJ, by rw [cJ]; exact (max_eq_right h).symm⟩
    · exact ⟨I, hI.trans Finset.subset_union_left, iI, by rw [cI]; exact (max_eq_left h).symm⟩
  · have a1 : ∀ u ∈ A, ∑ v ∈ A ∪ B, (if G.Adj u v then (1 : ℝ) else 0) = ∑ v ∈ A, (if G.Adj u v then (1 : ℝ) else 0) + B.card := fun u hu => by
      rw [Finset.sum_union hd, Finset.sum_congr (s₁ := B) rfl fun v hv => if_pos (h u hu v hv)]; simp
    have a2 : ∀ u ∈ B, ∑ v ∈ A ∪ B, (if G.Adj u v then (1 : ℝ) else 0) = A.card + ∑ v ∈ B, (if G.Adj u v then (1 : ℝ) else 0) := fun u hu => by
      rw [Finset.sum_union hd, Finset.sum_congr (s₁ := A) rfl fun v hv => if_pos (h v hv u hu).symm]; simp
    have : E2 G (A ∪ B) = E2 G A + E2 G B + 2 * (A.card * B.card) := by
      unfold E2; rw [Finset.sum_union hd, Finset.sum_congr rfl a1, Finset.sum_congr rfl a2, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul]; ring
    rw [this, hA.deg, hB.deg, hA.card, hB.card]; simp [CT.z]
  · intro c
    obtain ⟨P, hP, p0, fP⟩ := hA.spec (c - B.card)
    obtain ⟨Q, hQ, q0, fQ⟩ := hB.spec (c - A.card)
    have hPQ : Prj (A ∪ B) (P + Q) := (hP.mono Finset.subset_union_left).add (T := B) (hQ.mono Finset.subset_union_right) (hP.mul_disj hQ hd)
    have F : Fq G (A ∪ B) c (P + Q) = CT.phi s.sp (c - B.card) + CT.phi t.sp (c - A.card) := by
      rw [Fq_add, Fq_join hd h hP, fP]
      have := Fq_join (G := G) hd.symm (fun x hx y hy => (h y hy x hx).symm) hQ c
      rw [Finset.union_comm] at this; rw [this, fQ]
    have hφ : CT.phi (CT.join s t).sp c = max (((A.card : ℝ) + B.card) - c) 0 + (CT.phi s.sp (c - B.card) + CT.phi t.sp (c - A.card)) := by
      show CT.phi ((s.n + t.n) :: ((s.sp).map (· + t.n) ++ (t.sp).map (· + s.n))) c = _
      rw [CT.phi_cons, CT.phi_append, CT.phi_shift, CT.phi_shift, hA.card, hB.card]; push_cast; rfl
    rcases le_total ((A.card : ℝ) + B.card) c with hc | hc
    · exact ⟨P + Q, hPQ, row_add p0 q0, by rw [F, hφ, max_eq_right (by linarith), zero_add]⟩
    · refine ⟨P + Q + QA A B, hPQ.add (T := A) (QA_prj hd hA.ne hB.ne) ?_, row_add (row_add p0 q0) (QA_row hd), ?_⟩
      · rw [Matrix.add_mul, mul_QA hd hP p0 (Or.inl rfl), mul_QA hd hQ q0 (Or.inr rfl), add_zero]
      · rw [Fq_add, F, QA_F hd hA.ne hB.ne (x := 1) (fun u hu v hv => if_pos (h u hu v hv)), hφ, max_eq_left (by linarith)]; ring

/-! ### P₄-free sets are decomposable -/

/-- decomposition of a set for a symmetric relation `R` -/
def Dec (R : V → V → Prop) (T : Finset V) : Prop := ∃ A B, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = T ∧ ∀ x ∈ A, ∀ y ∈ B, ¬ R x y

/-- `R'` is the complementary relation; `S` is `S' ∪ {v}`, `S'` is disconnected for `R` -/
lemma dec_step {R R' : V → V → Prop} (hs : ∀ x y, R x y → R y x) (hc : ∀ x y, x ≠ y → ¬ R x y → R' x y) (hc' : ∀ x y, R x y → ¬ R' x y) {S' : Finset V} {v : V} (hv : v ∉ S')
    (h4 : ∀ a ∈ insert v S', ∀ b ∈ insert v S', ∀ c ∈ insert v S', ∀ d ∈ insert v S', R a b → R b c → R c d → ¬ R a c → ¬ R b d → ¬ R a d → a ≠ c → b ≠ d → a ≠ d → False)
    (hD : Dec R S') : Dec R (insert v S') ∨ Dec R' (insert v S') := by
  obtain ⟨A, B, hA, hB, hd, rfl, hAB⟩ := hD
  by_cases hall : ∀ x ∈ A ∪ B, R v x
  · right
    refine ⟨{v}, A ∪ B, by simp, hA.mono Finset.subset_union_left, by simpa using hv, by ext x; simp, fun x hx y hy => ?_⟩
    rw [Finset.mem_singleton.1 hx]; exact hc' _ _ (hall y hy)
  left
  by_contra hno
  -- every partition has an edge between its parts
  have hno' : ∀ A' B', A'.Nonempty → B'.Nonempty → Disjoint A' B' → A' ∪ B' = insert v (A ∪ B) → ∃ x ∈ A', ∃ y ∈ B', R x y := by
    intro A' B' h1 h2 h3 h4; by_contra h; push Not at h; exact hno ⟨A', B', h1, h2, h3, h4, h⟩
  push Not at hall
  have main : ∀ A B : Finset V, A.Nonempty → B.Nonempty → Disjoint A B → v ∉ A → v ∉ B → (∀ x ∈ A, ∀ y ∈ B, ¬ R x y) →
      (∀ A' B', A'.Nonempty → B'.Nonempty → Disjoint A' B' → A' ∪ B' = insert v (A ∪ B) → ∃ x ∈ A', ∃ y ∈ B', R x y) →
      (∀ a ∈ insert v (A ∪ B), ∀ b ∈ insert v (A ∪ B), ∀ c ∈ insert v (A ∪ B), ∀ d ∈ insert v (A ∪ B), R a b → R b c → R c d → ¬ R a c → ¬ R b d → ¬ R a d → a ≠ c → b ≠ d → a ≠ d → False) →
      (∃ x ∈ A, ¬ R v x) → False := by
    classical
    rintro A B hA hB hd vA vB hAB hP h4 ⟨x, hx, hxv⟩
    -- a neighbour of `v` in `B`
    obtain ⟨z, hz, y, hy, hzy⟩ := hP B (insert v A) hB (by simp) (by rw [Finset.disjoint_insert_right]; exact ⟨vB, hd.symm⟩) (by ext w; simp; tauto)
    have hyv : y = v := by
      rcases Finset.mem_insert.1 hy with h | h
      · exact h
      · exact absurd (hs _ _ hzy) (hAB y h z hz)
    subst hyv
    -- an edge between non-neighbours and neighbours of `v` in `A`
    obtain ⟨p, hp, q, hq, hpq⟩ := hP (A.filter fun w => ¬ R y w) (insert y (A.filter (fun w => R y w) ∪ B)) ⟨x, by simp [hx, hxv]⟩ (by simp) (by
        rw [Finset.disjoint_left]; intro w hw hw'
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw
        rcases Finset.mem_insert.1 hw' with rfl | h
        · exact vA h1
        rcases Finset.mem_union.1 h with h | h
        · exact h2 (Finset.mem_filter.1 h).2
        · exact Finset.disjoint_left.1 hd h1 h) (by ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert]; tauto)
    obtain ⟨hpA, hpv⟩ := Finset.mem_filter.1 hp
    have hq' : q ∈ A ∧ R y q := by
      rcases Finset.mem_insert.1 hq with rfl | h
      · exact absurd (hs _ _ hpq) hpv
      rcases Finset.mem_union.1 h with h | h
      · exact Finset.mem_filter.1 h
      · exact absurd hpq (hAB p hpA q h)
    exact h4 p (by simp [hpA]) q (by simp [hq'.1]) y (by simp) z (by simp [hz]) hpq (hs _ _ hq'.2) (hs _ _ hzy) (fun h => hpv (hs _ _ h)) (hAB q hq'.1 z hz) (hAB p hpA z hz)
      (fun h => vA (h ▸ hpA)) (fun h => Finset.disjoint_left.1 hd hq'.1 (h ▸ hz)) (fun h => Finset.disjoint_left.1 hd hpA (h ▸ hz))
  have vA : v ∉ A := fun h => hv (Finset.mem_union_left _ h)
  have vB : v ∉ B := fun h => hv (Finset.mem_union_right _ h)
  obtain ⟨x, hx, hxv⟩ := hall
  rcases Finset.mem_union.1 hx with h | h
  · exact main A B hA hB hd vA vB hAB hno' h4 ⟨x, h, hxv⟩
  · rw [Finset.union_comm] at hno' h4
    exact main B A hB hA hd.symm vB vA (fun x hx y hy h => hAB y hy x hx (hs _ _ h)) hno' h4 ⟨x, h, hxv⟩

/-- no induced path on four vertices inside `S` -/
def P4free (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, G.Adj a b → G.Adj b c → G.Adj c d → a ≠ c → b ≠ d → ¬ G.Adj a c → ¬ G.Adj b d → G.Adj a d

/-- **A P₄-free set with at least two vertices is a disjoint union or a join of two smaller parts.** -/
lemma P4free.dec (k : ℕ) : ∀ S : Finset V, S.card = k + 2 → P4free G S → Dec G.Adj S ∨ Dec (fun x y => x ≠ y ∧ ¬ G.Adj x y) S := by
  induction k with
  | zero =>
    intro S hS _
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hS
    by_cases h : G.Adj x y
    · exact Or.inr ⟨{x}, {y}, by simp, by simp, by simpa using hxy, rfl, fun a ha b hb => by rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]; exact fun h' => h'.2 h⟩
    · exact Or.inl ⟨{x}, {y}, by simp, by simp, by simpa using hxy, rfl, fun a ha b hb => by rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]; exact h⟩
  | succ k ih =>
    intro S hS h4
    obtain ⟨v, hv⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    have e : insert v (S.erase v) = S := Finset.insert_erase hv
    have hv' : v ∉ S.erase v := Finset.notMem_erase v S
    rcases ih (S.erase v) (by rw [Finset.card_erase_of_mem hv]; omega) (fun a ha b hb c hc d hd => h4 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) c (Finset.mem_of_mem_erase hc) d (Finset.mem_of_mem_erase hd)) with h | h
    · have := dec_step (R := G.Adj) (R' := fun x y => x ≠ y ∧ ¬ G.Adj x y) (fun _ _ h => h.symm) (fun _ _ h1 h2 => ⟨h1, h2⟩) (fun _ _ h h' => h'.2 h) hv'
        (by rw [e]; exact fun a ha b hb c hc d hd h1 h2 h3 n1 n2 n3 e1 e2 _ => n3 (h4 a ha b hb c hc d hd h1 h2 h3 e1 e2 n1 n2)) h
      rwa [e] at this
    · have := dec_step (R := fun x y => x ≠ y ∧ ¬ G.Adj x y) (R' := G.Adj) (fun _ _ h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩) (fun x y h1 h2 => by by_contra h3; exact h2 ⟨h1, h3⟩) (fun _ _ h => h.2) hv'
        (by
          rw [e]; intro a ha b hb c hc d hd h1 h2 h3 n1 n2 n3 e1 e2 e3
          have f1 : G.Adj a c := by by_contra h; exact n1 ⟨e1, h⟩
          have f2 : G.Adj b d := by by_contra h; exact n2 ⟨e2, h⟩
          have f3 : G.Adj a d := by by_contra h; exact n3 ⟨e3, h⟩
          exact h2.2 (h4 b hb d hd a ha c hc f2 f3.symm f1 h1.1.symm h3.1.symm (fun h => h1.2 h.symm) (fun h => h3.2 h.symm))) h
      rw [e] at this; exact this.symm

/-- **every P₄-free set comes from a cotree** -/
theorem P4free.rep (k : ℕ) : ∀ S : Finset V, S.card = k → S.Nonempty → P4free G S → ∃ t, Rep G S t := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro S hk hne h4
  rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with h | h | h
  · have := Finset.card_pos.2 hne; omega
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (hk.trans h); exact ⟨_, Rep.leaf v⟩
  · have sub : ∀ {A B : Finset V}, A.Nonempty → B.Nonempty → Disjoint A B → A ∪ B = S → (∃ s, Rep G A s) ∧ ∃ t, Rep G B t := by
      intro A B hA hB hd hAB
      have c := Finset.card_union_of_disjoint hd
      have a1 := Finset.card_pos.2 hA; have b1 := Finset.card_pos.2 hB
      rw [hAB] at c
      have sA : A ⊆ S := hAB ▸ Finset.subset_union_left
      have sB : B ⊆ S := hAB ▸ Finset.subset_union_right
      exact ⟨ih _ (by omega) A rfl hA fun a ha b hb c hc d hd => h4 a (sA ha) b (sA hb) c (sA hc) d (sA hd), ih _ (by omega) B rfl hB fun a ha b hb c hc d hd => h4 a (sB ha) b (sB hb) c (sB hc) d (sB hd)⟩
    rcases P4free.dec (k - 2) S (by omega) h4 with ⟨A, B, hA, hB, hd, hAB, h⟩ | ⟨A, B, hA, hB, hd, hAB, h⟩
    · obtain ⟨⟨s, hs⟩, t, ht⟩ := sub hA hB hd hAB
      exact ⟨_, hAB ▸ hs.union ht hd h⟩
    · obtain ⟨⟨s, hs⟩, t, ht⟩ := sub hA hB hd hAB
      exact ⟨_, hAB ▸ hs.join ht hd fun x hx y hy => by by_contra h'; exact h x hx y hy ⟨fun e => Finset.disjoint_left.1 hd hx (e ▸ hy), h'⟩⟩
end
end LapEnergy
#print axioms LapEnergy.P4free.rep
