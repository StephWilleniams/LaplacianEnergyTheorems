/- The trace norm as a function of the matrix, disjoint unions of graphs, and a way to compute energies from an annihilating polynomial. -/
import EnergyTools
import LimSpec
import Mathlib.Combinatorics.SimpleGraph.Sum

open Matrix Finset

namespace LapEnergy

section tn
variable {V W ι : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- the trace norm of a symmetric matrix: the sum of the absolute values of its eigenvalues -/
noncomputable def tn (H : Matrix V V ℝ) : ℝ := open Classical in if h : H.IsHermitian then ∑ i, |h.eigenvalues i| else 0

lemma tn_eq {H : Matrix V V ℝ} (h : H.IsHermitian) : tn H = ∑ i, |h.eigenvalues i| := by unfold tn; rw [dif_pos h]

lemma tn_le {H R R' : Matrix V V ℝ} (hR : R.PosSemidef) (hR' : R'.PosSemidef) (h : R - R' = H) : tn H ≤ R.trace + R'.trace := by
  have hH : H.IsHermitian := h ▸ hR.isHermitian.sub hR'.isHermitian
  rw [tn_eq hH]; exact sum_abs_le hH hR hR' h

lemma tn_exists {H : Matrix V V ℝ} (hH : H.IsHermitian) :
    ∃ R R' : Matrix V V ℝ, R.PosSemidef ∧ R'.PosSemidef ∧ R - R' = H ∧ tn H = R.trace + R'.trace := by
  obtain ⟨M, N, hM, hN, -, hX, tM, tN, -⟩ := parts hH 0
  refine ⟨M, N, hM, hN, by rw [hX, zero_smul, sub_zero], ?_⟩
  rw [tn_eq hH, tM, tN, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simpa using abs_split (hH.eigenvalues i) 0

lemma tn_nonneg (H : Matrix V V ℝ) : 0 ≤ tn H := by
  unfold tn; split_ifs
  · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  · exact le_rfl

lemma tn_neg {H : Matrix V V ℝ} (hH : H.IsHermitian) : tn (-H) = tn H := by
  have key : ∀ {K : Matrix V V ℝ}, K.IsHermitian → tn (-K) ≤ tn K := fun {K} hK => by
    obtain ⟨R, R', hR, hR', h, e⟩ := tn_exists hK
    rw [e, add_comm]; exact tn_le hR' hR (by rw [← h, neg_sub])
  refine le_antisymm (key hH) ?_
  have := key hH.neg; rwa [neg_neg] at this

lemma abs_trace_le {H : Matrix V V ℝ} (hH : H.IsHermitian) : |H.trace| ≤ tn H := by
  obtain ⟨R, R', hR, hR', h, e⟩ := tn_exists hH
  have a : 0 ≤ R.trace := Finset.sum_nonneg fun u _ => diag_nn hR u
  have b : 0 ≤ R'.trace := Finset.sum_nonneg fun u _ => diag_nn hR' u
  rw [e, ← h, Matrix.trace_sub, abs_le]; constructor <;> linarith

lemma tn_add_le {H K : Matrix V V ℝ} (hH : H.IsHermitian) (hK : K.IsHermitian) : tn (H + K) ≤ tn H + tn K := by
  obtain ⟨R, R', hR, hR', h, e⟩ := tn_exists hH
  obtain ⟨S, S', hS, hS', h', e'⟩ := tn_exists hK
  have := tn_le (hR.add hS) (hR'.add hS') (H := H + K) (by rw [← h, ← h']; abel)
  rw [Matrix.trace_add, Matrix.trace_add] at this
  linarith

lemma tn_submatrix_le {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {K : Matrix A A ℝ} (hK : K.IsHermitian) (f : B ≃ A) :
    tn (K.submatrix f f) ≤ tn K := by
  obtain ⟨R, R', hR, hR', h, e⟩ := tn_exists hK
  refine (tn_le (hR.submatrix f) (hR'.submatrix f) (by rw [← h]; rfl)).trans (le_of_eq ?_)
  rw [e]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  rw [Equiv.sum_comp f fun u => R u u, Equiv.sum_comp f fun u => R' u u]

/-- the trace norm does not depend on the names of the indices -/
lemma tn_submatrix {H : Matrix V V ℝ} (hH : H.IsHermitian) (e : W ≃ V) : tn (H.submatrix e e) = tn H := by
  refine le_antisymm (tn_submatrix_le hH e) ?_
  have := tn_submatrix_le (hH.submatrix e) e.symm
  simpa [Matrix.submatrix_submatrix] using this

/-- **The trace norm is additive over blocks.** `f` sorts the indices into classes, and `H` has no entries between different classes. -/
lemma tn_blocks [Fintype ι] [DecidableEq ι] {H : Matrix V V ℝ} (hH : H.IsHermitian) (f : V → ι) (h0 : ∀ u v, f u ≠ f v → H u v = 0) :
    tn H = ∑ i, tn (H.submatrix (Subtype.val : {u // f u = i} → V) Subtype.val) := by
  have hS : ∀ i, (H.submatrix (Subtype.val : {u // f u = i} → V) Subtype.val).IsHermitian := fun i => hH.submatrix _
  have tr : ∀ g : V → ℝ, ∑ u, g u = ∑ i, ∑ u : {u // f u = i}, g u := fun g => (Fintype.sum_fiberwise f g).symm
  apply le_antisymm
  · choose R R' hR hR' h e using fun i => tn_exists (hS i)
    let ex : (∀ i, Matrix {u // f u = i} {u // f u = i} ℝ) → Matrix V V ℝ := fun Z => Matrix.of fun u v =>
      if h : f v = f u then Z (f u) ⟨u, rfl⟩ ⟨v, h⟩ else 0
    have exq : ∀ Z i (u v : V) (hu : f u = i) (hv : f v = i), ex Z u v = Z i ⟨u, hu⟩ ⟨v, hv⟩ := by
      intro Z i u v hu hv; subst hu; simp only [ex, Matrix.of_apply]; rw [dif_pos hv]
    have exp : ∀ Z, (∀ i, (Z i).PosSemidef) → (ex Z).PosSemidef := by
      intro Z hZ
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
      · ext u v
        rw [conjTranspose_apply, star_trivial]
        by_cases huv : f v = f u
        · rw [exq Z (f u) v u huv rfl, exq Z (f u) u v rfl huv]; exact symm_apply (hZ _) _ _
        · simp only [ex, Matrix.of_apply]; rw [dif_neg huv, dif_neg (fun h => huv h.symm)]
      · intro x
        have : star x ⬝ᵥ (ex Z *ᵥ x) = ∑ i, ∑ u : {u // f u = i}, ∑ v : {u // f u = i}, x u * Z i u v * x v := by
          simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum]
          rw [tr]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => ?_
          rw [tr, Finset.sum_eq_single i]
          · exact Finset.sum_congr rfl fun v _ => by rw [exq Z i u v u.2 v.2]; ring
          · intro j _ hj
            refine Finset.sum_eq_zero fun v _ => ?_
            have : ¬ f v = f u := by rw [u.2, v.2]; exact hj
            simp only [ex, Matrix.of_apply]; rw [dif_neg this]; ring
          · intro h; exact absurd (mem_univ _) h
        rw [this]
        exact Finset.sum_nonneg fun i _ => quad_nonneg (hZ i) fun u => x u
    have ext' : ∀ Z, (ex Z).trace = ∑ i, (Z i).trace := by
      intro Z
      simp only [Matrix.trace, Matrix.diag_apply]
      rw [tr]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => exq Z i u u u.2 u.2
    refine (tn_le (exp R hR) (exp R' hR') ?_).trans (le_of_eq ?_)
    · ext u v
      rw [Matrix.sub_apply]
      by_cases huv : f v = f u
      · rw [exq R (f u) u v rfl huv, exq R' (f u) u v rfl huv, ← Matrix.sub_apply, h]; rfl
      · simp only [ex, Matrix.of_apply]; rw [dif_neg huv, dif_neg huv, h0 u v fun h => huv h.symm, sub_zero]
    · rw [ext', ext', ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => (e i).symm
  · obtain ⟨R, R', hR, hR', h, e⟩ := tn_exists hH
    refine (Finset.sum_le_sum fun i _ => tn_le (hR.submatrix (Subtype.val : {u // f u = i} → V)) (hR'.submatrix Subtype.val) (by rw [← h]; rfl)).trans (le_of_eq ?_)
    rw [e, Finset.sum_add_distrib]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    rw [← tr fun u => R u u, ← tr fun u => R' u u]
end tn

/-! ### Laplacians -/
section lap
variable {V W ι : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]

/-- `L(G) - c I` -/
noncomputable def lapS (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) : Matrix V V ℝ := G.lapMatrix ℝ - c • 1
/-- `Q(G) - c I` -/
noncomputable def sigS (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) : Matrix V V ℝ := signlessLap G - c • 1

lemma smul_one_herm (c : ℝ) : (c • (1 : Matrix V V ℝ)).IsHermitian := by
  ext a b; simp [Matrix.one_apply, eq_comm]
lemma lapS_herm (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) : (lapS G c).IsHermitian := (G.isHermitian_lapMatrix ℝ).sub (smul_one_herm c)
lemma sigS_herm (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) : (sigS G c).IsHermitian := (signlessLap_herm G).sub (smul_one_herm c)

lemma tn_shift {H : Matrix V V ℝ} (hH : H.IsHermitian) (c : ℝ) : ∑ i, |hH.eigenvalues i - c| = tn (H - c • 1) := by
  apply le_antisymm
  · obtain ⟨R, R', hR, hR', h, e⟩ := tn_exists (hH.sub (smul_one_herm c))
    rw [e]; exact sum_abs_sub_le hH c hR hR' h
  · obtain ⟨M, N, hM, hN, -, hX, tM, tN, -⟩ := parts hH c
    refine (tn_le hM hN hX).trans (le_of_eq ?_)
    rw [tM, tN, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (abs_split _ _).symm

theorem lapEnergy_eq_tn (G : SimpleGraph V) [DecidableRel G.Adj] : lapEnergy G = tn (lapS G (2 * (G.edgeFinset.card : ℝ) / Fintype.card V)) :=
  tn_shift _ _
theorem signlessEnergy_eq_tn (G : SimpleGraph V) [DecidableRel G.Adj] : signlessEnergy G = tn (sigS G (2 * (G.edgeFinset.card : ℝ) / Fintype.card V)) :=
  tn_shift _ _

lemma lapS_apply (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) (u v : V) :
    lapS G c u v = (if u = v then (G.degree u : ℝ) - c else 0) - if G.Adj u v then 1 else 0 := by
  by_cases h : u = v
  · subst h; simp [lapS, SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
  · simp [lapS, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, h]
lemma sigS_apply (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) (u v : V) :
    sigS G c u v = (if u = v then (G.degree u : ℝ) - c else 0) + if G.Adj u v then 1 else 0 := by
  by_cases h : u = v
  · subst h; simp [sigS, signlessLap, SimpleGraph.degMatrix]
  · simp [sigS, signlessLap, SimpleGraph.degMatrix, h]

/-- the disjoint union of copies of `G`, one for each element of `ι` -/
def copies (ι : Type*) (G : SimpleGraph V) : SimpleGraph (ι × V) where
  Adj p q := p.1 = q.1 ∧ G.Adj p.2 q.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.2⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] : DecidableRel (copies ι G).Adj := fun p q =>
  inferInstanceAs (Decidable (p.1 = q.1 ∧ G.Adj p.2 q.2))

lemma copies_degree (G : SimpleGraph V) [DecidableRel G.Adj] (p : ι × V) : (copies ι G).degree p = G.degree p.2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine (Finset.card_bij (fun v _ => (p.1, v)) (fun v hv => ?_) (fun a _ b _ h => (Prod.ext_iff.1 h).2) (fun q hq => ?_)).symm
  · have : G.Adj p.2 v := by simpa using hv
    simp only [SimpleGraph.mem_neighborFinset]; exact ⟨rfl, this⟩
  · simp only [SimpleGraph.mem_neighborFinset] at hq
    exact ⟨q.2, by simpa using hq.2, Prod.ext hq.1 rfl⟩

instance sumAdjDecidable (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj] : DecidableRel (G ⊕g H).Adj
  | .inl u, .inl v => decidable_of_iff (G.Adj u v) SimpleGraph.sum_adj_inl.symm
  | .inr u, .inr v => decidable_of_iff (H.Adj u v) SimpleGraph.sum_adj_inr.symm
  | .inl _, .inr _ => isFalse (by simp)
  | .inr _, .inl _ => isFalse (by simp)

lemma sum_degree_inl (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) (v : V) [Fintype ((G ⊕g H).neighborSet (.inl v))] :
    (G ⊕g H).degree (.inl v) = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine (Finset.card_bij (fun v _ => .inl v) (fun v hv => ?_) (fun a _ b _ h => Sum.inl_injective h) (fun q hq => ?_)).symm
  · simpa using hv
  · rcases q with q | q
    · exact ⟨q, by simpa using hq, rfl⟩
    · simp at hq
lemma sum_degree_inr (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj] (v : W) [Fintype ((G ⊕g H).neighborSet (.inr v))] :
    (G ⊕g H).degree (.inr v) = H.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine (Finset.card_bij (fun v _ => .inr v) (fun v hv => ?_) (fun a _ b _ h => Sum.inr_injective h) (fun q hq => ?_)).symm
  · simpa using hv
  · rcases q with q | q
    · simp at hq
    · exact ⟨q, by simpa using hq, rfl⟩

/-- both shifted matrices at once: diagonal `degree - c`, off-diagonal `σ` on edges -/
lemma tn_copies {F : Matrix V V ℝ} (hF : F.IsHermitian) :
    tn (Matrix.of fun p q : ι × V => if p.1 = q.1 then F p.2 q.2 else 0) = Fintype.card ι * tn F := by
  have hh : (Matrix.of fun p q : ι × V => if p.1 = q.1 then F p.2 q.2 else 0).IsHermitian := by
    ext p q; simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    by_cases h : p.1 = q.1
    · rw [if_pos h, if_pos h.symm]; exact congrFun (congrFun hF p.2) q.2
    · rw [if_neg h, if_neg (Ne.symm h)]
  rw [tn_blocks hh Prod.fst (fun p q h => by rw [Matrix.of_apply, if_neg h])]
  rw [Finset.sum_congr rfl fun i _ => ?_, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  let e : V ≃ {p : ι × V // p.1 = i} := ⟨fun v => ⟨(i, v), rfl⟩, fun p => p.1.2, fun v => rfl, fun p => Subtype.ext (Prod.ext p.2.symm rfl)⟩
  rw [← tn_submatrix (hh.submatrix _) e]
  congr 1
  ext a b; simp [e]

lemma tn_sum {K : Matrix (V ⊕ W) (V ⊕ W) ℝ} (hK : K.IsHermitian) (h0 : ∀ v w, K (.inl v) (.inr w) = 0) :
    tn K = tn (K.submatrix Sum.inl Sum.inl) + tn (K.submatrix Sum.inr Sum.inr) := by
  rw [tn_blocks hK Sum.isLeft (fun p q h => ?_)]
  · rw [Fintype.sum_bool]
    let e1 : V ≃ {p : V ⊕ W // p.isLeft = true} := ⟨fun v => ⟨.inl v, rfl⟩, fun p => p.1.getLeft p.2, fun v => rfl, fun p => by
      rcases p with ⟨p | p, hp⟩
      · rfl
      · simp at hp⟩
    let e2 : W ≃ {p : V ⊕ W // p.isLeft = false} := ⟨fun v => ⟨.inr v, rfl⟩, fun p => p.1.getRight (by simpa using p.2), fun v => rfl, fun p => by
      rcases p with ⟨p | p, hp⟩
      · simp at hp
      · rfl⟩
    rw [← tn_submatrix (hK.submatrix _) e1, ← tn_submatrix (hK.submatrix _) e2]; rfl
  · rcases p with p | p <;> rcases q with q | q
    · simp at h
    · exact h0 p q
    · have := congrFun (congrFun hK (.inr p)) (.inl q)
      rw [Matrix.conjTranspose_apply, star_trivial, h0] at this; exact this.symm
    · simp at h

theorem tn_lapS_copies (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) : tn (lapS (copies ι G) c) = Fintype.card ι * tn (lapS G c) := by
  rw [← tn_copies (lapS_herm G c)]; congr 1
  ext p q
  rw [lapS_apply, Matrix.of_apply, lapS_apply, copies_degree]
  have e : (copies ι G).Adj p q ↔ p.1 = q.1 ∧ G.Adj p.2 q.2 := Iff.rfl
  simp only [e, Prod.ext_iff]
  by_cases h : p.1 = q.1 <;> simp [h]
theorem tn_sigS_copies (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) : tn (sigS (copies ι G) c) = Fintype.card ι * tn (sigS G c) := by
  rw [← tn_copies (sigS_herm G c)]; congr 1
  ext p q
  rw [sigS_apply, Matrix.of_apply, sigS_apply, copies_degree]
  have e : (copies ι G).Adj p q ↔ p.1 = q.1 ∧ G.Adj p.2 q.2 := Iff.rfl
  simp only [e, Prod.ext_iff]
  by_cases h : p.1 = q.1 <;> simp [h]

theorem tn_lapS_sum (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj] (c : ℝ) :
    tn (lapS (G ⊕g H) c) = tn (lapS G c) + tn (lapS H c) := by
  rw [tn_sum (lapS_herm _ c) (fun v w => by rw [lapS_apply]; simp)]
  congr 2
  · ext a b; rw [Matrix.submatrix_apply, lapS_apply, lapS_apply, sum_degree_inl]; simp
  · ext a b; rw [Matrix.submatrix_apply, lapS_apply, lapS_apply, sum_degree_inr]; simp
theorem tn_sigS_sum (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj] (c : ℝ) :
    tn (sigS (G ⊕g H) c) = tn (sigS G c) + tn (sigS H c) := by
  rw [tn_sum (sigS_herm _ c) (fun v w => by rw [sigS_apply]; simp)]
  congr 2
  · ext a b; rw [Matrix.submatrix_apply, sigS_apply, sigS_apply, sum_degree_inl]; simp
  · ext a b; rw [Matrix.submatrix_apply, sigS_apply, sigS_apply, sum_degree_inr]; simp

/-! ### Independence numbers -/
theorem indepNum_sum (G : SimpleGraph V) (H : SimpleGraph W) : (G ⊕g H).indepNum = G.indepNum + H.indepNum := by
  apply le_antisymm
  · obtain ⟨I, hI⟩ := (G ⊕g H).exists_isNIndepSet_indepNum
    rw [← hI.card_eq, ← Finset.card_toLeft_add_card_toRight]
    refine add_le_add (SimpleGraph.IsIndepSet.card_le_indepNum fun a ha b hb hab h => ?_) (SimpleGraph.IsIndepSet.card_le_indepNum fun a ha b hb hab h => ?_)
    · exact hI.isIndepSet (Finset.mem_toLeft.1 ha) (Finset.mem_toLeft.1 hb) (by simpa using hab) (by simpa using h)
    · exact hI.isIndepSet (Finset.mem_toRight.1 ha) (Finset.mem_toRight.1 hb) (by simpa using hab) (by simpa using h)
  · obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
    obtain ⟨J, hJ⟩ := H.exists_isNIndepSet_indepNum
    rw [← hI.card_eq, ← hJ.card_eq, ← Finset.card_disjSum]
    refine SimpleGraph.IsIndepSet.card_le_indepNum fun a ha b hb hab h => ?_
    rcases a with a | a <;> rcases b with b | b
    · exact hI.isIndepSet (by simpa using ha) (by simpa using hb) (by simpa using hab) (by simpa using h)
    · simp at h
    · simp at h
    · exact hJ.isIndepSet (by simpa using ha) (by simpa using hb) (by simpa using hab) (by simpa using h)

theorem indepNum_copies (G : SimpleGraph V) : (copies ι G).indepNum = Fintype.card ι * G.indepNum := by
  apply le_antisymm
  · obtain ⟨I, hI⟩ := (copies ι G).exists_isNIndepSet_indepNum
    rw [← hI.card_eq, Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _), ← Finset.card_univ, ← smul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_
    rw [← Finset.card_image_of_injOn (f := Prod.snd) (s := I.filter fun p => p.1 = i) (fun a ha b hb h => by
      have ha := (mem_filter.1 (Finset.mem_coe.1 ha)).2; have hb := (mem_filter.1 (Finset.mem_coe.1 hb)).2
      exact Prod.ext (ha.trans hb.symm) h)]
    refine SimpleGraph.IsIndepSet.card_le_indepNum fun a ha b hb hab h => ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
    have hp := mem_filter.1 hp
    have hq := mem_filter.1 hq
    exact hI.isIndepSet hp.1 hq.1 (fun e => hab (by rw [e])) ⟨hp.2.trans hq.2.symm, h⟩
  · obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
    rw [← hI.card_eq, ← Finset.card_univ, ← Finset.card_product]
    refine SimpleGraph.IsIndepSet.card_le_indepNum fun a ha b hb hab h => ?_
    have ha := (Finset.mem_product.1 (Finset.mem_coe.1 ha)).2
    have hb := (Finset.mem_product.1 (Finset.mem_coe.1 hb)).2
    exact hI.isIndepSet ha hb h.2.ne h.2

/-! ### Edge numbers, as `2 m = ∑ degrees` -/
theorem two_card_edges (G : SimpleGraph V) [DecidableRel G.Adj] : 2 * (G.edgeFinset.card : ℝ) = ∑ u, (G.degree u : ℝ) := by
  exact_mod_cast G.sum_degrees_eq_twice_card_edges.symm
theorem two_card_edges_copies (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * ((copies ι G).edgeFinset.card : ℝ) = Fintype.card ι * (2 * (G.edgeFinset.card : ℝ)) := by
  rw [two_card_edges, two_card_edges, Fintype.sum_prod_type,
    Finset.sum_congr rfl fun (i : ι) _ => Finset.sum_congr rfl fun (v : V) _ => show ((copies ι G).degree (i, v) : ℝ) = G.degree v by rw [copies_degree],
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
theorem two_card_edges_sum (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj] :
    2 * ((G ⊕g H).edgeFinset.card : ℝ) = 2 * (G.edgeFinset.card : ℝ) + 2 * (H.edgeFinset.card : ℝ) := by
  rw [two_card_edges, two_card_edges, two_card_edges, Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun v _ => by rw [sum_degree_inl]) (Finset.sum_congr rfl fun v _ => by rw [sum_degree_inr])
end lap

/-! ### Complete graphs -/
section complete
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma allOne_psd : (Matrix.of fun _ _ : V => (1 : ℝ)).PosSemidef := by
  have := posSemidef_gram (V := V) (fun _ : Fin 1 => 1) (fun _ => zero_le_one) (fun _ _ => 1)
  convert this using 1; ext a b; simp

/-- a symmetric matrix `x I + y J`: here `x ≥ 0` and `x + n y ≤ 0` -/
lemma tn_xIyJ [Nonempty V] {x y : ℝ} (hx : 0 ≤ x) (hy : x + Fintype.card V * y ≤ 0) :
    tn (x • (1 : Matrix V V ℝ) + y • Matrix.of fun _ _ => (1 : ℝ)) = (Fintype.card V - 1) * x - (x + Fintype.card V * y) := by
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  set n : ℝ := ((Fintype.card V : ℕ) : ℝ) with hn
  set J : Matrix V V ℝ := Matrix.of fun _ _ => (1 : ℝ) with hJ
  have trJ : J.trace = n := by simp [hJ, Matrix.trace, hn]
  have tr1 : (1 : Matrix V V ℝ).trace = n := by rw [Matrix.trace_one]
  have hP : ((1 : Matrix V V ℝ) - (1 / n) • J).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z => ?_
    · ext a b; simp [hJ, Matrix.one_apply, eq_comm]
    · have e : star z ⬝ᵥ ((1 - (1 / n) • J) *ᵥ z) = ∑ u, z u ^ 2 - (∑ u, z u) ^ 2 / n := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        have : star z ⬝ᵥ (J *ᵥ z) = (∑ u, z u) ^ 2 := by
          simp only [star_trivial, dotProduct, mulVec, hJ, Matrix.of_apply, one_mul]; rw [← Finset.sum_mul, sq]
        rw [this]; simp only [star_trivial, dotProduct, ← sq]; ring
      rw [e, sub_nonneg, div_le_iff₀ n0, mul_comm]
      have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := z)
      rwa [Finset.card_univ] at this
  have hH : (x • (1 : Matrix V V ℝ) + y • J).IsHermitian := by
    ext a b; simp [hJ, Matrix.one_apply, eq_comm]
  apply le_antisymm
  · refine (tn_le (hP.smul hx) ((allOne_psd (V := V)).smul (show 0 ≤ -(x / n + y) by
      have : x / n + y = (x + n * y) / n := by field_simp
      rw [this, neg_nonneg]; exact div_nonpos_of_nonpos_of_nonneg hy n0.le)) ?_).trans (le_of_eq ?_)
    · ext a b; simp [hJ]; ring
    · change (x • ((1 : Matrix V V ℝ) - (1 / n) • J)).trace + (-(x / n + y) • J).trace = _
      rw [Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, trJ, tr1]
      simp only [smul_eq_mul]; field_simp; ring
  · -- test with `I - (2/n) J`
    obtain ⟨R, R', hR, hR', h, e⟩ := tn_exists hH
    have q : ∀ {Z : Matrix V V ℝ}, Z.PosSemidef → 0 ≤ ∑ u, ∑ v, Z u v ∧ (∑ u, ∑ v, Z u v) / n ≤ Z.trace := by
      intro Z hZ
      refine ⟨by simpa using quad_nonneg hZ fun _ => 1, ?_⟩
      have := sum_le_card_trace hZ univ
      rw [div_le_iff₀ n0, mul_comm]; simpa [Matrix.trace, hn] using this
    obtain ⟨a1, a2⟩ := q hR
    obtain ⟨b1, b2⟩ := q hR'
    have s1 : ∑ u, ∑ v, R u v - ∑ u, ∑ v, R' u v = n * (x + n * y) := by
      have : ∀ u v, R u v - R' u v = (if u = v then x else 0) + y := fun u v => by
        have := congrFun (congrFun h u) v
        rw [Matrix.sub_apply] at this; rw [this]; simp [hJ, Matrix.one_apply]
      rw [← Finset.sum_sub_distrib]
      simp only [← Finset.sum_sub_distrib, this, Finset.sum_add_distrib, Finset.sum_ite_eq, mem_univ, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    have s2 : R.trace - R'.trace = n * (x + y) := by
      rw [← Matrix.trace_sub, h, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trJ, tr1, smul_eq_mul, smul_eq_mul]; ring
    rw [e]
    set r := ∑ u, ∑ v, R u v
    set r' := ∑ u, ∑ v, R' u v
    have c1 : r / n - r' / n = x + n * y := by rw [← sub_div, s1]; field_simp
    have c2 : 0 ≤ r / n := div_nonneg a1 n0.le
    linarith

/-- `K_n` with `c ≤ n`: the eigenvalues of `L` are `0` and `n` (`n - 1` times) -/
theorem tn_lapS_top [Nonempty V] {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ Fintype.card V) :
    tn (lapS (⊤ : SimpleGraph V) c) = c + (Fintype.card V - 1) * (Fintype.card V - c) := by
  have n1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have : lapS (⊤ : SimpleGraph V) c = ((Fintype.card V : ℝ) - c) • (1 : Matrix V V ℝ) + (-1 : ℝ) • Matrix.of fun _ _ => (1 : ℝ) := by
    ext a b; rw [lapS_apply]
    by_cases h : a = b
    · simp [h, SimpleGraph.complete_graph_degree, Nat.cast_sub n1]; ring
    · simp [h, Matrix.one_apply]
  rw [this, tn_xIyJ (by linarith) (by linarith)]; ring
theorem indepNum_top [Nonempty V] : (⊤ : SimpleGraph V).indepNum = 1 := by
  apply le_antisymm
  · obtain ⟨I, hI⟩ := (⊤ : SimpleGraph V).exists_isNIndepSet_indepNum
    rw [← hI.card_eq, Finset.card_le_one]
    intro a ha b hb
    by_contra h
    exact hI.isIndepSet ha hb h h
  · obtain ⟨v⟩ := ‹Nonempty V›
    have : (⊤ : SimpleGraph V).IsIndepSet (({v} : Finset V) : Set V) := by simp
    simpa using this.card_le_indepNum
theorem two_card_edges_top [Nonempty V] : 2 * ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) = Fintype.card V * (Fintype.card V - 1) := by
  have n1 : 1 ≤ Fintype.card V := Fintype.card_pos
  rw [two_card_edges]; simp [SimpleGraph.complete_graph_degree, Nat.cast_sub n1]; ring
end complete

/-! ### Energies from an annihilating polynomial -/
section poly
open Polynomial
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma fc_pow {X : Matrix V V ℝ} (hX : X.IsHermitian) (k : ℕ) : fc hX (fun x => x ^ (k + 1)) = X ^ (k + 1) := by
  induction k with
  | zero => simpa using fc_id hX
  | succ k ih =>
    rw [pow_succ, ← ih]; nth_rewrite 3 [← fc_id hX]
    rw [fc_mul]; rfl

lemma trace_pow_eq {X : Matrix V V ℝ} (hX : X.IsHermitian) (k : ℕ) : (X ^ k).trace = ∑ i, hX.eigenvalues i ^ k := by
  rcases k with _ | k
  · simp
  · rw [← fc_pow hX, fc_trace]

lemma trace_aeval {X : Matrix V V ℝ} (hX : X.IsHermitian) (q : ℝ[X]) : (aeval X q).trace = ∑ i, q.eval (hX.eigenvalues i) := by
  rw [aeval_eq_sum_range, Matrix.trace_sum]
  simp only [Matrix.trace_smul, trace_pow_eq hX, smul_eq_mul, eval_eq_sum_range]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]

lemma eval_eigenvalue {X : Matrix V V ℝ} (hX : X.IsHermitian) {p : ℝ[X]} (hp : aeval X p = 0) (i : V) : p.eval (hX.eigenvalues i) = 0 := by
  set v : V → ℝ := (hX.eigenvectorBasis i).ofLp with hv
  have hv0 : v ≠ 0 := fun h => hX.eigenvectorBasis.orthonormal.ne_zero i (by ext u; exact congrFun h u)
  have h1 : X *ᵥ v = hX.eigenvalues i • v := hX.mulVec_eigenvectorBasis i
  have hk : ∀ k : ℕ, (X ^ k) *ᵥ v = hX.eigenvalues i ^ k • v := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  have h2 : (aeval X p) *ᵥ v = p.eval (hX.eigenvalues i) • v := by
    rw [aeval_eq_sum_range, eval_eq_sum_range, Matrix.sum_mulVec, Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ => by rw [Matrix.smul_mulVec, hk, smul_smul]
  rw [hp, Matrix.zero_mulVec] at h2
  exact (smul_eq_zero.1 h2.symm).resolve_right hv0

/-- If `p(H) = 0` and `|x - c| = q(x)` at the zeros of `p`, then `∑ |λ_i - c| = tr q(H)`. -/
theorem tn_of_poly {H : Matrix V V ℝ} (hH : H.IsHermitian) {p q : ℝ[X]} (hp : aeval H p = 0) (c : ℝ)
    (hq : ∀ x, p.eval x = 0 → |x - c| = q.eval x) : tn (H - c • 1) = (aeval H q).trace := by
  rw [← tn_shift hH, trace_aeval hH]
  exact Finset.sum_congr rfl fun i _ => hq _ (eval_eigenvalue hH hp i)
end poly
end LapEnergy
