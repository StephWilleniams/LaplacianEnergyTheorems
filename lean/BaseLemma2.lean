/- Lemma B: the reductions and the induction. -/
import BaseLemma

open Matrix Finset

universe u

namespace LapEnergy

def ClaimB {V : Type u} [Fintype V] (G : SimpleGraph V) (M N : Matrix V V ℝ) : Prop :=
  ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ (Fintype.card V : ℝ) - I.card ≤ ∑ u, (1 / 6 + M u u / 3 + 2 * N u u)

section
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {p : V → ℝ} {M N : Matrix V V ℝ}

/-- from the graph induced on `S` to `G` -/
lemma ClaimB.step (h : Pair G p M N) (S J : Finset V) {M' N' : Matrix {u // u ∈ S} {u // u ∈ S} ℝ} {x : ℝ}
    (hP : Pair (G.comap (Subtype.val : {u // u ∈ S} → V)) (fun u => p u) M' N') (ht : M'.trace + x ≤ ∑ u ∈ S, M u u)
    (hc : ClaimB (G.comap (Subtype.val : {u // u ∈ S} → V)) M' N')
    (hJ : G.IsIndepSet (J : Set V)) (hd : Disjoint J S) (hJS : ∀ a ∈ J, ∀ b ∈ S, ¬ G.Adj a b)
    (hT : (Fintype.card V : ℝ) - S.card - J.card ≤ ∑ u ∈ Sᶜ, (1 / 6 + M u u / 3 + 2 * N u u) + 7 / 3 * x) : ClaimB G M N := by
  obtain ⟨I, hI, hb⟩ := hc
  obtain ⟨I', h1, h2⟩ := lift_indep S J hJ hd hJS hI
  refine ⟨I', h1, ?_⟩
  rw [h2]; push_cast
  have e1 : ∑ u : {u // u ∈ S}, p u = ∑ u ∈ S, p u := Finset.sum_coe_sort S p
  have e2 : M'.trace - N'.trace = ∑ u ∈ S, p u := by
    rw [← e1, ← Matrix.trace_sub]
    exact Finset.sum_congr rfl fun u _ => hP.diag u
  have e3 : ∑ u ∈ S, M u u - ∑ u ∈ S, N u u = ∑ u ∈ S, p u := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun u _ => h.diag u
  have e4 : ∑ u, (1 / 6 + M' u u / 3 + 2 * N' u u) = S.card / 6 + M'.trace / 3 + 2 * N'.trace := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, Matrix.trace,
      Matrix.diag_apply, Finset.card_univ, Fintype.card_coe]; ring
  have e5 : ∑ u ∈ S, (1 / 6 + M u u / 3 + 2 * N u u) = S.card / 6 + (∑ u ∈ S, M u u) / 3 + 2 * ∑ u ∈ S, N u u := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]; ring
  rw [e4, Fintype.card_coe] at hb
  rw [← Finset.sum_add_sum_compl S, e5]
  linarith

/-- (1.1) a set of at most 7 vertices; `E` is a lower bound for twice the number of its edges. -/
lemma small_set (h : Pair G p M N) (Q : Finset V) (hQ : Q.card ≤ 7) :
    (Q.card : ℝ) / 6 + (∑ u ∈ Q, ((G.neighborFinset u ∩ Q).card : ℝ)) / 3 ≤ ∑ u ∈ Q, (1 / 6 + M u u / 3 + 2 * N u u) := by
  have a := sum_le_card_trace h.hN Q
  have b : 0 ≤ ∑ u ∈ Q, ∑ w ∈ Q, M u w := by
    have := quad_nonneg h.hM (fun u => if u ∈ Q then 1 else 0)
    simpa using this
  have b' : 0 ≤ ∑ u ∈ Q, N u u := Finset.sum_nonneg fun u _ => h.N0 u
  have c : ∑ u ∈ Q, ∑ w ∈ Q, N u w = ∑ u ∈ Q, ∑ w ∈ Q, M u w - ∑ u ∈ Q, p u + ∑ u ∈ Q, ((G.neighborFinset u ∩ Q).card : ℝ) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have : ∀ w ∈ Q, N u w = M u w - (if u = w then p u else 0) + (if w ∈ G.neighborFinset u then 1 else 0) := fun w _ => by
      have := h.ent u w; simp only [SimpleGraph.mem_neighborFinset]; linarith
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos hu,
      Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.inter_comm]
  have d : (Q.card : ℝ) * ∑ u ∈ Q, N u u ≤ 7 * ∑ u ∈ Q, N u u :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) b'
  have e : ∑ u ∈ Q, M u u - ∑ u ∈ Q, N u u = ∑ u ∈ Q, p u := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun u _ => h.diag u
  have f : ∑ u ∈ Q, (1 / 6 + M u u / 3 + 2 * N u u) = Q.card / 6 + (∑ u ∈ Q, M u u) / 3 + 2 * ∑ u ∈ Q, N u u := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]; ring
  rw [f]; linarith

/-- (T0), (T2) and `localB`: the inequality at the chosen vertex -/
lemma vertexB (h : Pair G p M N) {v : V} (hd : 4 ≤ G.degree v)
    (hl : ∀ a b, G.Adj v a → G.Adj v b → G.degree a ≤ 3 → G.degree b ≤ 3 → a = b)
    (hmin : ∀ u, 4 ≤ G.degree u → max (M v v) (N v v) ≤ max (M u u) (N u u)) :
    (G.degree v : ℝ) ≤ (1 / 6 + M v v / 3 + 2 * N v v) + ∑ u ∈ G.neighborFinset v, (1 / 6 + M u u / 3 + 2 * N u u)
      + 7 / 3 * ((∑ w ∈ far G v, M v w ^ 2) / max (M v v) (N v v)) := by
  obtain ⟨w0, hw0⟩ := (G.degree_pos_iff_exists_adj v).1 (by omega)
  have hD := h.D_pos hw0
  have row := h.row v
  set D := max (M v v) (N v v) with hDd
  have hMD : M v v ≤ D := le_max_left _ _
  have hND : N v v ≤ D := le_max_right _ _
  set ξ := ∑ w ∈ far G v, M v w ^ 2
  have ξ0 : 0 ≤ ξ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hi : D * D⁻¹ = 1 := mul_inv_cancel₀ hD.ne'
  have i0 : 0 < D⁻¹ := inv_pos.2 hD
  have adj : ∀ u ∈ G.neighborFinset v, G.Adj v u := fun u hu => by simpa using hu
  have single : ∀ {Z : Matrix V V ℝ}, Z.PosSemidef → Z v v ≤ D → ∀ u, Z v u ^ 2 * D⁻¹ ≤ Z u u := by
    intro Z hZ hZD u
    have m := minor hZ v u
    have : Z v u ^ 2 ≤ D * Z u u := m.trans (mul_le_mul_of_nonneg_right hZD (diag_nn hZ u))
    calc Z v u ^ 2 * D⁻¹ ≤ D * Z u u * D⁻¹ := mul_le_mul_of_nonneg_right this i0.le
      _ = Z u u := by rw [mul_comm D, mul_assoc, hi, mul_one]
  have key := BL.localB (G.neighborFinset v) (fun u => M u u) (fun u => N u u) (fun u => -M v u) hD hi
    (fun u _ => by have := single h.hM hMD u; rwa [neg_sq])
    (fun u hu => by have := single h.hN hND u; rw [h.adj (adj u hu)] at this; rwa [sub_neg_eq_add])
    (fun u => G.degree u ≤ 3) (fun a ha b hb la lb => hl a b (adj a ha) (adj b hb) la lb)
    (fun u _ hu => le_max_iff.1 (hmin u (by omega))) (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hd)
    (fun B hB z hz => by
      have := h.star hD hMD hND B (fun u hu => adj u (hB hu)) z hz
      rwa [div_eq_mul_inv] at this)
  have hv0 : D / 3 ≤ M v v / 3 + 2 * N v v := by
    rcases le_total (M v v) (N v v) with h1 | h1
    · have : D = N v v := max_eq_right h1
      linarith [h.M0 v, h.N0 v]
    · have : D = M v v := max_eq_left h1
      linarith [h.N0 v]
  have cs : ∑ u ∈ G.neighborFinset v, (5 / 6 + 1 / 6 : ℝ) = G.degree v := by
    rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]; norm_num
  have q : 0 ≤ ξ / D := div_nonneg ξ0 hD.le
  rcases key with k | k
  · have : ∑ u ∈ G.neighborFinset v, (M u u / 3 + 2 * N u u - 5 / 6)
        = ∑ u ∈ G.neighborFinset v, (1 / 6 + M u u / 3 + 2 * N u u) - ∑ u ∈ G.neighborFinset v, (5 / 6 + 1 / 6 : ℝ) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
    rw [this, cs] at k; linarith
  · have : ∑ u ∈ G.neighborFinset v, (M u u / 3 + 2 * N u u + 2 * (-M v u * (1 - -M v u)) * D⁻¹ - 5 / 6)
        = ∑ u ∈ G.neighborFinset v, (1 / 6 + M u u / 3 + 2 * N u u) - ∑ u ∈ G.neighborFinset v, (5 / 6 + 1 / 6 : ℝ)
          + 2 * (M v v * N v v + ξ) * D⁻¹ := by
      rw [← row, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [this, cs] at k
    have e : 2 * (M v v * N v v + ξ) * D⁻¹ = 2 * (M v v * N v v * D⁻¹) + 2 * (ξ / D) := by rw [div_eq_mul_inv]; ring
    rw [e] at k
    have hv1 : D / 3 + 2 * (M v v * N v v * D⁻¹) ≤ M v v / 3 + 2 * N v v := by
      rcases le_total (M v v) (N v v) with h1 | h1
      · have : D = N v v := max_eq_right h1
        have e2 : M v v * N v v * D⁻¹ = M v v := by rw [← this, mul_assoc, hi, mul_one]
        rw [e2]; linarith
      · have : D = M v v := max_eq_left h1
        have e2 : M v v * N v v * D⁻¹ = N v v := by rw [← this, mul_comm D, mul_assoc, hi, mul_one]
        rw [e2]; linarith
    linarith
end

set_option maxHeartbeats 1000000 in
/-- **Lemma B**, induction form. -/
theorem lemmaB_core (k : ℕ) : ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ),
    Fintype.card V = k → ∀ M N : Matrix V V ℝ, Pair G p M N → ClaimB G M N := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro V _ _ G _ p hk M N h
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨∅, by simp, by simp⟩
  -- (1.1) reduction by a small set
  have red : ∀ Q J : Finset V, Q.Nonempty → Q.card ≤ 7 → J ⊆ Q → G.IsIndepSet (J : Set V) → (∀ a ∈ J, ∀ b, G.Adj a b → b ∈ Q) →
      (Q.card : ℝ) - J.card ≤ Q.card / 6 + (∑ u ∈ Q, ((G.neighborFinset u ∩ Q).card : ℝ)) / 3 → ClaimB G M N := by
    intro Q J hQ h7 hJQ hJ hN hE
    obtain ⟨M', N', h', ht⟩ := h.del Qᶜ
    have hc : (Qᶜ).card < Fintype.card V := by
      rw [Finset.card_compl]; exact Nat.sub_lt Fintype.card_pos hQ.card_pos
    refine ClaimB.step h Qᶜ J (x := 0) h' (by linarith) (ih _ (by rw [← hk]; exact hc) _ _ _ (Fintype.card_coe _) M' N' h') hJ ?_ ?_ ?_
    · rw [Finset.disjoint_left]; intro a ha; simp [hJQ ha]
    · intro a ha b hb hab; exact (Finset.mem_compl.1 hb) (hN a ha b hab)
    · rw [compl_compl, Finset.card_compl, Nat.cast_sub Q.card_le_univ]
      have := small_set h Q h7
      linarith
  -- (a) degrees 0 and 1
  by_cases h0 : ∃ v, G.degree v = 0
  · obtain ⟨v, hv⟩ := h0
    refine red {v} {v} (by simp) (by simp) (by simp) (by simp) ?_ ?_
    · intro a ha b hab
      rw [Finset.mem_singleton.1 ha] at hab
      have := (G.degree_pos_iff_exists_adj v).2 ⟨b, hab⟩; omega
    · have : 0 ≤ ∑ u ∈ ({v} : Finset V), ((G.neighborFinset u ∩ {v}).card : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      simp only [Finset.card_singleton]; push_cast; linarith
  push Not at h0
  have cc : ∀ {a b : V} {Q : Finset V}, G.Adj a b → b ∈ Q → (1 : ℝ) ≤ ((G.neighborFinset a ∩ Q).card : ℝ) := by
    intro a b Q hab hb
    exact_mod_cast Finset.card_pos.2 ⟨b, by simp [hab, hb]⟩
  by_cases h1 : ∃ v, G.degree v = 1
  · obtain ⟨v, hv⟩ := h1
    obtain ⟨w, hw, hu⟩ := G.degree_eq_one_iff_existsUnique_adj.1 hv
    have c2 : ({v, w} : Finset V).card = 2 := Finset.card_pair hw.ne
    refine red {v, w} {v} (by simp) (by rw [c2]; norm_num) (by simp) (by simp) ?_ ?_
    · intro a ha b hab
      rw [Finset.mem_singleton.1 ha] at hab; simp [hu b hab]
    · rw [Finset.sum_pair hw.ne, c2, Finset.card_singleton]
      have a := cc (Q := {v, w}) hw (by simp)
      have b := cc (Q := {v, w}) hw.symm (by simp)
      push_cast; linarith
  push Not at h1
  -- (b) a vertex of degree ≤ 3 in a triangle
  by_cases h2 : ∃ v a b, G.degree v ≤ 3 ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj a b
  · obtain ⟨v, a, b, hv, hva, hvb, hab⟩ := h2
    set Q := insert v (G.neighborFinset v) with hQ
    have hvN : v ∉ G.neighborFinset v := by simp
    have cQ : Q.card = G.degree v + 1 := by rw [hQ, Finset.card_insert_of_notMem hvN, SimpleGraph.card_neighborFinset_eq_degree]
    refine red Q {v} ⟨v, by simp [hQ]⟩ (by omega) (by simp [hQ]) (by simp) ?_ ?_
    · intro x hx y hxy
      rw [Finset.mem_singleton.1 hx] at hxy; simp [hQ, hxy]
    · have s0 : (G.degree v : ℝ) ≤ ((G.neighborFinset v ∩ Q).card : ℝ) := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact_mod_cast Finset.card_le_card fun x hx => Finset.mem_inter.2 ⟨hx, Finset.mem_insert_of_mem hx⟩
      have s1 : ∑ u ∈ G.neighborFinset v, ((1 : ℝ) + (if u = a then 1 else 0) + (if u = b then 1 else 0))
          ≤ ∑ u ∈ G.neighborFinset v, ((G.neighborFinset u ∩ Q).card : ℝ) := by
        refine Finset.sum_le_sum fun u hu => ?_
        have hu : G.Adj v u := by simpa using hu
        have two : ∀ {x y : V}, G.Adj v x → G.Adj v y → G.Adj x y → (2 : ℝ) ≤ ((G.neighborFinset x ∩ Q).card : ℝ) := by
          intro x y hx hy hxy
          have : ({v, y} : Finset V) ⊆ G.neighborFinset x ∩ Q := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · simp [hQ, hx.symm]
            · simp [hQ, hxy, hy]
          have := Finset.card_le_card this
          rw [Finset.card_pair hy.ne] at this
          exact_mod_cast this
        by_cases ha : u = a
        · subst ha
          rw [if_pos rfl, if_neg hab.ne]
          linarith [two hva hvb hab]
        · by_cases hb : u = b
          · subst hb
            rw [if_pos rfl, if_neg hab.ne']
            linarith [two hvb hva hab.symm]
          · rw [if_neg ha, if_neg hb]
            linarith [cc (Q := Q) hu.symm (by simp [hQ])]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
        Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (by simpa using hva), if_pos (by simpa using hvb), nsmul_eq_mul] at s1
      rw [hQ, Finset.sum_insert hvN, ← hQ, cQ, Finset.card_singleton]; push_cast
      have : (G.degree v : ℝ) ≤ 3 := by exact_mod_cast hv
      linarith
  -- (c) two nonadjacent low vertices with a common neighbour
  by_cases h3 : ∃ v w x, v ≠ w ∧ G.degree v ≤ 3 ∧ G.degree w ≤ 3 ∧ ¬ G.Adj v w ∧ G.Adj x v ∧ G.Adj x w
  · obtain ⟨v, w, x, hvw, hv, hw, hn, hxv, hxw⟩ := h3
    set B := G.neighborFinset v ∪ G.neighborFinset w with hB
    set Q := insert v (insert w B) with hQ
    have hn' : ¬ G.Adj w v := fun h => hn h.symm
    have hwB : w ∉ B := by simp [hB, hn]
    have hvB : v ∉ insert w B := by simp [hB, hvw, hn']
    have cB : B.card + 1 ≤ G.degree v + G.degree w := by
      have := Finset.card_union_add_card_inter (G.neighborFinset v) (G.neighborFinset w)
      rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree, ← hB] at this
      have hx : 0 < (G.neighborFinset v ∩ G.neighborFinset w).card := Finset.card_pos.2 ⟨x, by simp [hxv.symm, hxw.symm]⟩
      omega
    have cQ : Q.card = B.card + 2 := by rw [hQ, Finset.card_insert_of_notMem hvB, Finset.card_insert_of_notMem hwB]
    refine red Q {v, w} ⟨v, by simp [hQ]⟩ (by omega) ?_ ?_ ?_ ?_
    · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> simp [hQ]
    · intro a ha b hb _ hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact G.irrefl hab
      · exact hn hab
      · exact hn hab.symm
      · exact G.irrefl hab
    · intro a ha b hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> simp [hQ, hB, hab]
    · have s0 : ∀ y, (∀ z, G.Adj y z → z ∈ Q) → (G.degree y : ℝ) ≤ ((G.neighborFinset y ∩ Q).card : ℝ) := by
        intro y hy
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact_mod_cast Finset.card_le_card fun z hz => Finset.mem_inter.2 ⟨hz, hy z (by simpa using hz)⟩
      have sv := s0 v fun z hz => by simp [hQ, hB, hz]
      have sw := s0 w fun z hz => by simp [hQ, hB, hz]
      have s1 : ∑ u ∈ B, ((if u ∈ G.neighborFinset v then (1 : ℝ) else 0) + (if u ∈ G.neighborFinset w then 1 else 0))
          ≤ ∑ u ∈ B, ((G.neighborFinset u ∩ Q).card : ℝ) := by
        refine Finset.sum_le_sum fun u _ => ?_
        by_cases a : G.Adj v u <;> by_cases b : G.Adj w u
        · have : ({v, w} : Finset V) ⊆ G.neighborFinset u ∩ Q := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · simp [hQ, a.symm]
            · simp [hQ, b.symm]
          have := Finset.card_le_card this
          rw [Finset.card_pair hvw] at this
          have : (2 : ℝ) ≤ ((G.neighborFinset u ∩ Q).card : ℝ) := by exact_mod_cast this
          simp only [SimpleGraph.mem_neighborFinset, a, b, if_true, if_false]; linarith
        · have := cc (Q := Q) a.symm (by simp [hQ]); simp only [SimpleGraph.mem_neighborFinset, a, b, if_true, if_false]; linarith
        · have := cc (Q := Q) b.symm (by simp [hQ]); simp only [SimpleGraph.mem_neighborFinset, a, b, if_true, if_false]; linarith
        · simp [a, b]
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
        hB, Finset.inter_eq_right.2 Finset.subset_union_left, Finset.inter_eq_right.2 Finset.subset_union_right, ← hB,
        SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at s1
      have e : ∑ u ∈ Q, ((G.neighborFinset u ∩ Q).card : ℝ) = ((G.neighborFinset v ∩ Q).card : ℝ) + (((G.neighborFinset w ∩ Q).card : ℝ)
          + ∑ u ∈ B, ((G.neighborFinset u ∩ Q).card : ℝ)) := by
        conv_lhs => rw [hQ, Finset.sum_insert hvB, Finset.sum_insert hwB]
      rw [e, cQ, Finset.card_pair hvw]
      have k1 : (B.card : ℝ) + 1 ≤ G.degree v + G.degree w := by exact_mod_cast cB
      have k2 : (G.degree v : ℝ) ≤ 3 := by exact_mod_cast hv
      have k3 : (G.degree w : ℝ) ≤ 3 := by exact_mod_cast hw
      push_cast; linarith
  push Not at h2 h3
  -- (d) at most one low neighbour
  have hl : ∀ x a b, G.Adj x a → G.Adj x b → G.degree a ≤ 3 → G.degree b ≤ 3 → a = b := by
    intro x a b hxa hxb la lb
    by_contra hab
    by_cases hadj : G.Adj a b
    · exact h2 a x b la hxa.symm hadj hxb
    · exact h3 a b x hab la lb hadj hxa hxb
  -- (e) a high vertex
  have high : ∃ v, 4 ≤ G.degree v := by
    by_contra hc
    push Not at hc
    obtain ⟨v⟩ := hV
    have hv : 1 < (G.neighborFinset v).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      have a := h0 v; have b := h1 v; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hv
    exact hab (hl v a b (by simpa using ha) (by simpa using hb) (by have := hc a; omega) (by have := hc b; omega))
  obtain ⟨v0, hv0⟩ := high
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image (univ.filter fun v => 4 ≤ G.degree v) (fun u => max (M u u) (N u u))
    ⟨v0, by simp [hv0]⟩
  have hv : 4 ≤ G.degree v := by simpa using hv
  have T := vertexB h hv (hl v) (fun u hu => hmin u (by simp [hu]))
  obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).1 (by omega)
  obtain ⟨M', N', h', ht⟩ := h.del_nbhd (h.D_pos hw)
  have hcard : (Fintype.card V : ℝ) = 1 + G.degree v + (far G v).card := by
    have := split_sum G v (fun _ => (1:ℝ)); simpa using this
  have hlt : (far G v).card < Fintype.card V := by
    have : ((far G v).card : ℝ) < Fintype.card V := by
      rw [hcard]; have : (0:ℝ) ≤ G.degree v := by positivity
      linarith
    exact_mod_cast this
  refine ClaimB.step h (far G v) {v} h' ht (ih _ (by rw [← hk]; exact hlt) _ _ _ (Fintype.card_coe _) M' N' h') (by simp) (by simp [far]) ?_ ?_
  · intro a ha z hz hadj
    rw [Finset.mem_singleton.1 ha] at hadj
    simp only [far, mem_filter, mem_univ, true_and] at hz
    exact hz.2 hadj
  · have e := split_sum G v fun u => (1 / 6 + M u u / 3 + 2 * N u u)
    have e2 := Finset.sum_add_sum_compl (far G v) fun u => (1 / 6 + M u u / 3 + 2 * N u u)
    rw [hcard, Finset.card_singleton]; push_cast
    linarith

/-- **Lemma B.** For every finite graph `G` and real weights `p`, let `μ_i` be the eigenvalues of `diagonal p - A(G)`.
Then `τ(G) = n - α(G) ≤ n/6 + (1/3) ∑ max(μ_i, 0) + 2 ∑ max(-μ_i, 0)`. Equality holds for disjoint edges with `p = 1`. -/
theorem lemmaB {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ)
    (hH : (diagonal p - G.adjMatrix ℝ).IsHermitian) :
    (Fintype.card V : ℝ) - G.indepNum
      ≤ Fintype.card V / 6 + 1 / 3 * ∑ i, max (hH.eigenvalues i) 0 + 2 * ∑ i, max (-hH.eigenvalues i) 0 := by
  obtain ⟨M, N, hM, hN, hMN, hX, tM, tN, -⟩ := parts hH 0
  rw [zero_smul, sub_zero] at hX
  obtain ⟨I, hI, h⟩ := lemmaB_core _ V G p rfl M N ⟨hM, hN, hMN, hX⟩
  have hα : (I.card : ℝ) ≤ G.indepNum := by exact_mod_cast hI.card_le_indepNum
  simp only [sub_zero, zero_sub] at tM tN
  rw [← tM, ← tN]
  have : ∑ u, (1 / 6 + M u u / 3 + 2 * N u u) = Fintype.card V / 6 + 1 / 3 * M.trace + 2 * N.trace := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, Matrix.trace,
      Matrix.diag_apply, Finset.card_univ]; ring
  linarith
end LapEnergy
#print axioms LapEnergy.lemmaB
