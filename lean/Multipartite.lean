/- LE(G) ≥ 2 τ(G) if every component of `G` is a split graph, a trivially perfect graph or a complete multipartite graph.
Complete graphs and threshold graphs are special cases. -/
import CotreeIneq
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

open Matrix Finset

universe u

namespace LapEnergy
namespace CT

/-- `Σ (λ - c)^+` for the complete multipartite graph with parts of the sizes `qs`: eigenvalues `n` (`p - 1` times) and `n - q` (`q - 1` times) -/
noncomputable def phM (qs : List ℕ) (c : ℝ) : ℝ := ((qs.length : ℝ) - 1) * max ((qs.sum : ℝ) - c) 0 + (qs.map fun q : ℕ => ((q : ℝ) - 1) * max ((qs.sum : ℝ) - q - c) 0).sum

lemma lsum_le {f g : ℕ → ℝ} {l : List ℕ} (h : ∀ q ∈ l, f q ≤ g q) : (l.map f).sum ≤ (l.map g).sum := List.sum_le_sum h
lemma lsum_nn {f : ℕ → ℝ} {l : List ℕ} (h : ∀ q ∈ l, 0 ≤ f q) : 0 ≤ (l.map f).sum := List.sum_nonneg fun x hx => by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx; exact h q hq
/-- sum of a quadratic polynomial of `q` -/
lemma lsum_quad (l : List ℕ) (a b d : ℝ) : (l.map fun q : ℕ => a + b * (q : ℝ) + d * (q : ℝ) ^ 2).sum = a * l.length + b * (l.sum : ℕ) + d * ((l.map fun q => q ^ 2).sum : ℕ) := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; push_cast; ring

/-- the inequality for complete multipartite graphs -/
lemma phM_ge {qs : List ℕ} (h1 : ∀ q ∈ qs, 1 ≤ q) {M : ℕ} (hM : M ∈ qs) (hmax : ∀ q ∈ qs, q ≤ M) {m : ℕ} {c : ℝ} (m1 : 1 ≤ m) (hm : (m : ℝ) - 1 < c) (hm' : c ≤ m) :
    ((qs.sum : ℝ) - M) + (1 - 1 / m) * ((qs.sum : ℝ) ^ 2 - ((qs.map fun q => q ^ 2).sum : ℕ) - c * qs.sum) ≤ phM qs c := by
  have m0 : (1 : ℝ) ≤ m := by exact_mod_cast m1
  have c0 : 0 < c := by linarith
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast h1 M hM
  have q1 : ∀ q ∈ qs, (1 : ℝ) ≤ q := fun q hq => by exact_mod_cast h1 q hq
  have qM : ∀ q ∈ qs, (q : ℝ) ≤ M := fun q hq => by exact_mod_cast hmax q hq
  have Mn : M ≤ qs.sum := List.single_le_sum (fun _ _ => Nat.zero_le _) M hM
  have Mn' : (M : ℝ) ≤ qs.sum := by exact_mod_cast Mn
  have p1 : (1 : ℝ) ≤ qs.length := by exact_mod_cast List.length_pos_of_mem hM
  -- p ≤ n ≤ Σ q² ≤ M n
  have f1 : (qs.length : ℝ) ≤ qs.sum := by
    have := lsum_le (l := qs) (f := fun q => 1 + 0 * (q : ℝ) + 0 * (q : ℝ) ^ 2) (g := fun q => 0 + 1 * (q : ℝ) + 0 * (q : ℝ) ^ 2) fun q hq => by have := q1 q hq; linarith
    rw [lsum_quad, lsum_quad] at this; linarith
  have f2 : (qs.sum : ℝ) ≤ ((qs.map fun q => q ^ 2).sum : ℕ) := by
    have := lsum_le (l := qs) (f := fun q => 0 + 1 * (q : ℝ) + 0 * (q : ℝ) ^ 2) (g := fun q => 0 + 0 * (q : ℝ) + 1 * (q : ℝ) ^ 2) fun q hq => by have := q1 q hq; nlinarith
    rw [lsum_quad, lsum_quad] at this; linarith
  have f3 : (((qs.map fun q => q ^ 2).sum : ℕ) : ℝ) ≤ M * qs.sum := by
    have := lsum_le (l := qs) (f := fun q => 0 + 0 * (q : ℝ) + 1 * (q : ℝ) ^ 2) (g := fun q => 0 + M * (q : ℝ) + 0 * (q : ℝ) ^ 2) fun q hq => by have := q1 q hq; have := qM q hq; nlinarith
    rw [lsum_quad, lsum_quad] at this; linarith
  have nn : 0 ≤ phM qs c := add_nonneg (mul_nonneg (by linarith) (le_max_right _ _)) (lsum_nn fun q hq => mul_nonneg (by have := q1 q hq; linarith) (le_max_right _ _))
  have n1 : (1 : ℝ) ≤ qs.sum := M1.trans Mn'
  rcases le_total (qs.sum : ℝ) c with hc | hc
  · -- c ≥ n
    refine le_trans ?_ nn
    have b : 1 - 1 / (qs.sum : ℝ) ≤ 1 - 1 / m := by
      have := one_div_le_one_div_of_le (show (0 : ℝ) < qs.sum by linarith) (hc.trans hm'); linarith
    have g : (qs.sum : ℝ) ≤ c * qs.sum - ((qs.sum : ℝ) ^ 2 - ((qs.map fun q => q ^ 2).sum : ℕ)) := by nlinarith
    have b0 : 0 ≤ 1 - 1 / (qs.sum : ℝ) := by rw [sub_nonneg, div_le_one (by linarith)]; exact n1
    have := mul_le_mul b g (by linarith) (b0.trans b)
    have e : (1 - 1 / (qs.sum : ℝ)) * qs.sum = qs.sum - 1 := by field_simp
    rw [e] at this; nlinarith
  rcases le_total c ((qs.sum : ℝ) - M) with hA | hB
  · -- all eigenvalues except 0 are at least c
    have e : phM qs c = (qs.sum - 1 : ℝ) * (qs.sum - c) - ((qs.map fun q => q ^ 2).sum : ℕ) + qs.sum := by
      unfold phM
      rw [max_eq_left (by linarith)]
      have : (qs.map fun q : ℕ => ((q : ℝ) - 1) * max ((qs.sum : ℝ) - q - c) 0) = qs.map fun q : ℕ => -((qs.sum : ℝ) - c) + ((qs.sum : ℝ) - c + 1) * (q : ℝ) + (-1) * (q : ℝ) ^ 2 := by
        refine List.map_congr_left fun q hq => ?_
        rw [max_eq_left (by have := qM q hq; linarith)]; ring
      rw [this, lsum_quad]; ring
    rw [e]
    have mn : m ≤ qs.sum := by
      have : (m : ℝ) < qs.sum + 1 := by linarith
      have : m < qs.sum + 1 := by exact_mod_cast this
      omega
    have mn' : (m : ℝ) ≤ qs.sum := by exact_mod_cast mn
    have k1 : (qs.sum : ℝ) * (qs.sum - c - M) ≤ qs.sum * (qs.sum - c) - ((qs.map fun q => q ^ 2).sum : ℕ) := by linarith
    have k2 : (m : ℝ) * (qs.sum - c - M) ≤ qs.sum * (qs.sum - c - M) := mul_le_mul_of_nonneg_right mn' (by linarith)
    have k3 : (qs.sum : ℝ) - c - M ≤ (qs.sum * (qs.sum - c) - ((qs.map fun q => q ^ 2).sum : ℕ)) / m := by rw [le_div_iff₀ (by linarith)]; linarith
    have e2 : (1 - 1 / (m : ℝ)) * ((qs.sum : ℝ) ^ 2 - ((qs.map fun q => q ^ 2).sum : ℕ) - c * qs.sum) = (qs.sum * (qs.sum - c) - ((qs.map fun q => q ^ 2).sum : ℕ)) - (qs.sum * (qs.sum - c) - ((qs.map fun q => q ^ 2).sum : ℕ)) / m := by ring
    rw [e2]; linarith
  -- n - M ≤ c ≤ n
  rcases (show m = 1 ∨ 2 ≤ m by omega) with h | m2
  · subst h
    rw [Nat.cast_one] at hm' ⊢
    rw [show (1 : ℝ) - 1 / 1 = 0 by norm_num, zero_mul, add_zero]
    rcases Nat.lt_or_ge M qs.sum with h | h
    · -- c = 1 = n - M
      have h' : (M : ℝ) + 1 ≤ qs.sum := by exact_mod_cast h
      have hc1 : c = 1 := by linarith
      have hM1 : (qs.sum : ℝ) - M = 1 := by linarith
      have t : (1 : ℝ) ≤ phM qs c := by
        have p2 : (2 : ℝ) ≤ qs.length := by
          by_contra hlt
          have : qs.length = 1 := by
            have h2 : qs.length < 2 := by exact_mod_cast not_le.1 hlt
            have := List.length_pos_of_mem hM; omega
          obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 this
          rw [hx] at hM h; simp at hM h; omega
        have a1 : (0 : ℝ) ≤ (qs.map fun q : ℕ => ((q : ℝ) - 1) * max ((qs.sum : ℝ) - q - c) 0).sum := lsum_nn fun q hq => mul_nonneg (by have := q1 q hq; linarith) (le_max_right _ _)
        have a2 : (1 : ℝ) ≤ ((qs.length : ℝ) - 1) * max ((qs.sum : ℝ) - c) 0 := by
          have : (1 : ℝ) ≤ max ((qs.sum : ℝ) - c) 0 := le_max_of_le_left (by linarith)
          nlinarith
        unfold phM; linarith
      rw [hM1]; exact t
    · have : (qs.sum : ℝ) ≤ M := by exact_mod_cast h
      linarith
  have m2' : (2 : ℝ) ≤ m := by exact_mod_cast m2
  have β2 : 1 / 2 ≤ 1 - 1 / (m : ℝ) := by
    have := one_div_le_one_div_of_le (show (0 : ℝ) < 2 by norm_num) m2'; linarith
  set β := 1 - 1 / (m : ℝ) with hβ
  have β1 : β ≤ 1 := by have : 0 ≤ 1 / (m : ℝ) := by positivity
                        linarith
  -- it suffices to bound the sum over the parts
  suffices h : (qs.sum : ℝ) - c - M ≤ (qs.map fun q : ℕ => ((q : ℝ) - 1) * max ((qs.sum : ℝ) - q - c) 0 + ((qs.sum - c : ℝ) + (-1 - β * (qs.sum - c)) * (q : ℝ) + β * (q : ℝ) ^ 2)).sum by
    rw [List.sum_map_add, lsum_quad] at h
    unfold phM; rw [max_eq_left (by linarith)]; linarith
  rcases le_or_gt c ((qs.sum : ℝ) - 1) with hc1 | hc1
  · refine le_trans (by linarith) (lsum_nn fun q hq => ?_)
    have e : ((qs.sum - c : ℝ) + (-1 - β * (qs.sum - c)) * (q : ℝ) + β * (q : ℝ) ^ 2) = (1 - β * q) * (qs.sum - q - c) := by ring
    rw [e]
    have hq1 := q1 q hq
    rcases le_total 0 ((qs.sum : ℝ) - q - c) with h | h
    · rw [max_eq_left h, ← add_mul]; exact mul_nonneg (by nlinarith) h
    · rw [max_eq_right h, mul_zero, zero_add]
      rcases (h1 q hq).eq_or_lt with h2 | h2
      · rw [← h2, Nat.cast_one] at h ⊢
        have : (qs.sum : ℝ) - 1 - c = 0 := by linarith
        rw [this, mul_zero]
      · have : (2 : ℝ) ≤ q := by exact_mod_cast h2
        exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) h
  · -- n - 1 ≤ c ≤ n
    have mn : (m : ℝ) ≥ qs.sum := by
      have : qs.sum < m + 1 := by exact_mod_cast (show (qs.sum : ℝ) < m + 1 by linarith)
      exact_mod_cast (by omega : qs.sum ≤ m)
    have βn : (qs.sum : ℝ) - 1 ≤ β * qs.sum := by
      have : (qs.sum : ℝ) / m ≤ 1 := (div_le_one (by linarith)).2 mn
      have e : β * qs.sum = qs.sum - qs.sum / m := by rw [hβ]; ring
      rw [e]; linarith
    set y := 1 - ((qs.sum : ℝ) - c) with hy
    have y0 : 0 ≤ y := by linarith
    have := lsum_le (l := qs) (f := fun q => -y + (y * β) * (q : ℝ) + 0 * (q : ℝ) ^ 2)
      (g := fun q : ℕ => ((q : ℝ) - 1) * max ((qs.sum : ℝ) - q - c) 0 + ((qs.sum - c : ℝ) + (-1 - β * (qs.sum - c)) * (q : ℝ) + β * (q : ℝ) ^ 2)) fun q hq => by
        have hq1 := q1 q hq
        rw [max_eq_right (by linarith), mul_zero, zero_add]
        have e : ((qs.sum - c : ℝ) + (-1 - β * (qs.sum - c)) * (q : ℝ) + β * (q : ℝ) ^ 2) - (-y + (y * β) * (q : ℝ) + 0 * (q : ℝ) ^ 2) = (q - 1) * (β * q - 1) := by rw [hy]; ring
        have : 0 ≤ ((q : ℝ) - 1) * (β * q - 1) := by
          rcases (h1 q hq).eq_or_lt with h2 | h2
          · rw [← h2]; norm_num
          · have : (2 : ℝ) ≤ q := by exact_mod_cast h2
            exact mul_nonneg (by linarith) (by nlinarith)
        linarith
    refine le_trans ?_ this
    rw [lsum_quad]
    have := mul_le_mul_of_nonneg_left βn y0
    have := mul_le_mul_of_nonneg_left f1 y0
    linarith
end CT

section
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma indep_rep (k : ℕ) : ∀ S : Finset V, S.card = k + 1 → G.IsIndepSet (S : Set V) → ∃ t, Rep G S t ∧ t.sp = List.replicate k 0 ∧ t.z = 0 ∧ t.α = k + 1 := by
  induction k with
  | zero => intro S hS _; obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hS; exact ⟨_, Rep.leaf v, rfl, rfl, rfl⟩
  | succ k ih =>
    intro S hS hI
    obtain ⟨v, hv⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨t, ht, h1, h2, h3⟩ := ih (S.erase v) (by rw [Finset.card_erase_of_mem hv]; omega) (hI.mono (by simp))
    have e : {v} ∪ S.erase v = S := by rw [← Finset.insert_eq]; exact Finset.insert_erase hv
    have U := (Rep.leaf (G := G) v).union ht (by simp) (fun x hx y hy => by
      rw [Finset.mem_singleton.1 hx]; exact hI hv (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm)
    rw [e] at U
    refine ⟨.union .leaf t, U, ?_, ?_, ?_⟩
    · simp [CT.sp, h1, List.replicate_succ]
    · simp [CT.z, h2]
    · simp [CT.α, h3]; omega

/-- a set on which non-adjacency is transitive comes from a list of part sizes -/
lemma multi_rep (k : ℕ) : ∀ S : Finset V, S.card = k → S.Nonempty → (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ G.Adj x y → ¬ G.Adj y z → ¬ G.Adj x z) →
    ∃ (t : CT) (qs : List ℕ), Rep G S t ∧ qs ≠ [] ∧ (∀ q ∈ qs, 1 ≤ q ∧ q ≤ t.α) ∧ t.n = qs.sum ∧ t.z + (qs.map fun q => q ^ 2).sum = qs.sum ^ 2 ∧ ∀ c : ℝ, CT.phi t.sp c = CT.phM qs c := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro S hk hne htr
  obtain ⟨v, hv⟩ := hne
  set P := S.filter fun w => ¬ G.Adj v w with hP
  set R := S.filter fun w => G.Adj v w with hR
  have PS : P ⊆ S := Finset.filter_subset _ _
  have RS : R ⊆ S := Finset.filter_subset _ _
  have vP : v ∈ P := by simp [hP, hv]
  have hd : Disjoint P R := by rw [Finset.disjoint_left]; intro x hx hx'; exact (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hx').2
  have hU : P ∪ R = S := by ext x; simp only [hP, hR, Finset.mem_union, Finset.mem_filter]; tauto
  have iP : G.IsIndepSet (P : Set V) := fun x hx y hy _ => by
    obtain ⟨x1, x2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
    obtain ⟨y1, y2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
    exact htr x x1 v hv y y1 (fun h => x2 h.symm) y2
  have cP := Finset.card_pos.2 ⟨v, vP⟩
  obtain ⟨q, hq⟩ : ∃ q, P.card = q + 1 := ⟨P.card - 1, by omega⟩
  obtain ⟨s, hs, s1, s2, s3⟩ := indep_rep q P hq iP
  have sn : s.n = q + 1 := by rw [← hs.card, hq]
  have φs : ∀ c : ℝ, CT.phi s.sp c = q * max (0 - c) 0 := fun c => by
    rw [s1]; unfold CT.phi; rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul]; simp
  rcases R.eq_empty_or_nonempty with hR0 | hRne
  · have : S = P := by rw [← hU, hR0, Finset.union_empty]
    refine ⟨s, [q + 1], this ▸ hs, by simp, by simp [s3], by simp [sn], by simp [s2], fun c => ?_⟩
    rw [φs]; unfold CT.phM; simp
  · have cU := Finset.card_union_of_disjoint hd
    rw [hU] at cU
    obtain ⟨t, qs, ht, t1, t2, t3, t4, t5⟩ := ih R.card (by omega) R rfl hRne fun x hx y hy z hz => htr x (RS hx) y (RS hy) z (RS hz)
    have adj : ∀ x ∈ P, ∀ y ∈ R, G.Adj x y := fun x hx y hy => by
      by_contra h
      exact htr v hv x (PS hx) y (RS hy) (Finset.mem_filter.1 hx).2 h (Finset.mem_filter.1 hy).2
    refine ⟨.join s t, (q + 1) :: qs, hU ▸ hs.join ht hd adj, by simp, ?_, ?_, ?_, fun c => ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨by omega, by rw [← s3]; exact le_max_left _ _⟩
      · exact ⟨(t2 x hx).1, (t2 x hx).2.trans (le_max_right _ _)⟩
    · simp [CT.n, sn, t3]
    · simp only [CT.z, s2, sn, t3, List.map_cons, List.sum_cons]; nlinarith
    · have φ : CT.phi (CT.join s t).sp c = max (((q : ℝ) + 1 + qs.sum) - c) 0 + (CT.phi s.sp (c - qs.sum) + CT.phi t.sp (c - (q + 1))) := by
        show CT.phi ((s.n + t.n) :: ((s.sp).map (· + t.n) ++ (t.sp).map (· + s.n))) c = _
        rw [CT.phi_cons, CT.phi_append, CT.phi_shift, CT.phi_shift, sn, t3]; push_cast [-Nat.cast_list_sum]; rfl
      rw [φ, φs, t5]
      unfold CT.phM
      simp only [List.length_cons, List.sum_cons, List.map_cons]
      push_cast [-Nat.cast_list_sum]
      have e : (qs.map fun x : ℕ => ((x : ℝ) - 1) * max ((qs.sum : ℝ) - x - (c - (q + 1))) 0) = qs.map fun x : ℕ => ((x : ℝ) - 1) * max ((q : ℝ) + 1 + qs.sum - x - c) 0 :=
        List.map_congr_left fun x _ => by congr 2; ring
      rw [e, show (0 : ℝ) - (c - qs.sum) = q + 1 + qs.sum - (q + 1) - c by ring, show (qs.sum : ℝ) - (c - (q + 1)) = q + 1 + qs.sum - c by ring]
      ring

/-- **LE(G) ≥ 2 τ(G) if every component of `G` is a split graph, a trivially perfect graph or a complete multipartite graph.** Complete graphs are complete
multipartite; threshold graphs (no induced `2K₂`, `P₄`, `C₄`) are split and trivially perfect. -/
theorem lapEnergy_ge_two_tau_of_components (h : ∀ K : G.ConnectedComponent, IsSplitGraph K.toSimpleGraph ∨ IsTriviallyPerfect K.toSimpleGraph ∨ K.toSimpleGraph.IsCompleteMultipartite) :
    2 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  classical
  refine two_tau_of_Wset fun m c h1 h2 m1 K => ?_
  rcases h K with hK | hK | hK
  · exact Wset_split_or_tp h1 h2 m1 K (Or.inl hK)
  · exact Wset_split_or_tp h1 h2 m1 K (Or.inr hK)
  set S := Finset.univ.filter fun v => G.connectedComponentMk v = K with hS
  have mS : ∀ v, v ∈ S → v ∈ K.supp := fun v hv => by simpa [hS, SimpleGraph.ConnectedComponent.mem_supp_iff] using hv
  obtain ⟨t, qs, ht, q0, q1, tn, tz, tφ⟩ := multi_rep (G := G) _ S rfl (by obtain ⟨v, hv⟩ := K.nonempty_supp; exact ⟨v, by simpa [hS, SimpleGraph.ConnectedComponent.mem_supp_iff] using hv⟩)
    (fun x hx y hy z hz h1 h2 => hK.trans ⟨x, mS x hx⟩ ⟨y, mS y hy⟩ ⟨z, mS z hz⟩ h1 h2)
  obtain ⟨M, hM, hmax⟩ : ∃ M ∈ qs, ∀ q ∈ qs, q ≤ M := by
    obtain ⟨M, hM, h⟩ := Finset.exists_max_image qs.toFinset id (List.toFinset_nonempty_iff _ |>.2 q0)
    exact ⟨M, List.mem_toFinset.1 hM, fun q hq => h q (List.mem_toFinset.2 hq)⟩
  have := CT.phM_ge (fun q hq => (q1 q hq).1) hM hmax m1 h1 h2
  obtain ⟨I, hI, iI, cI⟩ := ht.ind
  obtain ⟨Q, hQ, -, fQ⟩ := ht.spec c
  refine ⟨I, hI, iI, Q, hQ, ?_⟩
  rw [fQ, tφ, ht.deg, ht.card, cI, tn]
  have a : (M : ℝ) ≤ t.α := by exact_mod_cast (q1 M hM).2
  have z : (t.z : ℝ) = (qs.sum : ℝ) ^ 2 - ((qs.map fun q => q ^ 2).sum : ℕ) := by rw [eq_sub_iff_add_eq]; exact_mod_cast tz
  rw [z]; linarith
end
end LapEnergy
#print axioms LapEnergy.lapEnergy_ge_two_tau_of_components
