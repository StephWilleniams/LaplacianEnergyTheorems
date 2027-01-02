/- Connected split graphs satisfy `tr (L - c I)^+ ≥ τ + β tr(L - c I)`: the case distinction. -/
import SplitG

open Matrix Finset

universe u

namespace LapEnergy

/-! Arithmetic. `k = |K|`, `q = |I|`, `E` = number of edges between `K` and `I`, `σ = Σ_I (d_i - c)^+`, `s = Σ_I (c - d_i)^+`. -/
namespace SplitArith

/-- value of the first projection -/
noncomputable def Fa (k E c σ : ℝ) : ℝ := k * (k - 1) + (1 - 1 / k) * E - c * (k - 1) + σ

lemma key (k q E m c σ s : ℝ) (hk : 0 < k) (hm : 0 < m) (hs : σ - s = E - c * q) :
    m * k * (Fa k E c σ - (k - 1) - (1 - 1 / m) * (k * (k - 1) + 2 * E - c * (k + q))) = (k - m) * (k * (k - 1 - c) + E) + k * σ + k * (m - 1) * s := by
  have : s = σ - E + c * q := by linarith
  subst this; unfold Fa; field_simp; ring

lemma caseI {k q E m : ℕ} {c σ s : ℝ} (hk : 1 ≤ k) (m1 : 1 ≤ m) (hm : (m : ℝ) - 1 < c) (hm' : c ≤ m) (σ0 : 0 ≤ σ) (s0 : 0 ≤ s) (hs : σ - s = E - c * q) (hE : E ≤ (k - 1) * q) :
    ((k : ℝ) - 1) + (1 - 1 / m) * (k * (k - 1) + 2 * E - c * (k + q)) ≤ Fa k E c σ := by
  have k0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have m0 : (1 : ℝ) ≤ m := by exact_mod_cast m1
  have hE' : (E : ℝ) ≤ (k - 1) * q := by have : ((k - 1 : ℕ) : ℝ) = k - 1 := by push_cast [Nat.cast_sub hk]; ring
                                         rw [← this]; exact_mod_cast hE
  have e := key k q E m c σ s (by linarith) (by linarith) hs
  suffices h : 0 ≤ (k - m) * (k * (k - 1 - c) + E) + k * σ + k * (m - 1) * s by
    rw [← e] at h
    have := nonneg_of_mul_nonneg_right h (by positivity); linarith
  have p1 : 0 ≤ k * σ := by positivity
  have p2 : 0 ≤ k * (m - 1) * s := mul_nonneg (mul_nonneg (by linarith) (by linarith)) s0
  rcases Nat.lt_trichotomy m k with h | h | h
  · have h : (m : ℝ) + 1 ≤ k := by exact_mod_cast h
    have : 0 ≤ (k - m) * (k * (k - 1 - c) + E) := mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) (by linarith)) (Nat.cast_nonneg _))
    linarith
  · subst h; rw [sub_self, zero_mul]; linarith
  · have h : (k : ℝ) + 1 ≤ m := by exact_mod_cast h
    have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    set r := c - k + 1 with hr
    have r1 : (m : ℝ) - k ≤ r := by linarith
    have sr : r * q ≤ s := by nlinarith
    have a1 := mul_le_mul_of_nonneg_left sr (show 0 ≤ k * (m - 1 : ℝ) by nlinarith)
    have a2 := mul_le_mul_of_nonneg_left hE' (show 0 ≤ (m : ℝ) - k by linarith)
    have a3 := mul_le_mul_of_nonneg_right r1 (show 0 ≤ (k - 1 : ℝ) * q by nlinarith)
    have a4 : 0 ≤ (m - k) * (k * r) := mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    have a5 : 0 ≤ r * q * (k * (m - 1) - (k - 1)) := mul_nonneg (mul_nonneg (by linarith) q0) (by nlinarith)
    have e2 : k * (k - 1 - c) + (E : ℝ) = E - k * r := by rw [hr]; ring
    rw [e2]; nlinarith

/-- value of the second projection -/
noncomputable def Fb (k q E c : ℝ) : ℝ := k * (k - 1) + 2 * E - c * (k + q - 1)

set_option maxHeartbeats 2000000 in
/-- all vertices of `K` have a neighbour in `I` -/
lemma caseII {k q E m : ℕ} {c σ s : ℝ} (hk : 1 ≤ k) (m1 : 2 ≤ m) (hm : (m : ℝ) - 1 < c) (hm' : c ≤ m) (σ0 : 0 ≤ σ) (s0 : 0 ≤ s) (hs : σ - s = E - c * q) (hE : E ≤ (k - 1) * q) (hkE : k ≤ E)
    (hσ : (k : ℝ) - 1 < c → σ = 0) (h2 : ¬ (k = 2 ∧ m = 2)) (h3 : ¬ (m = 3 ∧ k = 3 ∧ q = 2 ∧ (E = 3 ∨ E = 4))) (h4 : ¬ (m = 4 ∧ k = 4 ∧ q = 2 ∧ E = 5)) :
    (k : ℝ) + (1 - 1 / m) * (k * (k - 1) + 2 * E - c * (k + q)) ≤ Fa k E c σ ∨ (k : ℝ) + (1 - 1 / m) * (k * (k - 1) + 2 * E - c * (k + q)) ≤ Fb k q E c := by
  have k0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have m0 : (2 : ℝ) ≤ m := by exact_mod_cast m1
  have hE' : (E : ℝ) ≤ (k - 1) * q := by have : ((k - 1 : ℕ) : ℝ) = k - 1 := by push_cast [Nat.cast_sub hk]; ring
                                         rw [← this]; exact_mod_cast hE
  have hkE' : (k : ℝ) ≤ E := by exact_mod_cast hkE
  have k2 : 2 ≤ k := by by_contra h; have : k = 1 := by omega
                        subst this; simp at hE; omega
  have q2 : 2 ≤ q := by
    by_contra h
    have : (k - 1) * q ≤ (k - 1) * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  have q2' : (2 : ℝ) ≤ q := by exact_mod_cast q2
  have k2' : (2 : ℝ) ≤ k := by exact_mod_cast k2
  have e := key k q E m c σ s (by linarith) (by linarith) hs
  have fa : ∀ {x : ℝ}, x = (k - m) * (k * (k - 1 - c) + E) + k * σ + k * (m - 1) * s → (m : ℝ) * k ≤ x → (k : ℝ) + (1 - 1 / m) * (k * (k - 1) + 2 * E - c * (k + q)) ≤ Fa k E c σ := by
    intro x hx h
    rw [hx, ← e] at h
    have : (1 : ℝ) ≤ Fa k E c σ - (k - 1) - (1 - 1 / m) * (k * (k - 1) + 2 * E - c * (k + q)) := by
      refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < m * k by positivity); linarith
    linarith
  have fb : (m : ℝ) * (k - c) ≤ k * (k - 1) + 2 * E - c * (k + q) → (k : ℝ) + (1 - 1 / m) * (k * (k - 1) + 2 * E - c * (k + q)) ≤ Fb k q E c := by
    intro h
    have : (k : ℝ) - c ≤ (k * (k - 1) + 2 * E - c * (k + q)) / m := by rw [le_div_iff₀ (by linarith)]; linarith
    have e : (1 - 1 / m) * (k * (k - 1) + 2 * E - c * (k + q)) = (k * (k - 1) + 2 * E - c * (k + q)) - (k * (k - 1) + 2 * E - c * (k + q)) / (m : ℝ) := by ring
    rw [e]; unfold Fb; linarith
  rcases Nat.lt_trichotomy m k with h | h | h
  · -- c ≤ k - 1
    have h : (m : ℝ) + 1 ≤ k := by exact_mod_cast h
    set P := (k - m) * (k - c) with hP
    have P1 : 1 ≤ P := by nlinarith
    rcases le_total s (P + E - k + σ) with c1 | c1
    · right; refine fb ?_
      have : (E : ℝ) - c * q = σ - s := hs.symm
      nlinarith
    · left; refine fa rfl ?_
      have a1 := mul_le_mul_of_nonneg_left c1 (show 0 ≤ k * (m - 1 : ℝ) by nlinarith)
      have a2 : (k - m) * (k * (k - 1 - c) + (E : ℝ)) = k * P - k * (k - m) + (k - m) * E := by rw [hP]; ring
      have a3 : 0 ≤ (k - m + k * (m - 1) : ℝ) * (E - k) := mul_nonneg (by nlinarith) (by linarith)
      have a4 : 0 ≤ (k * m : ℝ) * (P - 1) := mul_nonneg (by positivity) (by linarith)
      have a5 : 0 ≤ k * (m - 1 : ℝ) * σ := mul_nonneg (by nlinarith) σ0
      rw [a2]; nlinarith
  · subst h
    have σz := hσ (by linarith)
    subst σz
    have es : s = c * q - E := by linarith
    by_contra hcon
    push Not at hcon
    obtain ⟨ha, hb⟩ := hcon
    have ha' : m * (m - 1) * s < (m : ℝ) * m := by
      by_contra h; push Not at h
      exact absurd (fa (x := m * (m - 1) * s) (by ring) h) (not_le.2 ha)
    have hb' : (m : ℝ) * (m - 1) + 2 * E - c * (m + q) < m * (m - c) := by
      by_contra h; push Not at h; exact absurd (fb h) (not_le.2 hb)
    have ha2 : (m - 1) * s < (m : ℝ) := lt_of_mul_lt_mul_left (by linarith) (show (0 : ℝ) ≤ m by linarith)
    have hb2 : (E : ℝ) - s < m := by rw [es]; linarith
    have s1 : (m - 1 : ℝ) * q - E < s := by rw [es]; have := mul_lt_mul_of_pos_right hm (show (0 : ℝ) < q by linarith); linarith
    clear ha hb ha' hb' fa fb e
    rcases (show m = 2 ∨ m = 3 ∨ m = 4 ∨ 5 ≤ m by omega) with h' | h' | h' | h5
    · exact h2 ⟨h', h'⟩
    · have mr : (m : ℝ) = 3 := by exact_mod_cast h'
      rw [mr] at ha2 hb2 s1
      have E4 : E < 5 := by exact_mod_cast (show (E : ℝ) < 5 by linarith)
      have E4' : (E : ℝ) ≤ 4 := by exact_mod_cast (by omega : E ≤ 4)
      have q3 : q < 3 := by exact_mod_cast (show (q : ℝ) < 3 by linarith)
      exact h3 ⟨h', h', by omega, by omega⟩
    · have mr : (m : ℝ) = 4 := by exact_mod_cast h'
      rw [mr] at ha2 hb2 s1
      have E4 : E < 6 := by exact_mod_cast (show (E : ℝ) < 6 by linarith)
      have E5 : (E : ℝ) ≤ 5 := by exact_mod_cast (by omega : E ≤ 5)
      have q3 : q < 3 := by exact_mod_cast (show (q : ℝ) < 3 by linarith)
      have q22 : (q : ℝ) = 2 := by exact_mod_cast (by omega : q = 2)
      rw [q22] at s1
      have : 4 < E := by exact_mod_cast (show (4 : ℝ) < E by linarith)
      exact h4 ⟨h', h', by omega, by omega⟩
    · have m5 : (5 : ℝ) ≤ m := by exact_mod_cast h5
      have s2 : s < 2 := by nlinarith
      have : E < m + 2 := by exact_mod_cast (show (E : ℝ) < m + 2 by linarith)
      have : (E : ℝ) ≤ m + 1 := by exact_mod_cast (by omega : E ≤ m + 1)
      nlinarith
  · left; refine fa rfl ?_
    have h : (k : ℝ) + 1 ≤ m := by exact_mod_cast h
    have σz := hσ (by linarith)
    subst σz
    set r := c - k + 1 with hr
    have r1 : (m : ℝ) - k ≤ r := by linarith
    have r2 : 1 ≤ r := by linarith
    have es : s = c * q - E := by linarith
    have sr : r * q ≤ s := by rw [es, hr]; nlinarith
    have a1 := mul_le_mul_of_nonneg_left sr (show 0 ≤ k * (m - 1 : ℝ) by nlinarith)
    have a2 := mul_le_mul_of_nonneg_left hE' (show 0 ≤ (m : ℝ) - k by linarith)
    have a3 := mul_le_mul_of_nonneg_right r1 (show 0 ≤ (k - 1 : ℝ) * q by nlinarith)
    have X0 : (0 : ℝ) ≤ k * (m - 1) - (k - 1) := by nlinarith
    have a5 : 2 * (k * (m - 1) - (k - 1 : ℝ)) ≤ r * q * (k * (m - 1) - (k - 1)) := mul_le_mul_of_nonneg_right (by nlinarith) X0
    have a4 : (k : ℝ) ≤ (m - k) * (k * r) := by
      have b1 : (k : ℝ) ≤ k * r := by nlinarith
      have b2 := mul_nonneg (show 0 ≤ (m : ℝ) - k - 1 by linarith) (show 0 ≤ k * r by linarith)
      linarith
    have a6 : (m : ℝ) * k ≤ 2 * (k * (m - 1) - (k - 1)) + k := by nlinarith
    have e2 : k * (k - 1 - c) + (E : ℝ) = E - k * r := by rw [hr]; ring
    rw [e2]; nlinarith
end SplitArith

section
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma dg_union {A B : Finset V} (h : Disjoint A B) (u : V) : dg G (A ∪ B) u = dg G A u + dg G B u := Finset.sum_union h
lemma dg_card (S : Finset V) (u : V) : dg G S u = ((S.filter (G.Adj u)).card : ℝ) := by unfold dg; simp

lemma dg_zero {S : Finset V} {u : V} (h : ∀ v ∈ S, ¬ G.Adj u v) : dg G S u = 0 := Finset.sum_eq_zero fun v hv => if_neg (h v hv)
lemma dg_clique {K : Finset V} (h : G.IsClique (K : Set V)) {u : V} (hu : u ∈ K) : dg G K u = K.card - 1 := by
  rw [dg_card]
  have : K.filter (G.Adj u) = K.erase u := by
    ext v; simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.2.ne', h.1⟩, fun hv => ⟨hv.2, h hu hv.2 (Ne.symm hv.1)⟩⟩
  rw [this, Finset.card_erase_of_mem hu, Nat.cast_sub (Finset.card_pos.2 ⟨u, hu⟩)]; simp

/-- **Connected split graphs:** a clique `K` and an independent set `I`; each vertex of `I` has a neighbour and a non-neighbour in `K`. -/
theorem Wset_of_split {m : ℕ} {c : ℝ} (hm : (m : ℝ) - 1 < c) (hm' : c ≤ m) (m1 : 1 ≤ m) {K I : Finset V} (hd : Disjoint K I) (hKne : K.Nonempty) (hK : G.IsClique (K : Set V))
    (hI : G.IsIndepSet (I : Set V)) (hI1 : ∀ i ∈ I, ∃ v ∈ K, G.Adj i v) (hI2 : ∀ i ∈ I, ∃ v ∈ K, ¬ G.Adj i v) : Wset G 1 (1 - 1 / m) c (K ∪ I) := by
  have k1 : 1 ≤ K.card := Finset.card_pos.2 hKne
  have k1' : (1 : ℝ) ≤ K.card := by exact_mod_cast k1
  have m0 : (1 : ℝ) ≤ m := by exact_mod_cast m1
  have KS : K ⊆ K ∪ I := Finset.subset_union_left
  have IS : I ⊆ K ∪ I := Finset.subset_union_right
  have cS : ((K ∪ I).card : ℝ) = K.card + I.card := by rw [Finset.card_union_of_disjoint hd]; push_cast; ring
  let δ : V → ℕ := fun i => (K.filter (G.Adj i)).card
  have dI0 : ∀ i ∈ I, dg G I i = 0 := fun i hi => dg_zero fun j hj h => hI hi hj h.ne h
  have dI : ∀ i ∈ I, dg G (K ∪ I) i = δ i := fun i hi => by rw [dg_union hd, dI0 i hi, add_zero, dg_card]
  have δ1 : ∀ i ∈ I, 1 ≤ δ i := fun i hi => by obtain ⟨v, hv, h⟩ := hI1 i hi; exact Finset.card_pos.2 ⟨v, by simp [hv, h]⟩
  have δ2 : ∀ i ∈ I, δ i ≤ K.card - 1 := fun i hi => by
    obtain ⟨v, hv, h⟩ := hI2 i hi
    have : (K.filter (G.Adj i)).card < K.card := Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hh => h (Finset.mem_filter.1 (hh hv)).2⟩
    show (K.filter (G.Adj i)).card ≤ _; omega
  obtain ⟨E, hE⟩ : ∃ E, E = ∑ i ∈ I, δ i := ⟨_, rfl⟩
  have hEr : (E : ℝ) = ∑ i ∈ I, dg G (K ∪ I) i := by rw [hE]; push_cast; exact (Finset.sum_congr rfl dI).symm
  have E1 : E ≤ (K.card - 1) * I.card := by
    rw [hE, mul_comm]; simpa using Finset.sum_le_card_nsmul I δ _ δ2
  have EI : I.card ≤ E := by rw [hE]; simpa using Finset.card_nsmul_le_sum I δ 1 δ1
  have swap : ∑ u ∈ K, dg G I u = E := by
    rw [hEr, Finset.sum_congr rfl fun i hi => show dg G (K ∪ I) i = dg G K i by rw [dg_union hd, dI0 i hi, add_zero]]
    unfold dg; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by simp only [G.adj_comm v u]
  have dK : ∑ u ∈ K, dg G (K ∪ I) u = K.card * (K.card - 1) + E := by
    rw [Finset.sum_congr rfl fun u _ => dg_union hd u, Finset.sum_add_distrib, swap, Finset.sum_congr rfl fun u hu => dg_clique hK hu]; simp only [Finset.sum_const, nsmul_eq_mul]
  have E2K : E2 G K = K.card * (K.card - 1) := by
    show ∑ u ∈ K, dg G K u = _; rw [Finset.sum_congr rfl fun u hu => dg_clique hK hu]; simp only [Finset.sum_const, nsmul_eq_mul]
  have E2S : E2 G (K ∪ I) = K.card * (K.card - 1) + 2 * E := by
    show ∑ u ∈ K ∪ I, dg G (K ∪ I) u = _; rw [Finset.sum_union hd, dK, ← hEr]; ring
  -- the second projection
  have Hb : Fq G (K ∪ I) c (QJ (K ∪ I)) = SplitArith.Fb K.card I.card E c := by
    rw [QJ_F _ (hKne.mono KS), E2S, cS]; rfl
  -- c ≤ 1
  rcases (show m = 1 ∨ 2 ≤ m by omega) with hm1 | m2
  · obtain ⟨v, hv⟩ := hKne
    have mr : (m : ℝ) = 1 := by exact_mod_cast hm1
    refine ⟨{v}, by simpa using Or.inl hv, by simp, QJ (K ∪ I), QJ_prj _, ?_⟩
    rw [Hb, cS, mr, Finset.card_singleton]; unfold SplitArith.Fb
    have x1 : (I.card : ℝ) ≤ E := by exact_mod_cast EI
    have q0 : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
    have x2 : 0 ≤ ((K.card : ℝ) - 1) * (K.card - 2) := by
      rcases (show K.card = 1 ∨ 2 ≤ K.card by omega) with h | h
      · rw [h]; norm_num
      · have : (2 : ℝ) ≤ K.card := by exact_mod_cast h
        exact mul_nonneg (by linarith) (by linarith)
    have x3 : c * (K.card + I.card - 1) ≤ 1 * (K.card + I.card - 1) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    push_cast; nlinarith
  -- the first projection
  let T := I.filter fun i => c < dg G (K ∪ I) i
  have TI : T ⊆ I := Finset.filter_subset _ _
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ∑ i ∈ T, (dg G (K ∪ I) i - c) := ⟨_, rfl⟩
  have σ0 : 0 ≤ σ := by rw [hσ]; exact Finset.sum_nonneg fun i hi => by have := (Finset.mem_filter.1 hi).2; linarith
  have Ha : Prj (K ∪ I) (QJ K + QD T) ∧ Fq G (K ∪ I) c (QJ K + QD T) = SplitArith.Fa K.card E c σ := by
    have dKT : Disjoint K T := Finset.disjoint_of_subset_right TI hd
    refine ⟨((QJ_prj K).mono KS).add (T := T) ((QD_prj T).mono (TI.trans IS)) ((QJ_prj K).mul_disj (QD_prj T) dKT), ?_⟩
    rw [Fq_add, QJ_F' KS hKne, QD_F (TI.trans IS), ← hσ, dK, E2K]; unfold SplitArith.Fa
    field_simp; ring
  have s0 : 0 ≤ σ - (E - c * I.card) := by
    have : (E : ℝ) - c * I.card = ∑ i ∈ I, (dg G (K ∪ I) i - c) := by rw [Finset.sum_sub_distrib, ← hEr]; simp; ring
    rw [this, hσ, ← Finset.sum_filter_add_sum_filter_not I fun i => c < dg G (K ∪ I) i]
    have : ∑ i ∈ I.filter (fun i => ¬ c < dg G (K ∪ I) i), (dg G (K ∪ I) i - c) ≤ 0 := Finset.sum_nonpos fun i hi => by
      have := (Finset.mem_filter.1 hi).2; push Not at this; linarith
    linarith
  -- case I: a vertex of K without neighbour in I
  by_cases hcase : ∃ v ∈ K, ∀ i ∈ I, ¬ G.Adj v i
  · obtain ⟨v, hv, hvI⟩ := hcase
    have hvn : v ∉ I := Finset.disjoint_left.1 hd hv
    refine ⟨insert v I, Finset.insert_subset (KS hv) IS, ?_, _, Ha.1, ?_⟩
    · rw [Finset.coe_insert]; intro x hx y hy hxy h
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact hxy rfl
      · exact hvI y hy h
      · exact hvI x hx h.symm
      · exact hI hx hy hxy h
    · rw [Ha.2, cS, Finset.card_insert_of_notMem hvn, E2S]
      have := SplitArith.caseI (k := K.card) (q := I.card) (E := E) (s := σ - (E - c * I.card)) k1 m1 hm hm' σ0 s0 (by ring) E1
      push_cast; linarith
  push Not at hcase
  have kE : K.card ≤ E := by
    have : (K.card : ℝ) ≤ E := by
      rw [← swap]
      have := Finset.card_nsmul_le_sum K (fun u => dg G I u) 1 fun u hu => by
        obtain ⟨i, hi, h⟩ := hcase u hu
        rw [dg_card]; exact_mod_cast Finset.card_pos.2 ⟨i, by simp [hi, h]⟩
      simpa using this
    exact_mod_cast this
  -- it suffices to find a projection
  suffices h : ∃ Q, Prj (K ∪ I) Q ∧ (K.card : ℝ) + (1 - 1 / m) * (K.card * (K.card - 1) + 2 * E - c * (K.card + I.card)) ≤ Fq G (K ∪ I) c Q by
    obtain ⟨Q, hQ, h⟩ := h
    refine ⟨I, IS, hI, Q, hQ, ?_⟩
    rw [cS, E2S]; linarith
  have δr : ∀ i ∈ I, dg G (K ∪ I) i ≤ K.card - 1 := fun i hi => by
    rw [dI i hi]; have := δ2 i hi
    have : (δ i : ℝ) + 1 ≤ K.card := by exact_mod_cast (by omega : δ i + 1 ≤ K.card)
    linarith
  have hσ0 : (K.card : ℝ) - 1 < c → σ = 0 := fun h => by
    rw [hσ]; refine Finset.sum_eq_zero fun i hi => ?_
    have := (Finset.mem_filter.1 hi).2; have := δr i (TI hi); linarith
  -- the case k = m = 2
  by_cases h2 : K.card = 2 ∧ m = 2
  · obtain ⟨hk2, hm2⟩ := h2
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 hk2
    obtain ⟨a, ha, hua⟩ := hcase u (by simp)
    obtain ⟨b, hb, hvb⟩ := hcase v (by simp)
    have da : ∀ i ∈ I, δ i = 1 := fun i hi => le_antisymm (by have := δ2 i hi; rw [hk2] at this; exact this) (δ1 i hi)
    have hab : a ≠ b := by
      rintro rfl
      have := da a ha
      have h2 : ({u, v} : Finset V).filter (G.Adj a) = {u, v} := by
        ext x; simp only [mem_filter, mem_insert, mem_singleton, and_iff_left_iff_imp]; rintro (rfl | rfl)
        · exact hua.symm
        · exact hvb.symm
      simp only [δ] at this; rw [h2, hk2] at this; omega
    have uI : u ∉ I := Finset.disjoint_left.1 hd (by simp)
    have vI : v ∉ I := Finset.disjoint_left.1 hd (by simp)
    have na : a ≠ u := fun h => uI (h ▸ ha)
    have na' : a ≠ v := fun h => vI (h ▸ ha)
    have nb : b ≠ u := fun h => uI (h ▸ hb)
    have nb' : b ≠ v := fun h => vI (h ▸ hb)
    have P1 : Prj {u, a} (QW u {a}) := QP_prj (by simp) (by simp) na.symm
    have P2 : Prj {v, b} (QW v {b}) := QP_prj (by simp) (by simp) nb'.symm
    have uS : u ∈ ({u, v} : Finset V) ∪ I := by simp
    have vS : v ∈ ({u, v} : Finset V) ∪ I := by simp
    refine ⟨QW u {a} + QW v {b}, (QP_prj uS (IS ha) na.symm).add (T := {v, b}) (QP_prj vS (IS hb) nb'.symm) (P1.mul_disj P2 ?_), ?_⟩
    · rw [Finset.disjoint_left]; intro x hx hx'
      simp only [mem_insert, mem_singleton] at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with h | h
      · exact huv h
      · exact nb h.symm
      · exact na' h
      · exact hab h
    · rw [Fq_add, QP_F uS (IS ha) na.symm, QP_F vS (IS hb) nb'.symm, if_pos hua, if_pos hvb, dI a ha, dI b hb, da a ha, da b hb]
      rw [Finset.sum_pair huv, hk2] at dK
      have Eq : (E : ℝ) = I.card := by rw [hE, Finset.sum_congr rfl da]; simp
      have q2 : (2 : ℝ) ≤ I.card := by rw [← Eq]; rw [hk2] at kE; exact_mod_cast kE
      have c1 : 1 < c := by rw [hm2] at hm; push_cast at hm; linarith
      rw [hk2, hm2]; push_cast at dK ⊢
      rw [Eq] at dK ⊢
      nlinarith [mul_nonneg (show 0 ≤ c - 1 by linarith) (show (0 : ℝ) ≤ I.card - 2 by linarith)]
  -- three small graphs
  have small : I.card = 2 → ∃ i j, i ≠ j ∧ I = {i, j} ∧ E = δ i + δ j ∧ δ j ≤ δ i := by
    intro h
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 h
    rw [Finset.sum_pair hij] at hE
    rcases le_total (δ j) (δ i) with h | h
    · exact ⟨i, j, hij, rfl, hE, h⟩
    · exact ⟨j, i, hij.symm, Finset.pair_comm i j, by omega, h⟩
  have FT : ∀ i ∈ I, Fq G (K ∪ I) c (QJ (insert i K)) = (1 - 1 / ((K.card : ℝ) + 1)) * (K.card * (K.card - 1) + E + δ i) + (K.card * (K.card - 1) + 2 * δ i) / (K.card + 1) - c * K.card := by
    intro i hi
    have iK : i ∉ K := Finset.disjoint_right.1 hd hi
    rw [QJ_F' (Finset.insert_subset (IS hi) KS) (by simp), Finset.card_insert_of_notMem iK, Finset.sum_insert iK, dK, dI i hi]
    have : E2 G (insert i K) = K.card * (K.card - 1) + 2 * δ i := by
      have e : insert i K = K ∪ {i} := by ext x; simp [or_comm]
      have di : Disjoint K {i} := by simpa using iK
      show ∑ u ∈ insert i K, dg G (insert i K) u = _
      rw [Finset.sum_insert iK, e]
      have a1 : dg G (K ∪ {i}) i = δ i := by rw [dg_union di, dg_card, dg_zero (S := {i}) (fun v hv => by rw [Finset.mem_singleton.1 hv]; exact G.irrefl), add_zero]
      have a2 : ∑ u ∈ K, dg G (K ∪ {i}) u = E2 G K + δ i := by
        rw [Finset.sum_congr rfl fun u _ => dg_union di u, Finset.sum_add_distrib]; congr 1
        have : ∀ u ∈ K, dg G {i} u = if G.Adj i u then 1 else 0 := fun u _ => by unfold dg; rw [Finset.sum_singleton]; simp only [G.adj_comm u i]
        rw [Finset.sum_congr rfl this]; simp [δ]
      rw [a1, a2, E2K]; ring
    rw [this]; push_cast; ring
  by_cases h3 : m = 3 ∧ K.card = 3 ∧ I.card = 2 ∧ (E = 3 ∨ E = 4)
  · obtain ⟨hm3, hk3, hq, hE3⟩ := h3
    obtain ⟨i, j, hij, hIe, hEe, hle⟩ := small hq
    have hi : i ∈ I := by rw [hIe]; simp
    have hj : j ∈ I := by rw [hIe]; simp
    have b1 := δ2 i hi
    have b2 := δ1 j hj
    rw [hk3] at b1
    have c2 : 2 < c := by rw [hm3] at hm; push_cast at hm; linarith
    rcases hE3 with h | h
    · have di : δ i = 2 := by omega
      refine ⟨QJ (insert i K), (QJ_prj _).mono (Finset.insert_subset (IS hi) KS), ?_⟩
      rw [FT i hi, hk3, hq, hm3, h, di]; push_cast; linarith
    · have di : δ i = 2 := by omega
      have dj : δ j = 2 := by omega
      have PJ := QJ_prj (K ∪ I)
      have PD : Prj (K ∪ I) (QW i {j}) := QP_prj (IS hi) (IS hj) hij
      refine ⟨QJ (K ∪ I) - QW i {j}, PJ.sub PD ?_, ?_⟩
      · ext u v
        rw [Matrix.mul_apply]
        by_cases hu : u ∈ K ∪ I
        · have : ∀ w, QJ (K ∪ I) u w * QW i {j} w v = (if u = w then QW i {j} w v else 0) - 1 / ((K ∪ I).card : ℝ) * QW i {j} v w := by
            intro w
            by_cases hw : w ∈ K ∪ I
            · rw [show QJ (K ∪ I) u w = (if u = w then 1 else 0) - 1 / ((K ∪ I).card : ℝ) by simp only [QJ, Matrix.of_apply]; rw [if_pos ⟨hu, hw⟩], PD.symm v w]
              split_ifs <;> ring
            · have : u ≠ w := fun h => hw (h ▸ hu)
              rw [PD.supp w v hw, PD.supp' v w hw, if_neg this]; ring
          rw [Finset.sum_congr rfl fun w _ => this w, Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos (mem_univ _), ← Finset.mul_sum, QW_row i {j} (by simpa using hij)]; ring
        · rw [PD.supp u v hu]; exact Finset.sum_eq_zero fun w _ => by rw [PJ.supp u w hu, zero_mul]
      · rw [Fq_sub, Hb, QP_F (IS hi) (IS hj) hij, dI i hi, dI j hj, di, dj, if_neg (hI hi hj hij), hk3, hq, hm3, h]
        unfold SplitArith.Fb; push_cast; linarith
  by_cases h4 : m = 4 ∧ K.card = 4 ∧ I.card = 2 ∧ E = 5
  · obtain ⟨hm4, hk4, hq, h⟩ := h4
    obtain ⟨i, j, hij, hIe, hEe, hle⟩ := small hq
    have hi : i ∈ I := by rw [hIe]; simp
    have b1 := δ2 i hi
    rw [hk4] at b1
    have c2 : 3 < c := by rw [hm4] at hm; push_cast at hm; linarith
    have di : δ i = 3 := by omega
    refine ⟨QJ (insert i K), (QJ_prj _).mono (Finset.insert_subset (IS hi) KS), ?_⟩
    rw [FT i hi, hk4, hq, hm4, h, di]; push_cast; linarith
  rcases SplitArith.caseII (k := K.card) (q := I.card) (E := E) (s := σ - (E - c * I.card)) k1 m2 hm hm' σ0 s0 (by ring) E1 kE hσ0 h2 h3 h4 with h | h
  · exact ⟨_, Ha.1, by rw [Ha.2]; exact h⟩
  · exact ⟨_, QJ_prj _, by rw [Hb]; exact h⟩
end
end LapEnergy
#print axioms LapEnergy.Wset_of_split
