/- The induction for labelled graphs in which every component has at most one cycle. -/
import CycGraph
import BdInd

open Matrix Finset

universe u

namespace LapEnergy

/-- `diag(k - c) - A(G)`: a labelled graph; for `k = deg` this is `L(G) - c I` -/
noncomputable def dm {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ) (c : ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v => (if u = v then (k u : ℝ) - c else 0) - if G.Adj u v then 1 else 0

section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma dm_herm (k : V → ℕ) (c : ℝ) : (dm G k c).IsHermitian := by
  ext u v; simp only [dm, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, G.adj_comm v u]
  by_cases h : u = v
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

lemma dm_deg (c : ℝ) : dm G (fun v => G.degree v) c = lapS G c := by ext u v; rw [lapS_apply]; rfl

lemma dm_restrict {A : Type*} [Fintype A] [DecidableEq A] (k : V → ℕ) (c : ℝ) (f : A → V) (hf : Function.Injective f) :
    (dm G k c).submatrix f f = dm (G.comap f) (fun a => k (f a)) c := by
  ext a b; simp only [dm, Matrix.submatrix_apply, Matrix.of_apply, hf.eq_iff, SimpleGraph.comap_adj]

/-- an independent set `J` outside `S` without edges to `S` -/
lemma indepNum_add (S J : Finset V) (hJ : G.IsIndepSet (J : Set V)) (hd : Disjoint J S) (hJS : ∀ x ∈ J, ∀ y ∈ S, ¬ G.Adj x y) :
    (G.comap (Subtype.val : {v // v ∈ S} → V)).indepNum + J.card ≤ G.indepNum := by
  obtain ⟨I, hI⟩ := (G.comap (Subtype.val : {v // v ∈ S} → V)).exists_isNIndepSet_indepNum
  have d2 : Disjoint (I.map (Function.Embedding.subtype _)) J := by
    rw [Finset.disjoint_left]; intro x hx hxJ
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
    exact Finset.disjoint_left.1 hd hxJ y.2
  rw [← hI.card_eq, ← Finset.card_map (Function.Embedding.subtype _), ← Finset.card_union_of_disjoint d2]
  refine SimpleGraph.IsIndepSet.card_le_indepNum ?_
  intro x hx y hy hxy hadj
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · obtain ⟨x', hx', rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.1 hy
    exact hI.isIndepSet (Finset.mem_coe.2 hx') (Finset.mem_coe.2 hy') (fun h => hxy (by rw [h])) hadj
  · obtain ⟨x', -, rfl⟩ := Finset.mem_map.1 hx
    exact hJS y hy _ x'.2 hadj.symm
  · obtain ⟨y', -, rfl⟩ := Finset.mem_map.1 hy
    exact hJS x hx _ y'.2 hadj
  · exact hJ hx hy hxy hadj
end

/-- an embedded 5-cycle that is an induced subgraph -/
def IsC5 {V : Type*} (G : SimpleGraph V) (f : Fin 5 → V) : Prop := Function.Injective f ∧ ∀ i j : Fin 5, G.Adj (f i) (f j) ↔ Cyc.con 5 true i j = true

set_option maxHeartbeats 1000000 in
/-- **The inequality for labelled graphs.** Labels `k v ≥ deg v`, at most one cycle in each component, `0 ≤ c ≤ 2`, `-1 ≤ s ≤ 0`, `D ≥ s (2 - 2c)`; if there is a
5-cycle with all labels 2, then the inequality is assumed for it. -/
theorem oneCycle_ind {D s c : ℝ} (D0 : 0 ≤ D) (D2 : D ≤ 2) (s1 : -1 ≤ s) (s0 : s ≤ 0) (c0 : 0 ≤ c) (c2 : c ≤ 2) (hD : s * (2 - 2 * c) ≤ D) (n : ℕ) :
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ), Fintype.card V = n → (∀ v, G.degree v ≤ k v) → OneCycle G →
      (∀ f : Fin 5 → V, IsC5 G f → (∀ i, k (f i) = 2) → (2 - D) * 3 + s * (5 * (2 - c)) ≤ tn (Cyc.X 5 true fun _ => 2 - c)) →
      (2 - D) * ((Fintype.card V : ℝ) - G.indepNum) + s * ∑ v, ((k v : ℝ) - c) ≤ tn (dm G k c) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ G _ k hn hk hG h5
  rcases isEmpty_or_nonempty V with hV | hV
  · have : (Fintype.card V : ℝ) = 0 := by simp
    rw [this]; simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]
    have := mul_nonneg (show 0 ≤ 2 - D by linarith) (Nat.cast_nonneg (α := ℝ) G.indepNum)
    linarith [tn_nonneg (dm G k c)]
  -- removing the range of an injection `f : Fin r → V`, together with an independent set `J`
  have peel : ∀ (r : ℕ) (f : Fin r → V) (hf : Function.Injective f) (J : Finset V), 0 < r → G.IsIndepSet (J : Set V) → (∀ x ∈ J, ∃ i, f i = x) →
      (∀ x ∈ J, ∀ y, (∀ i, f i ≠ y) → ¬ G.Adj x y) →
      (2 - D) * ((r : ℝ) - J.card) + s * ∑ i, ((k (f i) : ℝ) - c) ≤ tn ((dm G k c).submatrix f f) →
      (2 - D) * ((Fintype.card V : ℝ) - G.indepNum) + s * ∑ v, ((k v : ℝ) - c) ≤ tn (dm G k c) := by
    intro r f hf J r0 hJ hJf hJS hb
    let S : Finset V := (univ.map ⟨f, hf⟩)ᶜ
    have mS : ∀ y, y ∈ S ↔ ∀ i, f i ≠ y := by intro y; simp [S]
    have cS : S.card + r = Fintype.card V := by
      have : (univ.map ⟨f, hf⟩ : Finset V).card = r := by simp
      have h := Finset.card_compl_add_card (univ.map ⟨f, hf⟩ : Finset V)
      rw [this] at h; exact h
    have I := ih _ (by rw [← hn, ← cS]; omega) {v // v ∈ S} (G.comap Subtype.val) (fun v => k v) (Fintype.card_coe S)
      (fun v => (Bdg.comap_deg_le G S v).trans (hk v)) (hG.comap _ Subtype.val_injective)
      (fun g hg => h5 (fun i => (g i : V)) ⟨Subtype.val_injective.comp hg.1, hg.2⟩)
    have P := tn_pinch (dm_herm (G := G) k c) f (Subtype.val : {v // v ∈ S} → V) hf Subtype.val_injective (fun i j => (mS _).1 j.2 i)
    rw [dm_restrict k c (Subtype.val : {v // v ∈ S} → V) Subtype.val_injective] at P
    have A := indepNum_add S J hJ (Finset.disjoint_left.2 fun x hx hxS => by obtain ⟨i, hi⟩ := hJf x hx; exact (mS x).1 hxS i hi)
      (fun x hx y hy => hJS x hx y ((mS y).1 hy))
    have A : ((G.comap (Subtype.val : {v // v ∈ S} → V)).indepNum : ℝ) + J.card ≤ G.indepNum := by exact_mod_cast A
    have sm : ∑ v, ((k v : ℝ) - c) = ∑ i, ((k (f i) : ℝ) - c) + ∑ v : {v // v ∈ S}, ((k v : ℝ) - c) := by
      rw [← Finset.sum_compl_add_sum (univ.map ⟨f, hf⟩) (fun v => (k v : ℝ) - c), Finset.sum_map, add_comm]
      congr 1
      exact (Finset.sum_coe_sort S fun v => (k v : ℝ) - c).symm
    have cS' : (S.card : ℝ) + r = Fintype.card V := by exact_mod_cast cS
    rw [Fintype.card_coe] at I
    rw [sm, ← cS']
    have := mul_le_mul_of_nonneg_left A (show 0 ≤ 2 - D by linarith)
    linarith
  -- an isolated vertex
  by_cases h0 : ∃ x, G.degree x = 0
  · obtain ⟨x, hx⟩ := h0
    have iso : ∀ y, ¬ G.Adj x y := fun y hy => by
      have := (G.degree_pos_iff_exists_adj x).2 ⟨y, hy⟩; omega
    refine peel 1 (fun _ => x) (fun _ _ _ => Subsingleton.elim _ _) {x} one_pos (by simp) (by simp) (fun y hy z _ => by rw [Finset.mem_singleton.1 hy]; exact iso z) ?_
    have := abs_trace_le ((dm_herm (G := G) k c).submatrix (fun _ : Fin 1 => x))
    refine le_trans ?_ this
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply, dm, Matrix.of_apply, if_true, SimpleGraph.irrefl, if_false, sub_zero, Finset.univ_unique, Finset.sum_singleton,
      Finset.card_singleton, Nat.cast_one, sub_self, mul_zero, zero_add]
    have a := neg_abs_le ((k x : ℝ) - c)
    have b := le_abs_self ((k x : ℝ) - c)
    nlinarith [abs_nonneg ((k x : ℝ) - c)]
  push Not at h0
  -- a vertex of degree 1
  by_cases h1 : ∃ x, G.degree x = 1
  · obtain ⟨x, hx⟩ := h1
    obtain ⟨y, hy, huniq⟩ := G.degree_eq_one_iff_existsUnique_adj.1 hx
    have hf : Function.Injective ![x, y] := by
      have : ∀ i j : Fin 2, ![x, y] i = ![x, y] j → i = j := by
        exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ => rfl, fun h => absurd h hy.ne⟩, Fin.forall_fin_two.2 ⟨fun h => absurd h.symm hy.ne, fun _ => rfl⟩⟩
      exact fun i j h => this i j h
    refine peel 2 ![x, y] hf {x} two_pos (by simp) (fun z hz => ⟨0, by rw [Finset.mem_singleton.1 hz]; rfl⟩) (fun w hw z hz hadj => ?_) ?_
    · rw [Finset.mem_singleton.1 hw] at hadj
      exact hz 1 (huniq z hadj).symm
    · have hσ : ∀ v : Fin 2, Equiv.swap (0 : Fin 2) 1 v ≠ v → ((dm G k c).submatrix ![x, y] ![x, y]) v (Equiv.swap (0 : Fin 2) 1 v) = -1 := by
        rw [Fin.forall_fin_two, Equiv.swap_apply_left, Equiv.swap_apply_right]
        simp only [dm, Matrix.submatrix_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨fun _ => by rw [if_neg hy.ne, if_pos hy]; norm_num, fun _ => by rw [if_neg hy.ne', if_pos hy.symm]; norm_num⟩
      have := tn_match ((dm_herm (G := G) k c).submatrix ![x, y]) (Equiv.swap (0 : Fin 2) 1) (fun v => Equiv.swap_apply_self _ _ _) hσ
      have e : ∑ v : Fin 2, (if Equiv.swap (0 : Fin 2) 1 v = v then ((dm G k c).submatrix ![x, y] ![x, y]) v v else 1) = 2 := by
        rw [Fin.sum_univ_two, Equiv.swap_apply_left, Equiv.swap_apply_right, if_neg (by decide), if_neg (by decide)]; norm_num
      rw [e] at this
      refine le_trans ?_ this
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finset.card_singleton]
      have kx : (1 : ℝ) ≤ k x := by have := hk x; exact_mod_cast (by omega : 1 ≤ k x)
      have ky : (1 : ℝ) ≤ k y := by
        have := hk y; have := h0 y; exact_mod_cast (by omega : 1 ≤ k y)
      have := mul_le_mul_of_nonpos_left (show (2 - 2 * c : ℝ) ≤ (k x - c) + (k y - c) by linarith) s0
      push_cast; linarith
  push Not at h1
  -- a cycle
  obtain ⟨m, m3, f, hf, hadj, hcl⟩ := hG.exists_cycle fun v => by have := h0 v; have := h1 v; omega
  have k2 : ∀ i, 2 ≤ k (f i) := fun i => by have := hk (f i); have := h0 (f i); have := h1 (f i); omega
  let κ : ℕ → ℕ := fun i => if h : i < m then k (f ⟨i, h⟩) else 2
  have hκ : ∀ i : Fin m, κ i = k (f i) := fun i => by simp [κ]
  have hX : (dm G k c).submatrix f f = Cyc.X m true fun i => (κ i : ℝ) - c := by
    ext i j
    simp only [dm, Cyc.X, Matrix.submatrix_apply, Matrix.of_apply, hf.eq_iff, hκ, hadj]
  let J : Finset V := univ.image fun i : Fin (m / 2) => f ⟨2 * i, by have := i.2; omega⟩
  have cJ : J.card = m / 2 := by
    rw [Finset.card_image_of_injective _ (fun i j h => by have := congrArg Fin.val (hf h); simp at this; exact Fin.ext this)]; simp
  refine peel m f hf J (by omega) ?_ ?_ ?_ ?_
  · intro x hx y hy hxy h
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    rw [hadj, Cyc.con_iff] at h
    have := i.2; have := j.2
    simp only [true_and] at h
    omega
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨_, rfl⟩
  · intro x hx y hy h
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, hj⟩ := hcl _ _ h
    exact hy j hj.symm
  · rw [hX, cJ]
    have hm2 : (m : ℝ) - ((m / 2 : ℕ) : ℝ) = (((m + 1) / 2 : ℕ) : ℝ) := by
      rw [sub_eq_iff_eq_add]; exact_mod_cast (by omega : m = (m + 1) / 2 + m / 2)
    rw [hm2]
    by_cases hC : m = 5 ∧ ∀ i, k (f i) = 2
    · obtain ⟨rfl, hC⟩ := hC
      have := h5 f ⟨hf, hadj⟩ hC
      rw [Cyc.X_congr (p' := fun _ => 2 - c) fun i hi => by rw [show κ i = 2 by simp [κ, hi, hC]]; push_cast; ring]
      refine le_trans (le_of_eq ?_) this
      rw [Finset.sum_congr rfl fun i _ => by rw [hC i]]; simp; left; ring
    · have T := Cyc.tn_cycle m3 κ (fun i hi => by rw [show κ i = k (f ⟨i, hi⟩) by simp [κ, hi]]; exact k2 _) c0 c2 (fun h => by
        subst h
        by_contra hh; push Not at hh
        exact hC ⟨rfl, fun i => by rw [← hκ]; exact hh i i.2⟩)
      refine le_trans ?_ T
      have p0 : 0 ≤ ∑ i, ((k (f i) : ℝ) - c) := Finset.sum_nonneg fun i _ => by
        have : (2 : ℝ) ≤ k (f i) := by exact_mod_cast k2 i
        linarith
      have := mul_nonneg D0 (Nat.cast_nonneg (α := ℝ) ((m + 1) / 2))
      have := mul_nonpos_of_nonpos_of_nonneg s0 p0
      linarith
end LapEnergy
#print axioms LapEnergy.oneCycle_ind
