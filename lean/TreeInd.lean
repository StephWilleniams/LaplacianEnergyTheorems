/- Forests with labels: a lower bound for `‖diag(k - 2) - A‖₁ - 2 τ` that grows linearly with the number of vertices. -/
import CycInd

open Matrix Finset

universe u

namespace LapEnergy

noncomputable def kap : ℝ := √5 - 2
lemma kap_l : 0.236 < kap := by unfold kap; have := Real.lt_sqrt_of_sq_lt (show (2.236 : ℝ) ^ 2 < 5 by norm_num); linarith
lemma kap_u : kap < 0.2361 := by unfold kap; have := (Real.sqrt_lt' (show (0 : ℝ) < 2.2361 by norm_num)).2 (show (5 : ℝ) < 2.2361 ^ 2 by norm_num); linarith

section blocks
/-- two adjacent vertices with different labels -/
lemma tn_pair {X : Matrix (Fin 2) (Fin 2) ℝ} (hX : X.IsHermitian) (h01 : X 0 1 = -1) (h : 1 ≤ (X 0 0 - X 1 1) ^ 2) : √5 ≤ tn X := by
  set R := √((X 0 0 - X 1 1) ^ 2 + 4) with hR
  have R2 : R ^ 2 = (X 0 0 - X 1 1) ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have R0 : 0 < R := Real.sqrt_pos.2 (by positivity)
  have h10 : X 1 0 = -1 := by rw [← h01]; exact (hX.apply 0 1).symm ▸ (by simp [hX.apply])
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![X 0 0 - X 1 1, -2; -2, X 1 1 - X 0 0]
  have hS : S.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have h2 : S * S = (R ^ 2) • 1 := by
    rw [R2]; ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have T := tn_refl hX hS R0 h2
  have e : (X * S).trace = R ^ 2 := by
    rw [R2]; simp [S, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, h01, h10]; ring
  rw [e, pow_two] at T
  have := le_of_mul_le_mul_left T R0
  refine le_trans ?_ this
  exact Real.sqrt_le_sqrt (by linarith)

/-- two adjacent vertices -/
lemma tn_pair' {X : Matrix (Fin 2) (Fin 2) ℝ} (hX : X.IsHermitian) (h01 : X 0 1 = -1) : 2 ≤ tn X := by
  have h10 : X 1 0 = -1 := by have := hX.apply 0 1; simp at this; rw [this, h01]
  have := tn_match hX (Equiv.swap (0 : Fin 2) 1) (fun v => Equiv.swap_apply_self _ _ _) (Fin.forall_fin_two.2 ⟨fun _ => by rw [Equiv.swap_apply_left]; exact h01, fun _ => by rw [Equiv.swap_apply_right]; exact h10⟩)
  rw [Fin.sum_univ_two, Equiv.swap_apply_left, Equiv.swap_apply_right, if_neg (by decide), if_neg (by decide)] at this
  linarith

lemma tn_P3 : 2.8 ≤ tn (Cyc.X 3 false fun _ => 0) := by
  let S : Matrix (Fin 3) (Fin 3) ℝ := !![16, -15, -12; -15, 0, -20; -12, -20, 9]
  have hS : S.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have h2 : S * S = ((25 : ℝ) ^ 2) • 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
  have T := tn_refl (Cyc.X_herm 3 false fun _ => 0) hS (by norm_num) h2
  have e : (Cyc.X 3 false (fun _ => 0) * S).trace = 70 := by simp [S, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ, Cyc.X, Cyc.con]; norm_num
  rw [e] at T; linarith

lemma tn_P4 : 4.4 ≤ tn (Cyc.X 4 false fun _ => 0) := by
  let S : Matrix (Fin 4) (Fin 4) ℝ := !![1, -8, 0, 4; -8, -1, -4, 0; 0, -4, 1, -8; 4, 0, -8, -1]
  have hS : S.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have h2 : S * S = ((9 : ℝ) ^ 2) • 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
  have T := tn_refl (Cyc.X_herm 4 false fun _ => 0) hS (by norm_num) h2
  have e : (Cyc.X 4 false (fun _ => 0) * S).trace = 40 := by simp [S, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ, Cyc.X, Cyc.con]; norm_num
  rw [e] at T; linarith
end blocks

section
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ)

/-- weight of a vertex: `κ` for the label 1, `-κ/10` for the label 2 -/
noncomputable def wa (x : V) : ℝ := if k x = 1 then kap else if k x = 2 then -(kap / 10) else 0
/-- weight of an edge: `2κ/10` for the labels 2, 2 and `-κ/10` if exactly one label is 2 -/
noncomputable def wh (x y : V) : ℝ := if k x = 2 ∧ k y = 2 then 2 * (kap / 10) else if k x = 2 ∨ k y = 2 then -(kap / 10) else 0
/-- weight of a vertex and its edges to `S` -/
noncomputable def wtt (S : Finset V) (x : V) : ℝ := wa k x + ∑ v ∈ S, if G.Adj x v then wh k x v else 0
/-- total weight -/
noncomputable def WT (S : Finset V) : ℝ := ∑ x ∈ S, (wa k x + (∑ v ∈ S, if G.Adj x v then wh k x v else 0) / 2)

variable {G k}

lemma wh_symm (x y : V) : wh k x y = wh k y x := by unfold wh; simp only [and_comm, or_comm]

lemma WT_erase {S : Finset V} {x : V} (hx : x ∈ S) : WT G k S = WT G k (S.erase x) + wtt G k (S.erase x) x := by
  have e : ∀ f : V → ℝ, ∑ v ∈ S, f v = f x + ∑ v ∈ S.erase x, f v := fun f => (Finset.add_sum_erase _ f hx).symm
  unfold WT wtt
  rw [e, e fun v => if G.Adj x v then wh k x v else 0, if_neg G.irrefl]
  have e2 : ∑ u ∈ S.erase x, (wa k u + (∑ v ∈ S, if G.Adj u v then wh k u v else 0) / 2)
      = ∑ u ∈ S.erase x, (wa k u + ((if G.Adj u x then wh k u x else 0) + ∑ v ∈ S.erase x, if G.Adj u v then wh k u v else 0) / 2) :=
    Finset.sum_congr rfl fun u _ => by rw [e fun v => if G.Adj u v then wh k u v else 0]
  rw [e2]
  have : ∑ u ∈ S.erase x, (wa k u + ((if G.Adj u x then wh k u x else 0) + ∑ v ∈ S.erase x, if G.Adj u v then wh k u v else 0) / 2)
      = ∑ u ∈ S.erase x, (wa k u + (∑ v ∈ S.erase x, if G.Adj u v then wh k u v else 0) / 2) + (∑ u ∈ S.erase x, if G.Adj x u then wh k x u else 0) / 2 := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [wh_symm u x]; simp only [G.adj_comm u x]; ring
  rw [this]; ring

/-- the matrix on `S` -/
noncomputable def MS (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ) (S : Finset V) : Matrix {v // v ∈ S} {v // v ∈ S} ℝ := (dm G k 2).submatrix Subtype.val Subtype.val

lemma MS_cut {S : Finset V} {r : ℕ} (f : Fin r → V) (hf : Function.Injective f) (hS : ∀ i, f i ∈ S) :
    tn ((dm G k 2).submatrix f f) + tn (MS G k (S.filter fun v => ∀ i, f i ≠ v)) ≤ tn (MS G k S) := by
  have := tn_pinch ((dm_herm (G := G) k 2).submatrix (Subtype.val : {v // v ∈ S} → V)) (fun i : Fin r => (⟨f i, hS i⟩ : {v // v ∈ S}))
    (fun v : {v // v ∈ S.filter fun v => ∀ i, f i ≠ v} => (⟨v, (Finset.mem_filter.1 v.2).1⟩ : {v // v ∈ S}))
    (fun i j h => hf (congrArg Subtype.val h)) (fun u v h => by have h := congrArg (fun z : {v // v ∈ S} => (z : V)) h; exact Subtype.ext h) (fun i v h => (Finset.mem_filter.1 v.2).2 i (congrArg Subtype.val h))
  exact this

lemma cut1 {S : Finset V} {x : V} (hx : x ∈ S) : |(k x : ℝ) - 2| + tn (MS G k (S.erase x)) ≤ tn (MS G k S) := by
  have h := MS_cut (G := G) (k := k) (fun _ : Fin 1 => x) (fun _ _ _ => Subsingleton.elim _ _) (fun _ => hx)
  have e : (S.filter fun v => ∀ _ : Fin 1, x ≠ v) = S.erase x := by ext v; simp [and_comm, eq_comm]
  rw [e] at h
  have := abs_trace_le ((dm_herm (G := G) k 2).submatrix (fun _ : Fin 1 => x))
  have t : ((dm G k 2).submatrix (fun _ : Fin 1 => x) (fun _ : Fin 1 => x)).trace = (k x : ℝ) - 2 := by simp [Matrix.trace, dm]
  rw [t] at this
  linarith

lemma cut2 {S : Finset V} {x y : V} (hx : x ∈ S) (hy : y ∈ S) (h : G.Adj x y) :
    (if k x = k y then 2 else 2 + kap) + tn (MS G k ((S.erase x).erase y)) ≤ tn (MS G k S) := by
  have hf : Function.Injective ![x, y] := by
    have : ∀ i j : Fin 2, ![x, y] i = ![x, y] j → i = j :=
      Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ => rfl, fun h' => absurd h' h.ne⟩, Fin.forall_fin_two.2 ⟨fun h' => absurd h'.symm h.ne, fun _ => rfl⟩⟩
    exact fun i j h => this i j h
  have c := MS_cut (G := G) (k := k) ![x, y] hf (Fin.forall_fin_two.2 ⟨hx, hy⟩)
  have e : (S.filter fun v => ∀ i : Fin 2, ![x, y] i ≠ v) = (S.erase x).erase y := by
    ext v; simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_filter, Finset.mem_erase, ne_eq, eq_comm (a := v)]; tauto
  rw [e] at c
  have hh := (dm_herm (G := G) k 2).submatrix ![x, y]
  have e01 : (dm G k 2).submatrix ![x, y] ![x, y] 0 1 = -1 := by simp [dm, h.ne, h]
  split_ifs with hk
  · linarith [tn_pair' hh e01]
  · have : √5 ≤ tn ((dm G k 2).submatrix ![x, y] ![x, y]) := tn_pair hh e01 (by
      simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, dm, Matrix.of_apply, if_true, SimpleGraph.irrefl, if_false, sub_zero]
      have : (1 : ℤ) ≤ ((k x : ℤ) - k y) ^ 2 := by have h0 : (k x : ℤ) - k y ≠ 0 := by omega
                                                   have h1 : 0 < ((k x : ℤ) - k y) ^ 2 := by positivity
                                                   omega
      have : (1 : ℝ) ≤ ((k x : ℝ) - k y) ^ 2 := by exact_mod_cast this
      refine this.trans (le_of_eq ?_); ring)
    unfold kap; linarith

/-- paths with labels 2 -/
lemma cutP {S : Finset V} {r : ℕ} {f : Fin r → V} (hf : Function.Injective f) (hS : ∀ i, f i ∈ S) (hk : ∀ i, k (f i) = 2) (ha : ∀ i j : Fin r, G.Adj (f i) (f j) ↔ Cyc.con r false i j = true) :
    tn (Cyc.X r false fun _ => 0) + tn (MS G k (S.filter fun v => ∀ i, f i ≠ v)) ≤ tn (MS G k S) := by
  have := MS_cut (G := G) (k := k) f hf hS
  have e : (dm G k 2).submatrix f f = Cyc.X r false fun _ => 0 := by
    ext i j; simp only [dm, Cyc.X, Matrix.submatrix_apply, Matrix.of_apply, hf.eq_iff, hk, ha]; norm_num
  rwa [e] at this

/-- the hypotheses on the forest `G` with labels `k`: labels at least the degrees, no edge with the labels 1, 1, and every non-empty set has a vertex with at most one
neighbour in it -/
structure LF (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ) : Prop where
  deg : ∀ v, G.degree v ≤ k v
  no11 : ∀ x y, G.Adj x y → ¬ (k x = 1 ∧ k y = 1)
  leaf : ∀ S : Finset V, S.Nonempty → ∃ x ∈ S, (S.filter (G.Adj x)).card ≤ 1

lemma wt_le (S : Finset V) {x : V} (h : k x ≠ 2) : wtt G k S x ≤ wa k x := by
  have := kap_l
  have : ∑ v ∈ S, (if G.Adj x v then wh k x v else 0) ≤ 0 := Finset.sum_nonpos fun v _ => by
    unfold wh; split_ifs with h1 h2 <;> first | linarith | exact absurd h2.1 h
  unfold wtt; linarith

/-- a vertex with label 2 that has a neighbour outside `S` has at most one neighbour in `S` -/
lemma wt_two (h : LF G k) {S : Finset V} {x y : V} (hy : k y = 2) (hxy : G.Adj y x) (hx : x ∉ S) :
    ((∀ v ∈ S, ¬ G.Adj y v) ∧ wtt G k S y = -(kap / 10)) ∨ ∃ z ∈ S, G.Adj y z ∧ (∀ v ∈ S, G.Adj y v → v = z) ∧ wtt G k S y = -(kap / 10) + wh k y z := by
  have a : wa k y = -(kap / 10) := by unfold wa; rw [hy]; simp
  by_cases hn : ∀ v ∈ S, ¬ G.Adj y v
  · left; refine ⟨hn, ?_⟩; unfold wtt; rw [Finset.sum_eq_zero fun v hv => if_neg (hn v hv), a, add_zero]
  · right; push Not at hn
    obtain ⟨z, hz, hyz⟩ := hn
    have uniq : ∀ v ∈ S, G.Adj y v → v = z := by
      intro v hv hyv; by_contra hvz
      have sub : ({x, z, v} : Finset V) ⊆ G.neighborFinset y := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [SimpleGraph.mem_neighborFinset]; rcases hw with rfl | rfl | rfl <;> assumption
      have c := Finset.card_le_card sub
      rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_three.2 ⟨x, z, v, fun h => hx (h ▸ hz), fun h => hx (h ▸ hv), Ne.symm hvz, rfl⟩] at c
      have := h.deg y; omega
    refine ⟨z, hz, hyz, uniq, ?_⟩
    unfold wtt
    rw [a, Finset.sum_eq_single z (fun v hv hvz => if_neg fun h => hvz (uniq v hv h)) (fun h => absurd hz h), if_pos hyz]

/-- adding vertices to an independent set -/
lemma add_indep {S : Finset V} {I : Finset V} {x : V} (hI : G.IsIndepSet (I : Set V)) (hIS : I ⊆ S) (hx : ∀ v ∈ S, ¬ G.Adj x v) : G.IsIndepSet ((insert x I : Finset V) : Set V) := by
  rw [Finset.coe_insert]; intro a ha b hb hab h
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact hab rfl
  · exact hx b (hIS hb) h
  · exact hx a (hIS ha) h.symm
  · exact hI ha hb hab h

set_option maxHeartbeats 1000000 in
/-- **The induction.** -/
theorem forest_ind (h : LF G k) (n : ℕ) : ∀ S : Finset V, S.card = n → ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧ 2 * ((S.card : ℝ) - I.card) + WT G k S ≤ tn (MS G k S) := by
  have kl := kap_l; have ku := kap_u
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hn
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp, by simp, by simp [WT]; exact tn_nonneg _⟩
  obtain ⟨x, hx, hleaf⟩ := h.leaf S hne
  have cx : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
  have cx' : ((S.erase x).card : ℝ) + 1 = S.card := by exact_mod_cast cx
  rcases (S.filter (G.Adj x)).eq_empty_or_nonempty with h0 | ⟨y, hy⟩
  · -- `x` is isolated in `S`
    have iso : ∀ v ∈ S, ¬ G.Adj x v := fun v hv hxv => by
      have : v ∈ S.filter (G.Adj x) := Finset.mem_filter.2 ⟨hv, hxv⟩
      rw [h0] at this; simp at this
    obtain ⟨I, hI, iI, H⟩ := ih _ (by omega) (S.erase x) rfl
    have hxI : x ∉ I := fun hh => Finset.notMem_erase x S (hI hh)
    refine ⟨insert x I, Finset.insert_subset hx (hI.trans (Finset.erase_subset _ _)), add_indep iI (hI.trans (Finset.erase_subset _ _)) iso, ?_⟩
    rw [Finset.card_insert_of_notMem hxI, WT_erase hx]
    have w : wtt G k (S.erase x) x = wa k x := by
      unfold wtt; rw [Finset.sum_eq_zero fun v hv => if_neg (iso v (Finset.mem_of_mem_erase hv)), add_zero]
    have c := cut1 (G := G) (k := k) hx
    have a : wa k x ≤ |(k x : ℝ) - 2| := by
      unfold wa; split_ifs with h1 h2
      · rw [h1]; norm_num; linarith
      · have := abs_nonneg ((k x : ℝ) - 2); linarith
      · exact abs_nonneg _
    rw [w]; push_cast; linarith
  -- the neighbour `y` of `x`
  obtain ⟨hyS, hxy⟩ := Finset.mem_filter.1 hy
  have uniq : ∀ v ∈ S, G.Adj x v → v = y := fun v hv hxv => by
    have := Finset.card_le_one.1 hleaf v (Finset.mem_filter.2 ⟨hv, hxv⟩) y hy; exact this
  have hyx : y ∈ S.erase x := Finset.mem_erase.2 ⟨hxy.ne', hyS⟩
  have wx : wtt G k (S.erase x) x = wa k x + wh k x y := by
    unfold wtt; rw [Finset.sum_eq_single y (fun v hv hvy => if_neg fun hh => hvy (uniq v (Finset.mem_of_mem_erase hv) hh)) (fun hh => absurd hyx hh), if_pos hxy]
  set S2 := (S.erase x).erase y with hS2
  have s2S : S2 ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have cy : ((S2).card : ℝ) + 1 = (S.erase x).card := by exact_mod_cast Finset.card_erase_add_one hyx
  have cy' : S2.card + 1 = (S.erase x).card := Finset.card_erase_add_one hyx
  have W2 : WT G k S = WT G k S2 + wtt G k S2 y + (wa k x + wh k x y) := by rw [WT_erase hx, WT_erase hyx, wx]
  have xS2 : x ∉ S2 := by simp [hS2]
  have yS2 : y ∉ S2 := by simp [hS2]
  have xn : ∀ v ∈ S2, ¬ G.Adj x v := fun v hv hxv => yS2 (uniq v (s2S hv) hxv ▸ hv)
  -- removing the pair `x, y`
  have pair : ∀ e : ℝ, e ≤ (if k x = k y then 2 else 2 + kap) → wtt G k S2 y + (wa k x + wh k x y) ≤ e - 2 → ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧ 2 * ((S.card : ℝ) - I.card) + WT G k S ≤ tn (MS G k S) := by
    intro e he hw
    obtain ⟨I, hI, iI, H⟩ := ih _ (by omega) S2 rfl
    refine ⟨insert x I, Finset.insert_subset hx (hI.trans s2S), add_indep iI hI xn, ?_⟩
    rw [Finset.card_insert_of_notMem fun hh => xS2 (hI hh), W2]
    have c := cut2 (G := G) (k := k) hx hyS hxy
    push_cast; linarith
  have kx1 : 1 ≤ k x := by have := h.deg x; have := (G.degree_pos_iff_exists_adj x).2 ⟨y, hxy⟩; omega
  have ky1 : 1 ≤ k y := by have := h.deg y; have := (G.degree_pos_iff_exists_adj y).2 ⟨x, hxy.symm⟩; omega
  by_cases h22 : k x = 2 ∧ k y = 2
  swap
  · -- not both labels are 2
    by_cases hky : k y = 2
    · have hkx : k x ≠ 2 := fun hh => h22 ⟨hh, hky⟩
      have wyx : wtt G k S2 y ≤ kap / 10 := by
        rcases wt_two h hky hxy.symm xS2 with ⟨-, e⟩ | ⟨z, -, -, -, e⟩
        · rw [e]; linarith
        · rw [e]; unfold wh; split_ifs <;> linarith
      have e1 : wh k x y = -(kap / 10) := by unfold wh; rw [if_neg (fun hh => hkx hh.1), if_pos (Or.inr hky)]
      refine pair (2 + kap) (by rw [if_neg (by rw [hky]; exact hkx)]) ?_
      rw [e1]; unfold wa; split_ifs <;> linarith
    · have wyx := wt_le (G := G) S2 hky
      have e1 : wh k x y ≤ 0 := by unfold wh; rw [if_neg (fun hh => hky hh.2)]; split_ifs <;> linarith
      by_cases h1 : k x = 1 ∨ k y = 1
      · have hne : k x ≠ k y := fun hh => h.no11 x y hxy (by omega)
        refine pair (2 + kap) (by rw [if_neg hne]) ?_
        have n11 := h.no11 x y hxy
        unfold wa at *
        rcases h1 with h1 | h1
        · rw [if_neg (fun hh => n11 ⟨h1, hh⟩), if_neg hky] at wyx
          rw [if_pos h1]; linarith
        · rw [if_pos h1] at wyx
          rw [if_neg (fun hh => n11 ⟨hh, h1⟩)]; split_ifs <;> linarith
      · push Not at h1
        refine pair 2 (by split_ifs <;> linarith) ?_
        unfold wa at *
        rw [if_neg h1.2, if_neg hky] at wyx
        rw [if_neg h1.1]; split_ifs <;> linarith
  -- both labels are 2
  obtain ⟨hkx, hky⟩ := h22
  have ax : wa k x + wh k x y = kap / 10 := by unfold wa wh; rw [hkx, hky]; simp; ring
  rcases wt_two h hky hxy.symm xS2 with ⟨-, e⟩ | ⟨z, hz, hyz, yn, e⟩
  · exact pair 2 (by split_ifs <;> linarith) (by rw [e, ax]; linarith)
  by_cases hkz : k z = 2
  swap
  · refine pair 2 (by split_ifs <;> linarith) ?_
    rw [e, ax]; unfold wh; rw [if_neg (fun hh => hkz hh.2), if_pos (Or.inl hky)]; linarith
  -- three vertices with label 2
  have eyz : wh k y z = 2 * (kap / 10) := by unfold wh; rw [if_pos ⟨hky, hkz⟩]
  have zS := s2S hz
  have cz : ((S2.erase z).card : ℝ) + 1 = S2.card := by exact_mod_cast Finset.card_erase_add_one hz
  have cz' : (S2.erase z).card + 1 = S2.card := Finset.card_erase_add_one hz
  set S3 := S2.erase z with hS3
  have s3S : S3 ⊆ S2 := Finset.erase_subset _ _
  have W3 : WT G k S = WT G k S3 + wtt G k S3 z + kap / 10 + kap / 10 := by rw [W2, ax, e, eyz, WT_erase hz]; ring
  have xz : ¬ G.Adj x z := xn z hz
  have zx : ¬ G.Adj z x := fun hh => xz hh.symm
  have nxz : x ≠ z := fun hh => xS2 (hh ▸ hz)
  rcases wt_two (S := S3) h hkz hyz.symm (fun hh => yS2 (s3S hh)) with ⟨zn, ez⟩ | ⟨w, hw, hzw, zn, ez⟩
  · -- a path on three vertices is a component
    obtain ⟨I, hI, iI, H⟩ := ih _ (by omega) S3 rfl
    have zS3 : z ∉ S3 := Finset.notMem_erase z S2
    have hz' : ∀ v ∈ insert z S3, ¬ G.Adj x v := fun v hv => by
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact xz
      · exact xn v (s3S hv)
    refine ⟨insert x (insert z I), Finset.insert_subset hx (Finset.insert_subset zS (hI.trans (s3S.trans s2S))), add_indep (add_indep iI hI zn) (Finset.insert_subset_insert z hI) hz', ?_⟩
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, not_or]; exact ⟨nxz, fun hh => xS2 (s3S (hI hh))⟩), Finset.card_insert_of_notMem fun hh => zS3 (hI hh)]
    have c := cutP (G := G) (k := k) (S := S) (f := ![x, y, z]) (by
        intro i j; fin_cases i <;> fin_cases j <;> simp [hxy.ne, hxy.ne', hyz.ne, hyz.ne', nxz, nxz.symm])
      (by intro i; fin_cases i <;> simp [hx, hyS, zS]) (by intro i; fin_cases i <;> simp [hkx, hky, hkz])
      (by intro i j; fin_cases i <;> fin_cases j <;> simp [Cyc.con, hxy, hxy.symm, hyz, hyz.symm, xz, zx])
    have e3 : (S.filter fun v => ∀ i : Fin 3, ![x, y, z] i ≠ v) = S3 := by
      ext v; simp only [hS3, hS2, Fin.forall_fin_succ, Finset.mem_filter, Finset.mem_erase, ne_eq, eq_comm (a := v)]; simp; tauto
    rw [e3] at c
    have := tn_P3
    rw [W3, ez]; push_cast; linarith
  -- a fourth vertex `w`
  have wS2 := s3S hw
  have cw : ((S3.erase w).card : ℝ) + 1 = S3.card := by exact_mod_cast Finset.card_erase_add_one hw
  have cw' : (S3.erase w).card + 1 = S3.card := Finset.card_erase_add_one hw
  set S4 := S3.erase w with hS4
  have s4S : S4 ⊆ S3 := Finset.erase_subset _ _
  have W4 : WT G k S = WT G k S4 + wtt G k S4 w + (-(kap / 10) + wh k z w) + kap / 10 + kap / 10 := by rw [W3, ez, WT_erase hw]
  have yw : ¬ G.Adj y w := fun hh => by
    have e := yn w wS2 hh; rw [e] at hw; exact Finset.notMem_erase z S2 hw
  have xw : ¬ G.Adj x w := xn w wS2
  have wy : ¬ G.Adj w y := fun hh => yw hh.symm
  have wx' : ¬ G.Adj w x := fun hh => xw hh.symm
  have nxw : x ≠ w := fun hh => xS2 (hh ▸ wS2)
  have nyw : y ≠ w := fun hh => yS2 (hh ▸ wS2)
  obtain ⟨I, hI, iI, H⟩ := ih _ (by omega) S4 rfl
  have zS3 : z ∉ S3 := Finset.notMem_erase z S2
  have zn' : ∀ v ∈ S4, ¬ G.Adj z v := fun v hv hh => by have := zn v (s4S hv) hh; subst this; exact Finset.notMem_erase v S3 hv
  have hz' : ∀ v ∈ insert z S4, ¬ G.Adj x v := fun v hv => by
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact xz
    · exact xn v (s3S (s4S hv))
  refine ⟨insert x (insert z I), Finset.insert_subset hx (Finset.insert_subset zS (hI.trans (s4S.trans (s3S.trans s2S)))), add_indep (add_indep iI hI zn') (Finset.insert_subset_insert z hI) hz', ?_⟩
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, not_or]; exact ⟨nxz, fun hh => xS2 (s3S (s4S (hI hh)))⟩), Finset.card_insert_of_notMem fun hh => zS3 (s4S (hI hh)), W4]
  by_cases hkw : k w = 2
  · have c := cutP (G := G) (k := k) (S := S) (f := ![x, y, z, w]) (by
        intro i j; fin_cases i <;> fin_cases j <;> simp [hxy.ne, hxy.ne', hyz.ne, hyz.ne', nxz, nxz.symm, hzw.ne, hzw.ne', nxw, nxw.symm, nyw, nyw.symm])
      (by intro i; fin_cases i <;> simp [hx, hyS, zS, s2S wS2]) (by intro i; fin_cases i <;> simp [hkx, hky, hkz, hkw])
      (by intro i j; fin_cases i <;> fin_cases j <;> simp [Cyc.con, hxy, hxy.symm, hyz, hyz.symm, xz, zx, hzw, hzw.symm, xw, wx', yw, wy])
    have e4 : (S.filter fun v => ∀ i : Fin 4, ![x, y, z, w] i ≠ v) = S4 := by
      ext v; simp only [hS4, hS3, hS2, Fin.forall_fin_succ, Finset.mem_filter, Finset.mem_erase, ne_eq, eq_comm (a := v)]; simp; tauto
    rw [e4] at c
    have := tn_P4
    have a1 : wh k z w = 2 * (kap / 10) := by unfold wh; rw [if_pos ⟨hkz, hkw⟩]
    have a2 : wtt G k S4 w ≤ kap / 10 := by
      rcases wt_two (S := S4) h hkw hzw.symm (fun hh => zS3 (s4S hh)) with ⟨-, e⟩ | ⟨u, -, -, -, e⟩
      · rw [e]; linarith
      · rw [e]; unfold wh; split_ifs <;> linarith
    rw [a1]; push_cast; linarith
  · have c1 := cut2 (G := G) (k := k) hx hyS hxy
    have c2 := cut2 (G := G) (k := k) hz wS2 hzw
    rw [← hS3, ← hS4, if_neg (by rw [hkz]; exact Ne.symm hkw)] at c2
    rw [if_pos (by rw [hkx, hky])] at c1
    have a1 : wh k z w = -(kap / 10) := by unfold wh; rw [if_neg (fun hh => hkw hh.2), if_pos (Or.inl hkz)]
    have a2 := wt_le (G := G) S4 hkw
    have a3 : wa k w ≤ kap := by unfold wa; split_ifs <;> linarith
    rw [a1]; push_cast; linarith
end
end LapEnergy
#print axioms LapEnergy.forest_ind
