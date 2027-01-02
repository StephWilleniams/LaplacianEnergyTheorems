/- Laplacian energy and vertex cover number for graphs in which every component has at most one cycle, and for graphs of maximum degree at most 2. -/
import CycInd

open Matrix Finset

universe u

namespace LapEnergy

/-- `λ₂ = (43√5 - 15)/41 = 1.97929...` -/
noncomputable def lam2 : ℝ := (43 * √5 - 15) / 41

lemma sq5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
lemma s5l : 2.236 < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
lemma s5u : √5 < 2.2361 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

lemma con5 : ∀ i j : Fin 5, (SimpleGraph.cycleGraph 5).Adj i j ↔ Cyc.con 5 true i j = true := by
  intro i j; rw [SimpleGraph.cycleGraph_adj]; revert i j; decide

/-- `5` times the lower bound from the reflection `I - (2/5) J` -/
lemma c5_J (c : ℝ) : 10 - 3 * c ≤ tn (Cyc.X 5 true fun _ => 2 - c) := by
  have := Cyc.tn_J (n := 5) (by norm_num) fun _ => 2 - c
  simp at this; linarith

/-- the exact value for the 5-cycle -/
lemma c5_exact {c : ℝ} (h1 : (5 - √5) / 2 ≤ c) (h2 : c ≤ 2) : tn (Cyc.X 5 true fun _ => 2 - c) = c + 2 * √5 := by
  let A : Fin 5 → Fin 5 → ℤ := fun i j => if Cyc.con 5 true i j then 1 else 0
  let H : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j => (A i j : ℝ)
  have hH : H.IsHermitian := by
    ext i j; simp only [H, A, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, Cyc.con_comm 5 true j i]
  have e : -(Cyc.X 5 true fun _ => 2 - c) = H - (2 - c) • 1 := by
    ext i j; simp only [Cyc.X, H, A, Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
    push_cast; split_ifs <;> ring
  rw [← tn_neg (Cyc.X_herm _ _ _), e]
  have s := sq5; have l := s5l; have u := s5u
  rw [tn_cubic hH A (fun i j => ∑ w, A i w * A w j) (fun _ _ => rfl) 1 3 (-2) (fun _ _ => rfl) (by decide +kernel) (2 - c)
    ((2 * √5 - 2 + (1 - 2 * √5) * (2 - c)) / 5) ((2 - √5 - (√5 + 1) * (2 - c)) / 5) ((2 + (√5 - 1) * (2 - c)) / 5) (fun x hx => ?_)]
  · have a : ∑ u, A u u = 0 := by decide +kernel
    have b : ∑ u, ∑ w, A u w * A w u = 10 := by decide +kernel
    rw [a, b]; simp; ring
  · push_cast at hx
    have : (x - 2) * ((x - (√5 - 1) / 2) * (x + (√5 + 1) / 2)) = 0 := by linear_combination hx - (x - 2) / 4 * s
    rcases mul_eq_zero.1 this with h | h
    · rw [show x = 2 by linarith, abs_of_nonneg (by linarith)]; ring
    rcases mul_eq_zero.1 h with h | h
    · rw [show x = (√5 - 1) / 2 by linarith, abs_of_nonneg (by linarith)]
      linear_combination (1 / 2 - c / 4 + √5 * (-(1 / 10) + c / 20)) * s
    · rw [show x = -(√5 + 1) / 2 by linarith, abs_of_nonpos (by linarith)]
      linear_combination (-(1 / 2) + 3 * c / 20 + √5 * (-(1 / 10) + c / 20)) * s

/-- edges give a positive vertex cover number -/
lemma indepNum_lt_card {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : G.indepNum < Fintype.card V := by
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  rw [← hI.card_eq, Finset.card_lt_iff_ne_univ]
  rintro rfl
  exact hI.isIndepSet (by simp) (by simp) h.ne h

section
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma mean_le_two (hG : OneCycle G) : 2 * (G.edgeFinset.card : ℝ) / Fintype.card V ≤ 2 := by
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
  have : (G.edgeFinset.card : ℝ) ≤ Fintype.card V := by exact_mod_cast hG.card_edges_le
  linarith

/-- the induction for `L(G) - c I`, `c` the mean degree -/
lemma energy_of_ind (hG : OneCycle G) {D s : ℝ} (D0 : 0 ≤ D) (D2 : D ≤ 2) (s1 : -1 ≤ s) (s0 : s ≤ 0) (hD : s * (2 - 2 * (2 * (G.edgeFinset.card : ℝ) / Fintype.card V)) ≤ D)
    (h5 : ∀ f : Fin 5 → V, IsC5 G f → (∀ i, G.degree (f i) = 2) → (2 - D) * 3 + s * (5 * (2 - 2 * (G.edgeFinset.card : ℝ) / Fintype.card V)) ≤
      tn (Cyc.X 5 true fun _ => 2 - 2 * (G.edgeFinset.card : ℝ) / Fintype.card V)) :
    (2 - D) * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  have := oneCycle_ind D0 D2 s1 s0 (by positivity) (mean_le_two hG) hD _ V G (fun v => G.degree v) rfl (fun _ => le_rfl) hG h5
  rw [dm_deg, ← lapEnergy_eq_tn, sum_shift G, mul_zero, add_zero] at this
  exact this

/-- an induced 5-cycle whose vertices have degree 2 is a component isomorphic to `C₅` -/
lemma component_of_c5 {f : Fin 5 → V} (hf : IsC5 G f) (hd : ∀ i, G.degree (f i) = 2) : ∃ K : G.ConnectedComponent, Nonempty (K.toSimpleGraph ≃g SimpleGraph.cycleGraph 5) := by
  have cl : ∀ i v, G.Adj (f i) v → ∃ j, f j = v := by
    intro i v hv
    have e : (univ.filter fun j : Fin 5 => Cyc.con 5 true i j = true).image f = G.neighborFinset (f i) := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
        rw [SimpleGraph.mem_neighborFinset, hf.2]; exact (Finset.mem_filter.1 hj).2
      · rw [SimpleGraph.card_neighborFinset_eq_degree, hd, Finset.card_image_of_injective _ hf.1]
        exact (by decide : ∀ i : Fin 5, 2 ≤ (univ.filter fun j : Fin 5 => Cyc.con 5 true i j = true).card) i
    have : v ∈ G.neighborFinset (f i) := by simpa using hv
    rw [← e] at this
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 this
    exact ⟨j, hj⟩
  have reach : ∀ v, G.Reachable (f 0) v ↔ ∃ j, f j = v := by
    intro v
    constructor
    · rintro ⟨p⟩
      have : ∀ {a b : V}, G.Walk a b → (∃ j, f j = a) → ∃ j, f j = b := by
        intro a b p
        induction p with
        | nil => exact id
        | cons h _ ih => rintro ⟨j, rfl⟩; exact ih (cl j _ h)
      exact this p ⟨0, rfl⟩
    · have st : ∀ i j : Fin 5, Cyc.con 5 true i j = true → G.Reachable (f i) (f j) := fun i j h => ((hf.2 i j).2 h).reachable
      rintro ⟨j, rfl⟩
      have h1 := st 0 1 (by decide)
      have h2 := h1.trans (st 1 2 (by decide))
      have h3 := h2.trans (st 2 3 (by decide))
      have h4 := h3.trans (st 3 4 (by decide))
      fin_cases j
      · exact SimpleGraph.Reachable.refl _
      · exact h1
      · exact h2
      · exact h3
      · exact h4
  let K := G.connectedComponentMk (f 0)
  have mem : ∀ v, v ∈ K.supp ↔ ∃ j, f j = v := fun v => by
    rw [← reach, SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]; exact ⟨fun h => h.symm, fun h => h.symm⟩
  let e : Fin 5 ≃ K.supp := Equiv.ofBijective (fun j => ⟨f j, (mem _).2 ⟨j, rfl⟩⟩)
    ⟨fun i j h => hf.1 (congrArg Subtype.val h), fun v => by obtain ⟨j, hj⟩ := (mem v).1 v.2; exact ⟨j, Subtype.ext hj⟩⟩
  refine ⟨K, ⟨(⟨e, fun {i j} => ?_⟩ : SimpleGraph.cycleGraph 5 ≃g K.toSimpleGraph).symm⟩⟩
  rw [con5, ← hf.2]; rfl

/-- **LE(G) ≥ 2 τ(G) if every component of `G` has at most one cycle and no component is a 5-cycle.** -/
theorem lapEnergy_ge_two_tau_of_oneCycle (hG : OneCycle G) (h5 : ∀ K : G.ConnectedComponent, IsEmpty (K.toSimpleGraph ≃g SimpleGraph.cycleGraph 5)) :
    2 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  have := energy_of_ind hG (D := 0) (s := 0) le_rfl (by norm_num) (by norm_num) le_rfl (by simp) (fun f hf hd => by
    obtain ⟨K, ⟨e⟩⟩ := component_of_c5 hf hd
    exact ((h5 K).false e).elim)
  simpa using this

/-- **LE(G) > λ₂ τ(G) if every component of `G` has at most one cycle and `G` has an edge.** -/
theorem lapEnergy_gt_lam2_of_oneCycle (hG : OneCycle G) (hE : ∃ u v, G.Adj u v) : lam2 * ((Fintype.card V : ℝ) - G.indepNum) < lapEnergy G := by
  obtain ⟨u, v, huv⟩ := hE
  have τ0 : 0 < (Fintype.card V : ℝ) - G.indepNum := by
    have : (G.indepNum : ℝ) < Fintype.card V := by exact_mod_cast indepNum_lt_card huv
    linarith
  have c2 := mean_le_two hG
  have s := sq5; have l := s5l; have uu := s5u
  -- it suffices to find a suitable `D < 2 - λ₂`
  suffices h : ∃ D s : ℝ, 0 ≤ D ∧ D < 2 - lam2 ∧ D ≤ 2 ∧ -1 ≤ s ∧ s ≤ 0 ∧ s * (2 - 2 * (2 * (G.edgeFinset.card : ℝ) / Fintype.card V)) ≤ D ∧
      (2 - D) * 3 + s * (5 * (2 - 2 * (G.edgeFinset.card : ℝ) / Fintype.card V)) ≤ tn (Cyc.X 5 true fun _ => 2 - 2 * (G.edgeFinset.card : ℝ) / Fintype.card V) by
    obtain ⟨D, s, h1, h2, h3, h4, h5, h6, h7⟩ := h
    refine lt_of_lt_of_le ?_ (energy_of_ind hG h1 h3 h4 h5 h6 fun _ _ _ => h7)
    exact mul_lt_mul_of_pos_right (by linarith) τ0
  have irr : 2 * (G.edgeFinset.card : ℝ) / Fintype.card V ≠ (5 - √5) / 2 := by
    intro h
    have I : Irrational √5 := by exact_mod_cast (Nat.prime_five).irrational_sqrt
    exact I ⟨5 - 2 * (2 * (G.edgeFinset.card : ℚ) / Fintype.card V), by push_cast; rw [h]; ring⟩
  generalize 2 * (G.edgeFinset.card : ℝ) / Fintype.card V = c at *
  have lam : 2 - lam2 = (97 - 43 * √5) / 41 := by unfold lam2; ring
  rw [lam]
  rcases le_total c (4 / 3) with h | h
  · refine ⟨0, 0, le_rfl, by linarith, by norm_num, by norm_num, le_rfl, by simp, ?_⟩
    have := c5_J c; linarith
  -- `D = 2 (6 - E)(c - 1)/(c + 4)`
  have key : ∀ E : ℝ, E ≤ tn (Cyc.X 5 true fun _ => 2 - c) → 2 * (6 - E) * (c - 1) < (97 - 43 * √5) / 41 * (c + 4) → ∃ D s : ℝ, 0 ≤ D ∧ D < (97 - 43 * √5) / 41 ∧ D ≤ 2 ∧ -1 ≤ s ∧ s ≤ 0 ∧
      s * (2 - 2 * c) ≤ D ∧ (2 - D) * 3 + s * (5 * (2 - c)) ≤ tn (Cyc.X 5 true fun _ => 2 - c) := by
    intro E hE hlt
    have c4 : 0 < c + 4 := by linarith
    have c1 : 0 < c - 1 := by linarith
    rcases le_total 6 E with h6 | h6
    · exact ⟨0, 0, le_rfl, by linarith, by norm_num, by norm_num, le_rfl, by simp, by linarith⟩
    · have hD : 2 * (6 - E) * (c - 1) / (c + 4) < (97 - 43 * √5) / 41 := by rwa [div_lt_iff₀ c4]
      have hD0 : 0 ≤ 2 * (6 - E) * (c - 1) / (c + 4) := div_nonneg (mul_nonneg (by linarith) c1.le) c4.le
      refine ⟨2 * (6 - E) * (c - 1) / (c + 4), -((6 - E) / (c + 4)), hD0, hD, by linarith, ?_, ?_, ?_, ?_⟩
      · have : (6 - E) / (c + 4) * (2 * (c - 1)) < (97 - 43 * √5) / 41 := by convert hD using 1; ring
        have p : 0 ≤ (6 - E) / (c + 4) := div_nonneg (by linarith) c4.le
        nlinarith
      · rw [neg_nonpos]; exact div_nonneg (by linarith) c4.le
      · refine le_of_eq ?_; ring
      · refine le_trans (le_of_eq ?_) hE
        field_simp; ring
  rcases lt_or_gt_of_ne irr with hc | hc
  · refine key _ (c5_J c) ?_
    have := mul_pos (sub_pos.2 hc) (show 0 < c - ((14 + (97 - 43 * √5) / 41) / 6 - (5 - √5) / 2) by linarith)
    nlinarith
  · refine key _ (c5_exact hc.le c2).ge ?_
    have := mul_pos (sub_pos.2 hc) (show 0 < c - (6 - 2 * √5 + 1 - (97 - 43 * √5) / 41 / 2 - (5 - √5) / 2) by linarith)
    nlinarith

/-- a graph of maximum degree at most 2 has at most one cycle in each component -/
theorem oneCycle_of_degree_le_two (hΔ : ∀ v, G.degree v ≤ 2) : OneCycle G := by
  have sub : ∀ (a b : V) (p : G.Walk a a) (q : G.Walk b b), p.IsCycle → q.IsCycle → G.Reachable a b → ∀ e ∈ p.edges, e ∈ q.edges := by
    intro a b p q hp hq hab e he
    -- all edges at a vertex of `q` belong to `q`
    have cl : ∀ v ∈ q.support, ∀ w, G.Adj v w → s(v, w) ∈ q.edges := by
      intro v hv w hw
      have h2 := hq.ncard_neighborSet_toSubgraph_eq_two hv
      have : q.toSubgraph.neighborSet v = G.neighborSet v := by
        refine Set.eq_of_subset_of_ncard_le (q.toSubgraph.neighborSet_subset v) ?_ (Set.toFinite _)
        rw [h2, ← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset]; exact hΔ v
      have hw' : w ∈ q.toSubgraph.neighborSet v := by rw [this]; exact hw
      exact (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges).1 hw'
    have all : ∀ {x y : V}, G.Walk x y → x ∈ q.support → y ∈ q.support := by
      intro x y r
      induction r with
      | nil => exact id
      | cons h _ ih => exact fun hx => ih (SimpleGraph.Walk.snd_mem_support_of_mem_edges _ (cl _ hx _ h))
    obtain ⟨r⟩ := hab.symm
    have ha := all r q.start_mem_support
    induction e using Sym2.ind with
    | _ x y =>
      have hx : x ∈ p.support := p.fst_mem_support_of_mem_edges he
      exact cl x (all (p.takeUntil x hx) ha) y (p.edges_subset_edgeSet he)
  exact fun a b p q hp hq hab e => ⟨sub a b p q hp hq hab e, sub b a q p hq hp hab.symm e⟩

/-- **LE(G) > λ₂ τ(G) if every vertex has degree at most 2 and `G` has an edge**, `λ₂ = (43√5 - 15)/41`. -/
theorem lapEnergy_gt_maxDegree_two (hΔ : ∀ v, G.degree v ≤ 2) (hE : ∃ u v, G.Adj u v) : lam2 * ((Fintype.card V : ℝ) - G.indepNum) < lapEnergy G :=
  lapEnergy_gt_lam2_of_oneCycle (oneCycle_of_degree_le_two hΔ) hE
end
end LapEnergy
#print axioms LapEnergy.lapEnergy_ge_two_tau_of_oneCycle
#print axioms LapEnergy.lapEnergy_gt_lam2_of_oneCycle
#print axioms LapEnergy.lapEnergy_gt_maxDegree_two
