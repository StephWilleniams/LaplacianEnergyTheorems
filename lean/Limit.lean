/- The constant 12/7 for large mean degree: LE(G) ≥ (12/7 - ε) τ(G) and the same for the signless energy. -/
import LimCore

open Matrix Finset

universe u

namespace LapEnergy

/-- Gershgorin for `diagonal p - A`. -/
lemma gersh {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ)
    (hX : (diagonal p - G.adjMatrix ℝ).IsHermitian) (i : V) : ∃ k, |hX.eigenvalues i - p k| ≤ G.degree k := by
  have hv := hX.mulVec_eigenvectorBasis i
  have hne : (WithLp.ofLp (hX.eigenvectorBasis i) : V → ℝ) ≠ 0 := fun h =>
    hX.eigenvectorBasis.orthonormal.ne_zero i (by ext j; exact congrFun h j)
  have he : Module.End.HasEigenvalue (Matrix.toLin' (diagonal p - G.adjMatrix ℝ)) (hX.eigenvalues i) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := WithLp.ofLp (hX.eigenvectorBasis i)) ⟨?_, hne⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]; exact hv
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball he
  refine ⟨k, ?_⟩
  rw [Metric.mem_closedBall, Real.dist_eq] at hk
  have e : (diagonal p - G.adjMatrix ℝ) k k = p k := by simp
  rw [e] at hk
  refine hk.trans ?_
  rw [LS.deg_eq]
  calc ∑ j ∈ univ.erase k, ‖(diagonal p - G.adjMatrix ℝ) k j‖ = ∑ j ∈ univ.erase k, if G.Adj k j then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj : k ≠ j := (Finset.mem_erase.1 hj).1.symm
        by_cases h : G.Adj k j <;> simp [Matrix.diagonal_apply, hj, h]
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => by split_ifs <;> norm_num

/-- An independent set carries at most half of the degree sum. -/
lemma indep_deg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {J : Finset V}
    (hJ : G.IsIndepSet (J : Set V)) : ∑ u ∈ J, (G.degree u : ℝ) ≤ ∑ u ∈ Jᶜ, (G.degree u : ℝ) := by
  simp only [LS.deg_eq]
  have h1 : ∀ u ∈ J, ∑ v, (if G.Adj u v then (1 : ℝ) else 0) = ∑ v ∈ Jᶜ, if G.Adj u v then (1 : ℝ) else 0 := by
    intro u hu
    rw [← Finset.sum_add_sum_compl J, Finset.sum_eq_zero, zero_add]
    intro v hv
    exact if_neg fun h => hJ hu hv h.ne h
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ => ?_
  simp only [G.adj_comm _ v]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => by split_ifs <;> norm_num

set_option maxHeartbeats 2000000 in
/-- Both limit theorems at once: `p = ±(degree - c)` and `M`, `N` are the positive and negative parts. -/
theorem limit_aux {ε : ℝ} (hε : 0 < ε) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, c₀ ≤ c →
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ) (M N : Matrix V V ℝ),
      M.PosSemidef → N.PosSemidef → M - N = diagonal p - G.adjMatrix ℝ → M.trace = N.trace → (∀ u, |p u| = |(G.degree u : ℝ) - c|) →
      ∑ u, (G.degree u : ℝ) = c * Fintype.card V → (12 / 7 - ε) * ((Fintype.card V : ℝ) - G.indepNum) ≤ 2 * M.trace := by
  set η := min (1 / 10) (ε / 144) with hη
  have η0 : 0 < η := by positivity
  have η1 : η ≤ 1 / 10 := min_le_left _ _
  have η2 : η ≤ ε / 144 := min_le_right _ _
  obtain ⟨c₁, hc₁, core⟩ := core_limit.{u} η0 η1
  set e := η ^ 2 / 4 with he
  have e0 : 0 < e := by positivity
  refine ⟨max c₁ (max 8 (8 * (1 + 2 / e) / (η * e))), lt_of_lt_of_le hc₁ (le_max_left _ _), ?_⟩
  intro c hc V _ _ G _ p M N hM hN hX htr hp hsum
  have hc1 := (le_max_left _ _).trans hc
  have hc8 : 8 ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc2 := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  rw [div_le_iff₀ (by positivity)] at hc2
  have c0 : 0 < c := by linarith
  set n : ℝ := ((Fintype.card V : ℕ) : ℝ) with hn
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  obtain ⟨J, hJ⟩ := G.exists_isNIndepSet_indepNum
  have hJ1 := hJ.isIndepSet
  have hJ2 := hJ.card_eq
  rw [← hJ2]
  set τ : ℝ := n - J.card with hτ
  have cJ : ((Jᶜ).card : ℝ) = τ := by
    rw [Finset.card_compl, Nat.cast_sub J.card_le_univ]
  have τ0 : 0 ≤ τ := by rw [← cJ]; exact Nat.cast_nonneg _
  have τn : τ ≤ n := by rw [hτ]; linarith [(Nat.cast_nonneg J.card : (0 : ℝ) ≤ J.card)]
  by_contra hlt
  push Not at hlt
  set T := M.trace with hT
  have Tn : T ≤ n := by nlinarith [mul_nonneg hε.le τ0]
  -- deviations of the degrees
  have dev : ∑ u, |(G.degree u : ℝ) - c| ≤ 2 * T := by
    have : ∀ u, |(G.degree u : ℝ) - c| ≤ M u u + N u u := fun u => by
      have h := congrFun (congrFun hX u) u
      have h : M u u - N u u = p u := by simpa using h
      rw [← hp u, abs_le]; constructor <;> linarith [diag_nn hM u, diag_nn hN u]
    refine (Finset.sum_le_sum fun u _ => this u).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib]; change M.trace + N.trace = _; rw [← htr]; ring
  -- n ≤ 4 τ
  have nτ : n ≤ 4 * τ := by
    have h1 := indep_deg G hJ1
    have h2 := Finset.sum_add_sum_compl J fun u => (G.degree u : ℝ)
    rw [hsum] at h2
    have h3 : ∑ u ∈ Jᶜ, (G.degree u : ℝ) ≤ c * τ + 2 * T := by
      calc _ ≤ ∑ u ∈ Jᶜ, (c + |(G.degree u : ℝ) - c|) := Finset.sum_le_sum fun u _ => by linarith [le_abs_self ((G.degree u : ℝ) - c)]
        _ = c * τ + ∑ u ∈ Jᶜ, |(G.degree u : ℝ) - c| := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, cJ]; ring
        _ ≤ _ := by linarith [Finset.sum_le_univ_sum_of_nonneg (s := Jᶜ) fun u => abs_nonneg ((G.degree u : ℝ) - c)]
    have h4 : c * n / 2 ≤ c * τ + c / 4 * n := by nlinarith
    have h5 : c * n ≤ c * (4 * τ) := by linarith
    exact le_of_mul_le_mul_left h5 c0
  -- the hubs
  set S := univ.filter fun u => (G.degree u : ℝ) - c ≤ e / 2 * c with hS
  have mS : ∀ u, u ∈ S ↔ (G.degree u : ℝ) - c ≤ e / 2 * c := fun u => by simp [hS]
  have mk : ∀ (A : Finset V) (f : V → ℝ) (t F : ℝ), (∀ u, 0 ≤ f u) → (∀ u ∈ A, t ≤ f u) → ∑ u, f u ≤ F → (A.card : ℝ) * t ≤ F := by
    intro A f t F hf hA hF
    rw [← nsmul_eq_mul]
    exact (Finset.card_nsmul_le_sum _ _ _ hA).trans ((Finset.sum_le_univ_sum_of_nonneg hf).trans hF)
  have dev2 : ∑ u, |(G.degree u : ℝ) - c| ≤ 2 * n := by linarith
  have big : 8 ≤ c * (η * e) := by
    have : 0 < 2 / e := by positivity
    linarith
  have hub : ((Sᶜ).card : ℝ) ≤ η * n := by
    have h := mk Sᶜ _ (e / 2 * c) _ (fun u => abs_nonneg _) (fun u hu => by
      rw [Finset.mem_compl, mS] at hu; push Not at hu; exact hu.le.trans (le_abs_self _)) dev2
    have h1 : 2 * n ≤ η * n * (e / 2 * c) := by nlinarith
    exact le_of_mul_le_mul_right (h.trans h1) (by positivity)
  have hubdeg : ∑ u ∈ Sᶜ, (G.degree u : ℝ) ≤ (1 + 2 / e) * (2 * n) := by
    have : ∀ u ∈ Sᶜ, (G.degree u : ℝ) ≤ (1 + 2 / e) * |(G.degree u : ℝ) - c| := fun u hu => by
      rw [Finset.mem_compl, mS] at hu; push Not at hu
      have h1 : c ≤ 2 / e * ((G.degree u : ℝ) - c) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ e0]; linarith
      have h2 := mul_le_mul_of_nonneg_left (le_abs_self ((G.degree u : ℝ) - c)) (show 0 ≤ 1 + 2 / e by positivity)
      linarith
    refine (Finset.sum_le_sum this).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((Finset.sum_le_univ_sum_of_nonneg fun u => abs_nonneg _).trans dev2) (by positivity)
  -- the graph without the hubs
  let G' := G.comap (Subtype.val : {u // u ∈ S} → V)
  let p' : {u // u ∈ S} → ℝ := fun u => p u
  have deg' : ∀ u : {u // u ∈ S}, (G'.degree u : ℝ) = ∑ v ∈ S, if G.Adj u v then (1 : ℝ) else 0 := fun u => by
    rw [LS.deg_eq, ← Finset.sum_coe_sort S]; rfl
  have degle : ∀ u : {u // u ∈ S}, (G'.degree u : ℝ) ≤ G.degree (u : V) := fun u => by
    rw [deg', LS.deg_eq]; exact Finset.sum_le_univ_sum_of_nonneg fun _ => by split_ifs <;> norm_num
  obtain ⟨M', N', hP, ht⟩ := exists_pair_induced (G := G) (p := p) S hM hN fun a _ b _ => congrFun (congrFun hX a) b
  have hX' : (diagonal p' - G'.adjMatrix ℝ).IsHermitian := by
    have h : M' - N' = diagonal p' - G'.adjMatrix ℝ := hP.hX
    rw [← h]; exact hP.hM.isHermitian.sub hP.hN.isHermitian
  have tM' : M'.trace ≤ T := ht.trans (Finset.sum_le_univ_sum_of_nonneg fun u => diag_nn hM u)
  have tN' : N'.trace ≤ T := by
    have h1 : M'.trace - N'.trace = ∑ u ∈ S, p u := by
      rw [← Finset.sum_coe_sort S, ← Matrix.trace_sub]; exact Finset.sum_congr rfl fun u _ => hP.diag u
    have h2 : ∑ u ∈ S, p u = ∑ u ∈ S, M u u - ∑ u ∈ S, N u u := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      have h := congrFun (congrFun hX u) u
      simpa using h.symm
    have h3 : ∑ u ∈ S, N u u ≤ N.trace := Finset.sum_le_univ_sum_of_nonneg fun u => diag_nn hN u
    rw [htr]; linarith
  obtain ⟨M₀, N₀, -, -, -, h0, tM0, tN0, hopt⟩ := parts hX' 0
  have hMN' : M' - N' = (diagonal p' - G'.adjMatrix ℝ) - (0 : ℝ) • (1 : Matrix _ _ ℝ) := by
    rw [zero_smul, sub_zero]; exact hP.hX
  have a1 := hopt M' N' hP.hM hP.hN hMN'
  have a2 : N₀.trace ≤ N'.trace := by
    have := congrArg Matrix.trace (h0.trans hMN'.symm)
    rw [Matrix.trace_sub, Matrix.trace_sub] at this; linarith
  simp only [sub_zero, zero_sub] at tM0 tN0
  rw [tM0] at a1
  rw [tN0] at a2
  have cS : (Fintype.card {u // u ∈ S} : ℝ) = n - (Sᶜ).card := by
    rw [Fintype.card_coe, Finset.card_compl, Nat.cast_sub S.card_le_univ]; ring
  obtain ⟨I, hI, hb⟩ := core c hc1 _ G' p' hX' n (by rw [cS]; linarith [(Nat.cast_nonneg (Sᶜ).card : (0 : ℝ) ≤ (Sᶜ).card)]) (by
      have : ∀ i, |hX'.eigenvalues i| = max (hX'.eigenvalues i) 0 + max (-hX'.eigenvalues i) 0 := fun i => by
        simpa using abs_split (hX'.eigenvalues i) 0
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib]; linarith) (by
      intro i
      obtain ⟨k, hk⟩ := gersh G' p' hX' i
      have h1 := (mS k).1 k.2
      have h2 := degle k
      have h3 : |p' k| = |(G.degree (k : V) : ℝ) - c| := hp k
      have h4 : |hX'.eigenvalues i| ≤ |p' k| + G'.degree k := by
        have := abs_add_le (hX'.eigenvalues i - p' k) (p' k)
        rw [sub_add_cancel] at this; linarith
      rw [h3] at h4
      refine h4.trans ?_
      have d0 : 0 ≤ e * c := by positivity
      rcases le_total (G.degree (k : V) : ℝ) c with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith) (by
      -- few vertices of small degree
      set B := univ.filter fun u : {u // u ∈ S} => (G'.degree u : ℝ) < (1 - e) * c with hB
      set B1 := univ.filter fun u : V => e / 2 * c ≤ |(G.degree u : ℝ) - c|
      set B2 := univ.filter fun u : V => e / 2 * c ≤ ∑ v ∈ Sᶜ, if G.Adj u v then (1 : ℝ) else 0
      have h1 : B.map (Function.Embedding.subtype _) ⊆ B1 ∪ B2 := by
        intro u hu
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hu
        have hv := (mem_filter.1 hv).2
        simp only [Function.Embedding.subtype_apply, Finset.mem_union, B1, B2, mem_filter, mem_univ, true_and]
        by_contra hc
        push Not at hc
        have h2 := Finset.sum_add_sum_compl S fun w => if G.Adj (v : V) w then (1 : ℝ) else 0
        rw [← deg' v, ← LS.deg_eq] at h2
        have := neg_abs_le ((G.degree (v : V) : ℝ) - c)
        linarith [hc.1, hc.2]
      have h2 : (B.card : ℝ) ≤ B1.card + B2.card := by
        have := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
        rw [Finset.card_map] at this; exact_mod_cast this
      have h3 := mk B1 _ (e / 2 * c) _ (fun u => abs_nonneg _) (fun u hu => (mem_filter.1 hu).2) dev2
      have h4 := mk B2 (fun u => ∑ v ∈ Sᶜ, if G.Adj u v then (1 : ℝ) else 0) (e / 2 * c) ((1 + 2 / e) * (2 * n))
        (fun u => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (fun u hu => (mem_filter.1 hu).2) (by
          rw [Finset.sum_comm]
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_)) hubdeg
          rw [LS.deg_eq]; simp only [G.adj_comm _ v])
      have h5 := mul_le_mul_of_nonneg_right hc2 n0
      have h6 := mul_le_mul_of_nonneg_right big n0
      refine le_of_mul_le_mul_right (?_ : (B.card : ℝ) * (e / 2 * c) ≤ η * n * (e / 2 * c)) (by positivity)
      have h7 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ e / 2 * c by positivity)
      linarith)
  obtain ⟨I', hI', hc'⟩ := lift_indep S ∅ (by simp) (by simp) (by simp) hI
  have hα : (I'.card : ℝ) ≤ J.card := by rw [hJ2]; exact_mod_cast hI'.card_le_indepNum
  rw [hc', Finset.card_empty, zero_add] at hα
  rw [cS] at hb
  have f1 : η * n ≤ η * (4 * τ) := mul_le_mul_of_nonneg_left nτ η0.le
  have f2 : η * τ ≤ ε / 144 * τ := mul_le_mul_of_nonneg_right η2 τ0
  linarith

section
variable (ε : ℝ) (hε : 0 < ε)
include hε

/-- **The limit theorem for the Laplacian energy.** For every `ε > 0` there is `c₀` such that every finite graph `G` with mean degree
`2m/n ≥ c₀` has `LE(G) ≥ (12/7 - ε) (n - α(G))`. (`limit_sharp_lap` shows that `12/7` cannot be replaced by a larger number.) -/
theorem limit_lap : ∃ c₀ : ℝ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    c₀ ≤ 2 * (G.edgeFinset.card : ℝ) / Fintype.card V →
      (12 / 7 - ε) * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  obtain ⟨c₀, -, H⟩ := limit_aux.{u} hε
  refine ⟨c₀, fun V _ _ G _ hc => ?_⟩
  obtain ⟨M, N, hM, hN, -, hX, tM, tN, -⟩ := parts (G.isHermitian_lapMatrix ℝ) (2 * (G.edgeFinset.card : ℝ) / Fintype.card V)
  have hX2 : M - N = diagonal (fun u => (G.degree u : ℝ) - 2 * (G.edgeFinset.card : ℝ) / Fintype.card V) - G.adjMatrix ℝ := by
    rw [hX]; ext a b
    by_cases h : a = b <;> simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, h]
  have htr : M.trace - N.trace = 0 := by
    rw [← Matrix.trace_sub, hX2, Matrix.trace_sub, Matrix.trace_diagonal, sum_shift G]; simp
  have hs := sum_shift G
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have h := H _ hc V G _ M N hM hN hX2 (by linarith) (fun _ => rfl) (by linarith)
  have : lapEnergy G = M.trace + N.trace := by
    rw [tM, tN, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => abs_split _ _
  rw [this]; linarith

/-- **The limit theorem for the signless Laplacian energy.** -/
theorem limit_signless : ∃ c₀ : ℝ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    c₀ ≤ 2 * (G.edgeFinset.card : ℝ) / Fintype.card V →
      (12 / 7 - ε) * ((Fintype.card V : ℝ) - G.indepNum) ≤ signlessEnergy G := by
  obtain ⟨c₀, -, H⟩ := limit_aux.{u} hε
  refine ⟨c₀, fun V _ _ G _ hc => ?_⟩
  obtain ⟨M, N, hM, hN, -, hX, tM, tN, -⟩ := parts (signlessLap_herm G) (2 * (G.edgeFinset.card : ℝ) / Fintype.card V)
  have hX2 : N - M = diagonal (fun u => 2 * (G.edgeFinset.card : ℝ) / Fintype.card V - (G.degree u : ℝ)) - G.adjMatrix ℝ := by
    rw [← neg_sub M N, hX]; ext a b
    by_cases h : a = b <;> simp [signlessLap, SimpleGraph.degMatrix, h]
  have hs := sum_shift G
  have h0 : ∑ u, (2 * (G.edgeFinset.card : ℝ) / Fintype.card V - (G.degree u : ℝ)) = 0 := by
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib]; simpa using hs
  have htr : N.trace - M.trace = 0 := by
    rw [← Matrix.trace_sub, hX2, Matrix.trace_sub, Matrix.trace_diagonal, h0]; simp
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have h := H _ hc V G _ N M hN hM hX2 (by linarith) (fun _ => abs_sub_comm _ _) (by linarith)
  have : signlessEnergy G = M.trace + N.trace := by
    rw [tM, tN, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => abs_split _ _
  rw [this]; linarith
end
end LapEnergy
#print axioms LapEnergy.limit_lap
#print axioms LapEnergy.limit_signless
