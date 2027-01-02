/- Limit theorem, first sparse-set lemma: if `M - N = -(A + E)` off the diagonal with `M, N` PSD of bounded diagonal and
`N u u ≤ 1 - η`, then there is a sparse subset of positive density. -/
import MatrixFacts
import LimitSharp

open Matrix Finset

universe u

namespace LapEnergy

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- twice the number of edges inside `I` -/
def ordE (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) : ℝ := ∑ u ∈ I, ((G.neighborFinset u ∩ I).card : ℝ)

lemma ordE_insert (G : SimpleGraph V) [DecidableRel G.Adj] {I : Finset V} {u : V} (hu : u ∉ I) :
    ordE G (insert u I) = ordE G I + 2 * ((G.neighborFinset u ∩ I).card : ℝ) := by
  have e : ∀ w (J : Finset V), ((G.neighborFinset w ∩ J).card : ℝ) = ∑ x ∈ J, if G.Adj w x then (1 : ℝ) else 0 := by
    intro w J; rw [Finset.sum_boole]; congr 2; ext x; simp [and_comm]
  unfold ordE
  rw [Finset.sum_insert hu]
  simp only [e, Finset.sum_insert hu, Finset.sum_add_distrib, G.irrefl, if_false, zero_add]
  have : ∑ x ∈ I, (if G.Adj x u then (1 : ℝ) else 0) = ∑ x ∈ I, if G.Adj u x then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun x _ => by simp only [G.adj_comm]
  rw [this]; ring

lemma ordE_mono (G : SimpleGraph V) [DecidableRel G.Adj] {I J : Finset V} (h : I ⊆ J) : ordE G I ≤ ordE G J :=
  (Finset.sum_le_sum fun u _ => by exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_left h)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Nat.cast_nonneg _)

/-- the rank-one matrix `z zᵀ` -/
def rk (z : V → ℝ) : Matrix V V ℝ := Matrix.of fun u w => z u * z w
lemma rk_psd (z : V → ℝ) : (rk z).PosSemidef := by
  have := psd_key (V := V) (κ := Unit) (fun _ => ()) z
  simpa [rk] using this
end

lemma cube_bound {m C ε η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hC : 1 ≤ C) (h1 : |m| ≤ C) (h2 : m ≤ -(η / 2) - ε) :
    m ^ 3 ≤ -(η ^ 3 / 64) + (C ^ 3 + 1) * (16 / η ^ 2) * ε ^ 2 := by
  have c0 : 0 ≤ (C ^ 3 + 1) * (16 / η ^ 2) * ε ^ 2 := by positivity
  by_cases h : -(η / 4) ≤ ε
  · have hm : m ≤ -(η / 4) := by linarith
    have : (η / 4) ^ 3 ≤ (-m) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    have e : (-m) ^ 3 = -m ^ 3 := by ring
    rw [e] at this; nlinarith
  · push Not at h
    have h3 : m ^ 3 ≤ C ^ 3 := by
      calc m ^ 3 ≤ |m| ^ 3 := by rw [← abs_pow]; exact le_abs_self _
        _ ≤ C ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h1 3
    have h4 : 1 ≤ 16 / η ^ 2 * ε ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
    have h5 : C ^ 3 + 1 ≤ (C ^ 3 + 1) * (16 / η ^ 2 * ε ^ 2) := le_mul_of_one_le_right (by positivity) h4
    have h6 : η ^ 3 ≤ 1 := pow_le_one₀ hη.le hη1
    rw [mul_assoc]; linarith

section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (H : Matrix V V ℝ)

/-- the state of the process on the active set `S` -/
structure StD (C η : ℝ) (S : Finset V) (M N : Matrix V V ℝ) (s z : V → ℝ) : Prop where
  hM : M.PosSemidef
  hN : N.PosSemidef
  hH : M - N = H
  s0 : ∀ w ∈ S, 0 ≤ s w
  z0 : ∀ w ∈ S, 0 ≤ z w ∧ z w ≤ η / 2
  dM : ∀ w ∈ S, M w w + s w ≤ C + z w
  dN : ∀ w ∈ S, N w w + s w ≤ 1 - η + z w

variable {G H}

set_option maxHeartbeats 1000000 in
/-- (4.2): the choice of the vertex to delete -/
lemma choose_u {C η Lam B δK e1 : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hC : 1 ≤ C) (hLam : Lam = 128 * (C + 1) ^ 2 / η ^ 3)
    (hB : B = Real.exp (Lam * (C + 1))) {S : Finset V} {M N : Matrix V V ℝ} {s z : V → ℝ} (st : StD H C η S M N s z) (hS : S.Nonempty)
    (hE : ∀ u ∈ S, ∑ w ∈ S.erase u, (-H u w - if G.Adj u w then 1 else 0) ^ 2 ≤ e1)
    (hd : ∀ u ∈ S, δK ≤ ((G.neighborFinset u ∩ S).card : ℝ))
    (hpar : B * (C + 1) ^ 3 + ((C + 1) ^ 3 + 1) * (16 / η ^ 2) * B * e1 ≤ η ^ 3 / 128 * δK) :
    ∃ u ∈ S, ∑ w ∈ G.neighborFinset u ∩ S, Real.exp (Lam * s w)
      ≤ Lam / (C + 1) * ∑ w ∈ S.filter (fun w => w ≠ u ∧ ¬ G.Adj u w), Real.exp (Lam * s w) * M u w ^ 2 := by
  by_contra hcon
  push Not at hcon
  set C1 := C + 1 with hC1
  have C1p : 1 ≤ C1 := by linarith
  have Lp : 0 < Lam := by rw [hLam]; positivity
  let ψ : V → ℝ := fun w => Real.exp (Lam * s w)
  have ψ0 : ∀ w, 0 < ψ w := fun w => Real.exp_pos _
  have M0 := fun w => diag_nn st.hM w
  have N0 := fun w => diag_nn st.hN w
  have Mle : ∀ w ∈ S, M w w ≤ C1 := fun w hw => by linarith [st.dM w hw, st.s0 w hw, (st.z0 w hw).2]
  have Nle : ∀ w ∈ S, N w w ≤ 1 - η / 2 := fun w hw => by linarith [st.dN w hw, st.s0 w hw, (st.z0 w hw).2]
  have ψB : ∀ w ∈ S, ψ w ≤ B := fun w hw => by
    rw [hB]; refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ Lp.le)
    linarith [st.dM w hw, M0 w, (st.z0 w hw).2]
  have ψ1 : ∀ w ∈ S, 1 ≤ ψ w := fun w hw => Real.one_le_exp (mul_nonneg Lp.le (st.s0 w hw))
  have B1 : 0 < B := by rw [hB]; exact Real.exp_pos _
  have absM : ∀ u ∈ S, ∀ w ∈ S, |M u w| ≤ C1 := fun u hu w hw =>
    abs_le_of_sq_le_sq ((minor st.hM u w).trans (by rw [sq]; exact mul_le_mul (Mle u hu) (Mle w hw) (M0 w) (by linarith))) (by linarith)
  have absN : ∀ u ∈ S, ∀ w ∈ S, N u w ≤ 1 - η / 2 := fun u hu w hw =>
    (le_abs_self _).trans (abs_le_of_sq_le_sq ((minor st.hN u w).trans (by
      rw [sq]; exact mul_le_mul (Nle u hu) (Nle w hw) (N0 w) (by linarith))) (by linarith))
  -- the Schur cube
  have h0 : 0 ≤ ∑ u ∈ S, ψ u * ∑ w ∈ S, ψ w * M u w ^ 3 := by
    have := quad_nonneg ((st.hM.hadamard st.hM).hadamard st.hM) (fun u => if u ∈ S then ψ u else 0)
    refine this.trans (le_of_eq ?_)
    have e : ∀ u, ∑ w, (if u ∈ S then ψ u else 0) * ((M ⊙ M) ⊙ M) u w * (if w ∈ S then ψ w else 0)
        = if u ∈ S then ψ u * ∑ w ∈ S, ψ w * M u w ^ 3 else 0 := by
      intro u
      by_cases hu : u ∈ S
      · have := Finset.sum_subset (Finset.subset_univ S) (f := fun w => (if u ∈ S then ψ u else 0) * ((M ⊙ M) ⊙ M) u w * (if w ∈ S then ψ w else 0))
          (fun w _ hw => by simp [hw])
        rw [← this]; simp only [if_pos hu]; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w hw
        simp only [hu, hw, if_true, Matrix.hadamard_apply]; ring
      · simp [hu]
    rw [Finset.sum_congr rfl fun u _ => e u, Finset.sum_ite_mem, Finset.univ_inter]
  set c := (C1 ^ 3 + 1) * (16 / η ^ 2) with hc
  have c0 : 0 ≤ c := by positivity
  have key : ∀ u ∈ S, ∑ w ∈ S, ψ w * M u w ^ 3 < 0 := by
    intro u hu
    set Nu := G.neighborFinset u ∩ S with hNu
    set S' := S.filter (fun w => w ≠ u ∧ ¬ G.Adj u w) with hS'
    have dec : S = insert u (Nu ∪ S') := by
      ext w; simp only [hNu, hS', Finset.mem_insert, Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      constructor
      · intro hw; by_cases h1 : w = u
        · exact Or.inl h1
        · by_cases h2 : G.Adj u w
          · exact Or.inr (Or.inl ⟨h2, hw⟩)
          · exact Or.inr (Or.inr ⟨hw, h1, h2⟩)
      · rintro (rfl | ⟨_, h⟩ | ⟨h, _⟩) <;> assumption
    have uN : u ∉ Nu ∪ S' := by simp [hNu, hS']
    have dj : Disjoint Nu S' := by
      rw [Finset.disjoint_left]; intro w hw hw'
      exact (mem_filter.1 hw').2.2 (by simpa using (mem_inter.1 hw).1)
    have t1 : ψ u * M u u ^ 3 ≤ B * C1 ^ 3 :=
      mul_le_mul (ψB u hu) (pow_le_pow_left₀ (M0 u) (Mle u hu) 3) (pow_nonneg (M0 u) 3) B1.le
    have t2 : ∑ w ∈ S', ψ w * M u w ^ 3 ≤ C1 * ∑ w ∈ S', ψ w * M u w ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w hw => ?_
      have hw := (mem_filter.1 hw).1
      have := (le_abs_self _).trans (absM u hu w hw)
      calc ψ w * M u w ^ 3 = ψ w * M u w ^ 2 * M u w := by ring
        _ ≤ ψ w * M u w ^ 2 * C1 := mul_le_mul_of_nonneg_left this (mul_nonneg (ψ0 w).le (sq_nonneg _))
        _ = _ := by ring
    have t3 : ∑ w ∈ Nu, ψ w * M u w ^ 3 ≤ -(η ^ 3 / 64) * ∑ w ∈ Nu, ψ w + c * B * e1 := by
      have a : ∑ w ∈ Nu, ψ w * M u w ^ 3 ≤ ∑ w ∈ Nu, (-(η ^ 3 / 64) * ψ w + c * B * (-H u w - if G.Adj u w then 1 else 0) ^ 2) := by
        refine Finset.sum_le_sum fun w hw => ?_
        have hwS := (mem_inter.1 hw).2
        have huw : G.Adj u w := by simpa using (mem_inter.1 hw).1
        have hent : M u w - N u w = H u w := by rw [← st.hH]; rfl
        have b := cube_bound (ε := -H u w - if G.Adj u w then 1 else 0) hη hη1 C1p (absM u hu w hwS) (by
          rw [if_pos huw]; linarith [absN u hu w hwS])
        have b2 := mul_le_mul_of_nonneg_left b (ψ0 w).le
        have b3 : ψ w * (c * (-H u w - if G.Adj u w then 1 else 0) ^ 2) ≤ B * (c * (-H u w - if G.Adj u w then 1 else 0) ^ 2) :=
          mul_le_mul_of_nonneg_right (ψB w hwS) (mul_nonneg c0 (sq_nonneg _))
        rw [← hc] at b2; linarith
      refine a.trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have : ∑ w ∈ Nu, (-H u w - if G.Adj u w then 1 else 0) ^ 2 ≤ e1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => Finset.mem_erase.2 ⟨fun h => uN (by rw [← h]; exact Finset.mem_union_left _ hw), (mem_inter.1 hw).2⟩)
          fun _ _ _ => sq_nonneg _).trans (hE u hu)
      linarith [mul_le_mul_of_nonneg_left this (mul_nonneg c0 B1.le)]
    have hW : δK ≤ ∑ w ∈ Nu, ψ w := by
      refine (hd u hu).trans ?_
      rw [← mul_one ((Nu.card : ℕ) : ℝ), ← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun w hw => ψ1 w (mem_inter.1 hw).2
    have hQ := hcon u hu
    have hQ2 : C1 * ∑ w ∈ S', ψ w * M u w ^ 2 < η ^ 3 / 128 * ∑ w ∈ Nu, ψ w := by
      have h2 := mul_lt_mul_of_pos_left hQ (show 0 < C1 ^ 2 / Lam by positivity)
      have e : C1 ^ 2 / Lam * (Lam / C1 * ∑ w ∈ S', ψ w * M u w ^ 2) = C1 * ∑ w ∈ S', ψ w * M u w ^ 2 := by field_simp
      have e' : C1 ^ 2 / Lam = η ^ 3 / 128 := by rw [hLam]; field_simp
      rw [e, e'] at h2; exact h2
    rw [dec, Finset.sum_insert uN, Finset.sum_union dj]
    have := mul_le_mul_of_nonneg_left hW (show 0 ≤ η ^ 3 / 128 by positivity)
    linarith
  exact absurd h0 (not_le.2 (Finset.sum_neg (fun u hu => mul_neg_of_pos_of_neg (ψ0 u) (key u hu)) hS))

lemma updN {M N : Matrix V V ℝ} (hN : N.PosSemidef) (u : V) {C1 : ℝ} (hC1 : 0 < C1) (h : N u u ≤ C1 / 2) :
    (N - (1 / C1) • rk (fun w => M w u) + (2 / C1) • rk (fun w => N w u - M w u)).PosSemidef := by
  have h1 := psd_sub hN u (by positivity : 0 < C1 / 2) h
  have h2 := (rk_psd (fun w => N w u + (N w u - M w u))).smul (show (0 : ℝ) ≤ 1 / C1 by positivity)
  convert h1.add h2 using 1
  ext a b
  simp only [rk, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  field_simp; ring

lemma updM {M N : Matrix V V ℝ} (hM : M.PosSemidef) (u : V) {C1 : ℝ} (hC1 : 0 < C1) (h : M u u ≤ C1) :
    (M - (1 / C1) • rk (fun w => M w u) + (2 / C1) • rk (fun w => N w u - M w u)).PosSemidef := by
  have h1 := psd_sub hM u hC1 h
  have h2 := (rk_psd (fun w => N w u - M w u)).smul (show (0 : ℝ) ≤ 2 / C1 by positivity)
  convert h1.add h2 using 1
  ext a b
  simp only [rk, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  ring

set_option maxHeartbeats 1000000 in
/-- the process -/
lemma dense_core {C η Lam B δK e1 L θ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hC : 1 ≤ C) (hLam : Lam = 128 * (C + 1) ^ 2 / η ^ 3)
    (hB : B = Real.exp (Lam * (C + 1))) (hL : L = 2 * B / η) (hθ : 0 ≤ θ) (hθ1 : L * (2 * e1) + B ≤ θ * δK) (hK : 0 ≤ δK) (he : 0 ≤ e1)
    (hpar : B * (C + 1) ^ 3 + ((C + 1) ^ 3 + 1) * (16 / η ^ 2) * B * e1 ≤ η ^ 3 / 128 * δK) (n : ℕ) :
    ∀ (S : Finset V), S.card = n → (∀ u ∈ S, ∑ w ∈ S.erase u, (-H u w - if G.Adj u w then 1 else 0) ^ 2 ≤ e1) →
    ∀ (M N : Matrix V V ℝ) (s z : V → ℝ), StD H C η S M N s z →
    ∃ I ⊆ S, ordE G I ≤ 2 * δK * S.card ∧ ∑ w ∈ S, (Real.exp (Lam * s w) - L * z w) - θ * S.card ≤ B * I.card := by
  have Lp : 0 < Lam := by rw [hLam]; positivity
  have B0 : 0 < B := by rw [hB]; exact Real.exp_pos _
  have L0 : 0 < L := by rw [hL]; positivity
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hn hE M N s z st
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨∅, le_refl _, by simp [ordE], by simp⟩
  have M0 := fun w => diag_nn st.hM w
  have sC : ∀ w ∈ S, Real.exp (Lam * s w) ≤ B := fun w hw => by
    rw [hB]; refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ Lp.le)
    linarith [st.dM w hw, M0 w, (st.z0 w hw).2]
  have hE' : ∀ T ⊆ S, ∀ u ∈ T, ∑ w ∈ T.erase u, (-H u w - if G.Adj u w then 1 else 0) ^ 2 ≤ e1 := fun T hT u hu =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase u hT) fun _ _ _ => sq_nonneg _).trans (hE u (hT hu))
  by_cases hf : ∃ u ∈ S, ((G.neighborFinset u ∩ S).card : ℝ) < δK
  · -- freezing
    obtain ⟨u, hu, hd⟩ := hf
    have hsub := Finset.erase_subset u S
    obtain ⟨I, hI, h1, h2⟩ := ih _ (by rw [← hn]; exact Finset.card_erase_lt_of_mem hu) (S.erase u) rfl (hE' _ hsub) M N s z
      ⟨st.hM, st.hN, st.hH, fun w hw => st.s0 w (hsub hw), fun w hw => st.z0 w (hsub hw), fun w hw => st.dM w (hsub hw),
        fun w hw => st.dN w (hsub hw)⟩
    have huI : u ∉ I := fun h => by simpa using hI h
    have cS : ((S.erase u).card : ℝ) = S.card - 1 := by
      rw [Finset.card_erase_of_mem hu, Nat.cast_sub (Finset.card_pos.2 hS)]; simp
    refine ⟨insert u I, Finset.insert_subset hu (hI.trans hsub), ?_, ?_⟩
    · rw [ordE_insert G huI]
      have : ((G.neighborFinset u ∩ I).card : ℝ) ≤ ((G.neighborFinset u ∩ S).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_left (hI.trans hsub))
      rw [cS] at h1; nlinarith
    · rw [Finset.card_insert_of_notMem huI, ← Finset.add_sum_erase _ _ hu]; push_cast
      rw [cS] at h2
      have := sC u hu
      have := mul_nonneg L0.le (st.z0 u hu).1
      linarith
  · push Not at hf
    obtain ⟨u, hu, hch⟩ := choose_u hη hη1 hC hLam hB st hS hE hf hpar
    set C1 := C + 1 with hC1
    have C1p : 0 < C1 := by linarith
    set S' := S.filter (fun w => w ≠ u ∧ ¬ G.Adj u w) with hS'
    have hS'S : S' ⊆ S := Finset.filter_subset _ _
    let s' : V → ℝ := fun w => s w + 1 / C1 * M w u ^ 2
    let z' : V → ℝ := fun w => z w + 2 / C1 * (N w u - M w u) ^ 2
    set T := S'.filter (fun w => z' w ≤ η / 2) with hT
    have hTS' : T ⊆ S' := Finset.filter_subset _ _
    have hTS := hTS'.trans hS'S
    have uT : u ∉ T := fun h => by simpa [hS'] using hTS' h
    have st' : StD H C η T (M - (1 / C1) • rk (fun w => M w u) + (2 / C1) • rk (fun w => N w u - M w u))
        (N - (1 / C1) • rk (fun w => M w u) + (2 / C1) • rk (fun w => N w u - M w u)) s' z' := by
      refine ⟨updM st.hM u C1p (by linarith [st.dM u hu, st.s0 u hu, (st.z0 u hu).2]),
        updN st.hN u C1p (by linarith [st.dN u hu, st.s0 u hu, (st.z0 u hu).2]), ?_, ?_, ?_, ?_, ?_⟩
      · rw [← st.hH]; abel
      · intro w hw; have := st.s0 w (hTS hw); simp only [s']; positivity
      · intro w hw
        have := (st.z0 w (hTS hw)).1
        exact ⟨by simp only [z']; positivity, (mem_filter.1 hw).2⟩
      · intro w hw; have := st.dM w (hTS hw)
        simp only [rk, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, s', z']; linarith
      · intro w hw; have := st.dN w (hTS hw)
        simp only [rk, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, s', z']; linarith
    obtain ⟨I, hI, h1, h2⟩ := ih _ (by rw [← hn]; exact Finset.card_lt_card ⟨hTS, fun h => uT (h hu)⟩) T rfl (hE' _ hTS) _ _ s' z' st'
    set Nu := G.neighborFinset u ∩ S with hNu
    have dec : S = insert u (Nu ∪ S') := by
      ext w; simp only [hNu, hS', Finset.mem_insert, Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      constructor
      · intro hw; by_cases h1 : w = u
        · exact Or.inl h1
        · by_cases h2 : G.Adj u w
          · exact Or.inr (Or.inl ⟨h2, hw⟩)
          · exact Or.inr (Or.inr ⟨hw, h1, h2⟩)
      · rintro (rfl | ⟨_, h⟩ | ⟨h, _⟩) <;> assumption
    have uN : u ∉ Nu ∪ S' := by simp [hNu, hS']
    have dj : Disjoint Nu S' := by
      rw [Finset.disjoint_left]; intro w hw hw'
      exact (mem_filter.1 hw').2.2 (by simpa using (mem_inter.1 hw).1)
    have cS : (S.card : ℝ) = 1 + Nu.card + S'.card := by
      have : S.card = Nu.card + S'.card + 1 := by
        conv_lhs => rw [dec]
        rw [Finset.card_insert_of_notMem uN, Finset.card_union_of_disjoint dj]
      rw [this]; push_cast; ring
    have cT : (T.card : ℝ) ≤ S'.card := by exact_mod_cast Finset.card_le_card hTS'
    have hdu := hf u hu
    refine ⟨I, hI.trans hTS, h1.trans (by nlinarith [show (0:ℝ) ≤ Nu.card from Nat.cast_nonneg _]), le_trans ?_ h2⟩
    -- the noise of this step
    have hEu : ∑ w ∈ S', (N w u - M w u) ^ 2 ≤ e1 := by
      refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum_of_subset_of_nonneg (s := S') (t := S.erase u) (fun w hw =>
        Finset.mem_erase.2 ⟨(mem_filter.1 hw).2.1, hS'S hw⟩) fun _ _ _ => sq_nonneg _).trans (hE u hu))
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [if_neg (mem_filter.1 hw).2.2]
      have : M u w - N u w = H u w := by rw [← st.hH]; rfl
      rw [← this, symm_apply st.hN w u, symm_apply st.hM w u]; ring
    -- the discarded vertices do not lower the potential
    have hs'B : ∀ w ∈ S', Real.exp (Lam * s' w) ≤ B := by
      intro w hw
      have hw := hS'S hw
      rw [hB]; refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ Lp.le)
      have m := minor st.hM w u
      have : M w w * M u u ≤ M w w * C1 := mul_le_mul_of_nonneg_left (by linarith [st.dM u hu, st.s0 u hu, (st.z0 u hu).2]) (M0 w)
      have : 1 / C1 * M w u ^ 2 ≤ M w w := by
        rw [one_div, inv_mul_le_iff₀ C1p]; linarith
      simp only [s']; linarith [st.dM w hw, (st.z0 w hw).2]
    have g1 : ∑ w ∈ S', (Real.exp (Lam * s' w) - L * z' w) ≤ ∑ w ∈ T, (Real.exp (Lam * s' w) - L * z' w) := by
      rw [hT, Finset.sum_filter (s := S') (fun w => z' w ≤ η / 2)]
      apply Finset.sum_le_sum
      intro w hw
      split_ifs with h
      · exact le_refl _
      · push Not at h
        have h3 : L * (η / 2) = B := by rw [hL]; field_simp
        have h4 := mul_le_mul_of_nonneg_left h.le L0.le
        linarith [hs'B w hw]
    have g2 : ∑ w ∈ S', Real.exp (Lam * s w) + ∑ w ∈ Nu, Real.exp (Lam * s w) ≤ ∑ w ∈ S', Real.exp (Lam * s' w) := by
      have h9 : ∑ w ∈ S', Real.exp (Lam * s w) + ∑ w ∈ Nu, Real.exp (Lam * s w) ≤ ∑ w ∈ S', Real.exp (Lam * s w)
        + Lam / C1 * ∑ w ∈ S', Real.exp (Lam * s w) * M u w ^ 2 := by linarith
      refine h9.trans ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w _ => ?_
      have e : Lam * s' w = Lam * s w + Lam / C1 * M u w ^ 2 := by simp only [s']; rw [symm_apply st.hM w u]; ring
      rw [e, Real.exp_add]
      have := Real.add_one_le_exp (Lam / C1 * M u w ^ 2)
      have := mul_le_mul_of_nonneg_left this (Real.exp_pos (Lam * s w)).le
      linarith
    have g3 : ∑ w ∈ S', z' w ≤ ∑ w ∈ S', z w + 2 * e1 := by
      simp only [z', Finset.sum_add_distrib, ← Finset.mul_sum]
      have : 2 / C1 ≤ 2 := by rw [div_le_iff₀ C1p]; linarith
      have := mul_le_mul this hEu (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
      linarith
    have g3 := mul_le_mul_of_nonneg_left g3 L0.le
    have g4 : 0 ≤ ∑ w ∈ insert u Nu, z w := Finset.sum_nonneg fun w hw => by
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact (st.z0 _ hu).1
      · exact (st.z0 w (mem_inter.1 hw).2).1
    rw [Finset.sum_insert (fun h => uN (Finset.mem_union_left _ h))] at g4
    have g4 := mul_nonneg L0.le g4
    have g5 : ∑ w ∈ S, (Real.exp (Lam * s w) - L * z w) = (Real.exp (Lam * s u) - L * z u)
        + (∑ w ∈ Nu, (Real.exp (Lam * s w) - L * z w) + ∑ w ∈ S', (Real.exp (Lam * s w) - L * z w)) := by
      conv_lhs => rw [dec]
      rw [Finset.sum_insert uN, Finset.sum_union dj]
    have g6 := sC u hu
    have g7 : θ * δK ≤ θ * (S.card - T.card) := mul_le_mul_of_nonneg_left (by linarith) hθ
    rw [g5]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at g1 ⊢
    linarith

/-- **First sparse-set lemma.** For all `η, C` there is `β > 0` such that for every `δ > 0` there are `η₁ > 0` and `K₀` with the
following property for all `K ≥ K₀`. If `M, N` are PSD, and on `U` the diagonals satisfy `N u u ≤ 1 - η`, `M u u ≤ C`, and
`N - M = A + E` off the diagonal, where the rows of `E` on `U` have square sum at most `η₁ K`, then `U` has a subset `I` with
`|I| ≥ β |U|` and at most `δ K |U|` edges. -/
theorem sparse_dense {η C : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hC : 1 ≤ C) : ∃ β : ℝ, 0 < β ∧ ∀ δ : ℝ, 0 < δ → ∃ η₁ : ℝ, 0 < η₁ ∧ ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (M N : Matrix V V ℝ) (U : Finset V),
      M.PosSemidef → N.PosSemidef → (∀ u ∈ U, N u u ≤ 1 - η) → (∀ u ∈ U, M u u ≤ C) →
      (∀ u ∈ U, ∑ w ∈ U.erase u, (N u w - M u w - if G.Adj u w then 1 else 0) ^ 2 ≤ η₁ * K) →
      ∃ I ⊆ U, ordE G I ≤ 2 * (δ * K) * U.card ∧ β * U.card ≤ I.card := by
  set Lam := 128 * (C + 1) ^ 2 / η ^ 3 with hLam
  set B := Real.exp (Lam * (C + 1)) with hB
  have B0 : 0 < B := Real.exp_pos _
  set L := 2 * B / η with hL
  have L0 : 0 < L := by positivity
  set c := ((C + 1) ^ 3 + 1) * (16 / η ^ 2) * B with hc
  have c0 : 0 < c := by positivity
  refine ⟨1 / (2 * B), by positivity, fun δ hδ => ?_⟩
  refine ⟨min (η ^ 3 / 256 * δ / c) (δ / (8 * L)), by positivity, max (B * (C + 1) ^ 3 * 256 / (η ^ 3 * δ)) (4 * B / δ), by positivity, ?_⟩
  intro K hK V _ _ G _ M N U hM hN hd1 hd2 hE
  have k1 := (le_max_left _ _).trans hK
  have k2 := (le_max_right _ _).trans hK
  have K0 : 0 < K := lt_of_lt_of_le (by positivity) k2
  set η₁ := min (η ^ 3 / 256 * δ / c) (δ / (8 * L)) with hη₁
  have h1 : c * η₁ ≤ η ^ 3 / 256 * δ := by
    have := min_le_left (η ^ 3 / 256 * δ / c) (δ / (8 * L))
    rw [← hη₁, le_div_iff₀ c0] at this; linarith
  have h2 : 8 * L * η₁ ≤ δ := by
    have := min_le_right (η ^ 3 / 256 * δ / c) (δ / (8 * L))
    rw [← hη₁, le_div_iff₀ (by positivity)] at this; linarith
  have h3 : 0 < η₁ := by positivity
  have k1 : B * (C + 1) ^ 3 ≤ η ^ 3 / 256 * (δ * K) := by
    rw [div_le_iff₀ (by positivity)] at k1; linarith
  have k2 : 4 * B ≤ δ * K := by
    rw [div_le_iff₀ hδ] at k2; linarith
  have h1K := mul_le_mul_of_nonneg_right h1 K0.le
  have h2K := mul_le_mul_of_nonneg_right h2 K0.le
  obtain ⟨I, hI, e1, e2⟩ := dense_core (G := G) (H := M - N) (C := C) (δK := δ * K) (e1 := η₁ * K) (θ := 1 / 2) hη hη1 hC hLam hB hL
    (by norm_num) (by linarith) (by positivity) (by positivity) (by rw [← hc]; linarith) U.card U rfl (fun u hu => by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun w _ => ?_)) (hE u hu)
      rw [Matrix.sub_apply]; ring) M N (fun _ => 0) (fun _ => 0)
      ⟨hM, hN, rfl, fun _ _ => le_refl _, fun _ _ => ⟨le_refl _, by positivity⟩, fun w hw => by linarith [hd2 w hw], fun w hw => by linarith [hd1 w hw]⟩
  refine ⟨I, hI, e1, ?_⟩
  simp only [mul_zero, Real.exp_zero, sub_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at e2
  rw [one_div, inv_mul_le_iff₀ (by positivity)]; linarith
end
end LapEnergy
#print axioms LapEnergy.sparse_dense
