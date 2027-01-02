/- Limit theorem: the core inequality for a matrix whose eigenvalues are bounded by (1+ε)c. -/
import LimSpec

open Matrix Finset

universe u

namespace LapEnergy

/-- The pointwise inequality at a good vertex. `ν = x + σ`, `μ = y + π`, `h = max x y`. -/
lemma point_ineq {x y σ π η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 10) (hσ : 0 ≤ σ) (hπ : 0 ≤ π) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hC : (y + π) + (x + σ) ≤ 1 / η) (hxy : 1 - η ^ 2 ≤ x + y) (hU : x ≤ 1 - η → |x - y| < η) :
    (η ≤ 5 / 6 - π / 3 - 2 * σ → max y x ≤ 1 → 1 - (x + σ) - (y + π) / 6 ≤ (5 / 6 - π / 3 - 2 * σ) * (1 - max y x) + 4 * η) ∧
    (¬ (η ≤ 5 / 6 - π / 3 - 2 * σ ∧ max y x ≤ 1) → 1 - (x + σ) - (y + π) / 6 ≤ 4 * η) := by
  set h := max y x with hh
  have h1 : y ≤ h := le_max_left _ _
  have h2 : x ≤ h := le_max_right _ _
  -- the case x close to y
  have close : x ≤ 1 - η → 1 - (x + σ) - (y + π) / 6 ≤ (5 / 6 - π / 3 - 2 * σ) * (1 - h) + 3 * η := by
    intro hx1
    obtain ⟨a, b⟩ := abs_lt.1 (hU hx1)
    have h3 : h - η ≤ x := by rcases max_choice y x with e | e <;> rw [← hh] at e <;> linarith
    have h4 : h - η ≤ y := by rcases max_choice y x with e | e <;> rw [← hh] at e <;> linarith
    have h5 : 0 ≤ 2 * h - 1 + η ^ 2 := by linarith
    have h6 : σ + π / 6 ≤ 1 / η := by linarith
    have h7 : η ^ 2 * (σ + π / 6) ≤ η := by
      calc η ^ 2 * (σ + π / 6) ≤ η ^ 2 * (1 / η) := mul_le_mul_of_nonneg_left h6 (sq_nonneg _)
        _ = η := by field_simp
    have h8 := mul_nonneg h5 (show 0 ≤ σ + π / 6 by linarith)
    have h9 : η ^ 2 ≤ η / 10 := by nlinarith
    nlinarith
  constructor
  · intro hq h1'
    by_cases hx1 : x ≤ 1 - η
    · linarith [close hx1]
    · push Not at hx1
      have := mul_nonneg (show 0 ≤ 5 / 6 - π / 3 - 2 * σ by linarith) (show 0 ≤ 1 - h by linarith)
      linarith
  · intro hn
    by_cases hx1 : x ≤ 1 - η
    · have c := close hx1
      by_cases h1' : h ≤ 1
      · have hq : 5 / 6 - π / 3 - 2 * σ < η := by by_contra hc; push Not at hc; exact hn ⟨hc, h1'⟩
        have h0 : 0 ≤ h := hx.trans h2
        nlinarith [mul_nonneg (sub_nonneg.2 h1') (sub_nonneg.2 hq.le)]
      · push Not at h1'
        obtain ⟨a, b⟩ := abs_lt.1 (hU hx1)
        rcases max_choice y x with e | e <;> rw [← hh] at e <;> linarith
    · push Not at hx1; linarith

section Fns
/-- the four spectral pieces for the cut `K` -/
noncomputable def bp (K x : ℝ) : ℝ := if K ≤ x then x else 0
noncomputable def bn (K x : ℝ) : ℝ := if x ≤ -K then -x else 0
noncomputable def sp (K x : ℝ) : ℝ := if 0 ≤ x ∧ x < K then x else 0
noncomputable def sn (K x : ℝ) : ℝ := if x < 0 ∧ -K < x then -x else 0
variable {K : ℝ} (hK : 0 < K) (x : ℝ)
include hK
lemma bp0 : 0 ≤ bp K x := by unfold bp; split_ifs <;> linarith
lemma bn0 : 0 ≤ bn K x := by unfold bn; split_ifs <;> linarith
lemma sp0 : 0 ≤ sp K x := by unfold sp; split_ifs with h; exacts [h.1, le_refl _]
lemma sn0 : 0 ≤ sn K x := by unfold sn; split_ifs with h; exacts [by linarith [h.1], le_refl _]
lemma pieces_pos : bp K x + sp K x = max x 0 := by
  unfold bp sp
  rcases le_or_gt K x with h | h
  · rw [if_pos h, if_neg (by push Not; intro; exact h), max_eq_left (by linarith)]; ring
  · rw [if_neg (by linarith)]
    rcases le_or_gt 0 x with h0 | h0
    · rw [if_pos ⟨h0, h⟩, max_eq_left h0]; ring
    · rw [if_neg (by push Not; intro h2; linarith), max_eq_right h0.le]; ring
lemma pieces_neg : bn K x + sn K x = max (-x) 0 := by
  unfold bn sn
  rcases le_or_gt x (-K) with h | h
  · rw [if_pos h, if_neg (by push Not; intro; exact h), max_eq_left (by linarith)]; ring
  · rw [if_neg (by linarith)]
    rcases lt_or_ge x 0 with h0 | h0
    · rw [if_pos ⟨h0, h⟩, max_eq_left (by linarith)]; ring
    · rw [if_neg (by push Not; intro h2; linarith), max_eq_right (by linarith)]; ring
lemma pieces_all : (bp K x - bn K x) + (sp K x - sn K x) = x := by
  have a := pieces_pos hK x
  have b := pieces_neg hK x
  have : max x 0 - max (-x) 0 = x := by
    rcases le_total 0 x with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  linarith
lemma s_sq : (sp K x - sn K x) ^ 2 = if |x| < K then x ^ 2 else 0 := by
  unfold sp sn
  rcases le_or_gt 0 x with h0 | h0
  · rw [abs_of_nonneg h0, if_neg (show ¬ (x < 0 ∧ -K < x) by push Not; intro h2; linarith)]
    by_cases h : x < K <;> simp [h0, h]
  · rw [abs_of_neg h0, if_neg (show ¬ (0 ≤ x ∧ x < K) by push Not; intro h2; linarith)]
    by_cases h : -K < x
    · rw [if_pos ⟨h0, h⟩, if_pos (by linarith)]; ring
    · rw [if_neg (by push Not; intro _; linarith), if_neg (by linarith)]; ring
lemma b_ne : bp K x - bn K x ≠ 0 → K ≤ |x| := by
  intro h
  by_contra hc; push Not at hc
  obtain ⟨a, b⟩ := abs_lt.1 hc
  apply h; unfold bp bn; rw [if_neg (by linarith), if_neg (by linarith)]; ring
end Fns

set_option maxHeartbeats 4000000 in
/-- **The core inequality.** For every small `η` there is `c₀` such that the following holds for `c ≥ c₀`. Let all eigenvalues `λ_i`
of `diagonal p - A(G)` satisfy `|λ_i| ≤ (1 + η²/4) c` and `∑ |λ_i| ≤ 2m`, where `m ≥ |V|`, and let all but `η m` vertices have degree
at least `(1 - η²/4) c`. Then there is an independent set with at least `|V| - tr X⁻ - tr X⁺/6 - 20 η m` vertices. -/
theorem core_limit {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 10) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, c₀ ≤ c →
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ)
      (hX : (diagonal p - G.adjMatrix ℝ).IsHermitian) (m : ℝ), (Fintype.card V : ℝ) ≤ m → ∑ i, |hX.eigenvalues i| ≤ 2 * m →
      (∀ i, |hX.eigenvalues i| ≤ (1 + η ^ 2 / 4) * c) →
      ((univ.filter fun u => (G.degree u : ℝ) < (1 - η ^ 2 / 4) * c).card : ℝ) ≤ η * m →
      ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧
        (Fintype.card V : ℝ) - ∑ i, max (-hX.eigenvalues i) 0 - (∑ i, max (hX.eigenvalues i) 0) / 6 - 20 * η * m ≤ I.card := by
  -- constants
  have C1 : (1 : ℝ) ≤ 1 / η := by rw [le_div_iff₀ hη]; linarith
  obtain ⟨β, hβ, HD⟩ := sparse_dense.{u} hη (by linarith) C1
  set κ := min (η ^ 2 * β) η with hκ
  have κ0 : 0 < κ := by positivity
  have κ1 : κ ≤ η ^ 2 * β := min_le_left _ _
  have κ2 : κ ≤ η := min_le_right _ _
  set δ := κ ^ 2 / 32 with hδ
  have δ0 : 0 < δ := by positivity
  obtain ⟨η₁, hη₁, K₁, hK₁, HD⟩ := HD δ δ0
  obtain ⟨η₂, hη₂, HW⟩ := sparse_weight.{u} hη (by linarith) hη (by linarith) δ0
  set e := min (min η₁ η₂) (min (κ ^ 2 / 16) 1) with he
  have e0 : 0 < e := by positivity
  have ea : e ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have eb : e ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  have ec : e ≤ κ ^ 2 / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have ed : e ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  set ω := η * e / 3 with hω
  have ω0 : 0 < ω := by positivity
  have ω1 : ω < 1 := by rw [hω]; nlinarith
  set K0 := max K₁ (8 * (1 / η) ^ 2 / κ ^ 2) with hK0
  have K00 : 0 < K0 := lt_of_lt_of_le hK₁ (le_max_left _ _)
  obtain ⟨J, hJ⟩ := exists_nat_ge (2 / ω)
  have hJ0 : 0 < J := by
    have : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) hJ
    exact_mod_cast this
  set Km := K0 * (1 / ω) ^ J with hKm
  have Km0 : 0 < Km := by positivity
  refine ⟨2 * Km * (1 / η) / η ^ 2, by positivity, ?_⟩
  intro c hc V _ _ G _ p hX m hm hs hop hdeg
  have m0 : 0 ≤ m := (Nat.cast_nonneg _).trans hm
  have c0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  set lam := hX.eigenvalues with hlam
  obtain ⟨K, hK1, hK2, hK3⟩ := exists_cut (fun i => |lam i|) (fun i => abs_nonneg _) K00 ω0 ω1 J hJ hJ0 hs
  have Kp : 0 < K := lt_of_lt_of_le K00 hK1
  -- the pieces
  let Bp := fc hX (bp K); let Bn := fc hX (bn K); let Sp := fc hX (sp K); let Sn := fc hX (sn K)
  have hBp : Bp.PosSemidef := fc_psd hX (bp0 Kp)
  have hBn : Bn.PosSemidef := fc_psd hX (bn0 Kp)
  have hSp : Sp.PosSemidef := fc_psd hX (sp0 Kp)
  have hSn : Sn.PosSemidef := fc_psd hX (sn0 Kp)
  have hall : (Bp - Bn) + (Sp - Sn) = diagonal p - G.adjMatrix ℝ := by
    have h1 : Bp - Bn = fc hX fun x => bp K x - bn K x := (fc_sub hX _ _).symm
    have h2 : Sp - Sn = fc hX fun x => sp K x - sn K x := (fc_sub hX _ _).symm
    have h3 := fc_sub hX (fun x => x) (fun x => bp K x - bn K x)
    have h4 : (fun x => sp K x - sn K x) = fun x => x - (bp K x - bn K x) := by
      funext x; linarith [pieces_all Kp x]
    rw [h1, h2, h4, h3, fc_id]; abel
  let x : V → ℝ := fun u => Bn u u
  let y : V → ℝ := fun u => Bp u u
  let σ : V → ℝ := fun u => Sn u u
  let π : V → ℝ := fun u => Sp u u
  have x0 : ∀ u, 0 ≤ x u := fun u => diag_nn hBn u
  have y0 : ∀ u, 0 ≤ y u := fun u => diag_nn hBp u
  have σ0 : ∀ u, 0 ≤ σ u := fun u => diag_nn hSn u
  have π0 : ∀ u, 0 ≤ π u := fun u => diag_nn hSp u
  have dg : ∀ u, (y u - x u) + (π u - σ u) = p u := fun u => by
    have := congrFun (congrFun hall u) u; simpa using this
  let Es : V → V → ℝ := fun u w => Sp u w - Sn u w
  have off : ∀ u w, u ≠ w → Bn u w - Bp u w - (if G.Adj u w then 1 else 0) = Es u w := fun u w huw => by
    have := congrFun (congrFun hall u) w
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply, if_neg huw, SimpleGraph.adjMatrix_apply] at this
    simp only [Es]; linarith
  -- traces
  have tsum : ∑ u, (y u + π u) = ∑ i, max (lam i) 0 := by
    rw [Finset.sum_add_distrib]
    have a : ∑ u, y u = ∑ i, bp K (lam i) := fc_trace hX _
    have b : ∑ u, π u = ∑ i, sp K (lam i) := fc_trace hX _
    rw [a, b, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => pieces_pos Kp _
  have tsum' : ∑ u, (x u + σ u) = ∑ i, max (-lam i) 0 := by
    rw [Finset.sum_add_distrib]
    have a : ∑ u, x u = ∑ i, bn K (lam i) := fc_trace hX _
    have b : ∑ u, σ u = ∑ i, sn K (lam i) := fc_trace hX _
    rw [a, b, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => pieces_neg Kp _
  have tot : ∑ u, ((y u + π u) + (x u + σ u)) ≤ 2 * m := by
    rw [Finset.sum_add_distrib, tsum, tsum', ← Finset.sum_add_distrib]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hs
    rcases le_total 0 (lam i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
  -- rows of the small part
  have rowS : ∀ u, ∑ w, Es u w ^ 2 = ∑ i, wt hX u i * (if |lam i| < K then lam i ^ 2 else 0) := by
    intro u
    have h2 : ∀ w, Es u w = fc hX (fun x => sp K x - sn K x) u w := fun w => by rw [fc_sub]; rfl
    simp only [h2]; rw [fc_row, fc_diag]
    exact Finset.sum_congr rfl fun i _ => by rw [s_sq Kp]
  have wt1 : ∀ i, ∑ u, wt hX u i = 1 := fun i => by
    have := congrFun (congrFun (UU hX) i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    rw [← this]; exact Finset.sum_congr rfl fun u _ => by rw [conjTranspose_apply, star_trivial]; unfold wt; ring
  have frob : ∑ u, ∑ w, Es u w ^ 2 ≤ 3 * ω * K * m := by
    simp only [rowS]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, wt1, one_mul]
    have : ∀ i, (if |lam i| < K then lam i ^ 2 else 0) ≤ ω * K * |lam i| + K * (if ω * K ≤ |lam i| ∧ |lam i| < K then |lam i| else 0) := by
      intro i
      have a0 := abs_nonneg (lam i)
      have wK : 0 ≤ ω * K := by positivity
      by_cases h : |lam i| < K
      · rw [if_pos h, ← sq_abs]
        by_cases h2 : ω * K ≤ |lam i|
        · rw [if_pos ⟨h2, h⟩]; nlinarith [mul_nonneg wK a0]
        · rw [if_neg (fun h3 => h2 h3.1)]; push Not at h2; nlinarith
      · rw [if_neg h, if_neg (fun h3 => h h3.2)]; nlinarith [mul_nonneg wK a0]
    refine (Finset.sum_le_sum fun i _ => this i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_filter]
    have a := mul_le_mul_of_nonneg_left hs (show 0 ≤ ω * K by positivity)
    have b := mul_le_mul_of_nonneg_left hK3 Kp.le
    linarith
  -- good vertices
  let good : V → Prop := fun u => (y u + π u) + (x u + σ u) ≤ 1 / η ∧ ∑ w, Es u w ^ 2 ≤ e * K ∧ (1 - η ^ 2 / 4) * c ≤ G.degree u
  classical
  set V0 := univ.filter good with hV0
  have mk : ∀ (f : V → ℝ) (t : ℝ) {F : ℝ}, 0 < t → (∀ u, 0 ≤ f u) → ∑ u, f u ≤ F → ((univ.filter fun u => t < f u).card : ℝ) * t ≤ F := by
    intro f t F ht hf hF
    refine le_trans ?_ ((Finset.sum_le_univ_sum_of_nonneg (s := univ.filter fun u => t < f u) hf).trans hF)
    rw [← nsmul_eq_mul]; exact Finset.card_nsmul_le_sum _ _ _ fun u hu => (mem_filter.1 hu).2.le
  have cbad : ((univ.filter fun u => ¬ good u).card : ℝ) ≤ 4 * η * m := by
    have b1 := mk (fun u => (y u + π u) + (x u + σ u)) (1 / η) (by positivity) (fun u => by linarith [x0 u, y0 u, σ0 u, π0 u]) tot
    have b2 := mk (fun u => ∑ w, Es u w ^ 2) (e * K) (by positivity) (fun u => Finset.sum_nonneg fun _ _ => sq_nonneg _) frob
    have b1' : ((univ.filter fun u => 1 / η < (y u + π u) + (x u + σ u)).card : ℝ) ≤ 2 * η * m := by
      rw [mul_one_div, div_le_iff₀ hη] at b1; linarith
    have b2' : ((univ.filter fun u => e * K < ∑ w, Es u w ^ 2).card : ℝ) ≤ η * m := by
      have eK : 0 < e * K := by positivity
      refine le_of_mul_le_mul_right (b2.trans (le_of_eq ?_)) eK
      rw [hω]; ring
    have sub : (univ.filter fun u => ¬ good u) ⊆ ((univ.filter fun u => 1 / η < (y u + π u) + (x u + σ u)) ∪
        (univ.filter fun u => e * K < ∑ w, Es u w ^ 2)) ∪ univ.filter fun u => (G.degree u : ℝ) < (1 - η ^ 2 / 4) * c := by
      intro u hu
      have hu := (mem_filter.1 hu).2
      simp only [Finset.mem_union, mem_filter, mem_univ, true_and]
      by_contra hc
      push Not at hc
      exact hu ⟨hc.1.1, hc.1.2, hc.2⟩
    have := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have : ((univ.filter fun u => ¬ good u).card : ℝ) ≤ ((univ.filter fun u => 1 / η < (y u + π u) + (x u + σ u)).card : ℝ)
        + ((univ.filter fun u => e * K < ∑ w, Es u w ^ 2).card : ℝ) + ((univ.filter fun u => (G.degree u : ℝ) < (1 - η ^ 2 / 4) * c).card : ℝ) := by
      exact_mod_cast this
    linarith
  have gd : ∀ u ∈ V0, good u := fun u hu => (mem_filter.1 hu).2
  -- (2.8)
  have hxy : ∀ u ∈ V0, 1 - η ^ 2 ≤ x u + y u := by
    intro u hu
    obtain ⟨g1, -, g3⟩ := gd u hu
    have s1 : (G.degree u : ℝ) ≤ ∑ i, wt hX u i * lam i ^ 2 := by
      have h1 := fc_row hX (fun x => x) u
      rw [fc_id, fc_diag] at h1
      rw [← h1, ← SimpleGraph.card_neighborFinset_eq_degree, ← mul_one (((G.neighborFinset u).card : ℕ) : ℝ), ← nsmul_eq_mul]
      refine (Finset.card_nsmul_le_sum (G.neighborFinset u) (fun w => (diagonal p - G.adjMatrix ℝ) u w ^ 2) 1 fun w hw => ?_).trans
        (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)
      have hw : G.Adj u w := by simpa using hw
      simp [Matrix.diagonal_apply, hw.ne, hw]
    have s2 : ∑ i, wt hX u i * lam i ^ 2 ≤ (1 + η ^ 2 / 4) * c * (x u + y u) + K * (π u + σ u) := by
      have ex : x u = ∑ i, wt hX u i * bn K (lam i) := fc_diag hX _ u
      have ey : y u = ∑ i, wt hX u i * bp K (lam i) := fc_diag hX _ u
      have eσ : σ u = ∑ i, wt hX u i * sn K (lam i) := fc_diag hX _ u
      have eπ : π u = ∑ i, wt hX u i * sp K (lam i) := fc_diag hX _ u
      rw [ex, ey, eσ, eπ, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have w0 := wt_nonneg hX u i
      have ho := hop i
      have a0 := abs_nonneg (lam i)
      have : lam i ^ 2 ≤ (1 + η ^ 2 / 4) * c * (bn K (lam i) + bp K (lam i)) + K * (sp K (lam i) + sn K (lam i)) := by
        have p1 := pieces_pos Kp (lam i)
        have p2 := pieces_neg Kp (lam i)
        have p3 : max (lam i) 0 + max (-lam i) 0 = |lam i| := by
          rcases le_total 0 (lam i) with h | h
          · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
          · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
        rw [← sq_abs]
        by_cases h : K ≤ |lam i|
        · have z : sp K (lam i) + sn K (lam i) = 0 := by
            unfold sp sn
            rcases le_total 0 (lam i) with h0 | h0
            · rw [abs_of_nonneg h0] at h
              rw [if_neg (by push Not; intro _; exact h), if_neg (by push Not; intro h2; linarith)]; ring
            · rw [abs_of_nonpos h0] at h
              rw [if_neg (by push Not; intro h2; linarith), if_neg (by push Not; intro _; linarith)]; ring
          have : bn K (lam i) + bp K (lam i) = |lam i| := by linarith
          rw [z, this]; nlinarith
        · push Not at h
          have z : bn K (lam i) + bp K (lam i) = 0 := by
            obtain ⟨h1, h2⟩ := abs_lt.1 h
            unfold bn bp; rw [if_neg (by linarith), if_neg (by linarith)]; ring
          have : sp K (lam i) + sn K (lam i) = |lam i| := by linarith
          rw [z, this]; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this w0]
    have s3 : K * (π u + σ u) ≤ η ^ 2 / 2 * c := by
      have h1 : π u + σ u ≤ 1 / η := by linarith [x0 u, y0 u]
      have h2 : K * (π u + σ u) ≤ Km * (1 / η) := mul_le_mul hK2 h1 (by linarith [π0 u, σ0 u]) Km0.le
      rw [div_le_iff₀ (by positivity)] at hc
      linarith
    have s4 : (1 - η ^ 2 / 4 - η ^ 2 / 2) * c ≤ (1 + η ^ 2 / 4) * (x u + y u) * c := by linarith
    have s5 := le_of_mul_le_mul_right s4 c0
    by_contra hh; push Not at hh
    have : (1 + η ^ 2 / 4) * (x u + y u) < (1 + η ^ 2 / 4) * (1 - η ^ 2) := mul_lt_mul_of_pos_left hh (by positivity)
    nlinarith [sq_nonneg η, sq_nonneg (η ^ 2)]
  -- L3
  have cV : ∀ T : Finset V, (T.card : ℝ) ≤ m := fun T => le_trans (by exact_mod_cast T.card_le_univ) hm
  have L3 : ∀ I ⊆ V0, ordE G I ≤ 2 * (δ * K) * m → ∃ P Q : Matrix V V ℝ, P.PosSemidef ∧ Q.PosSemidef ∧ P - Q = msk I (Bp - Bn) ∧
      P.trace + Q.trace ≤ κ * m := by
    intro I hI hord
    have rk1 : ((Bp - Bn).rank : ℝ) ≤ 2 * m / K := by
      have h1 : Bp - Bn = fc hX fun x => bp K x - bn K x := (fc_sub hX _ _).symm
      rw [h1, le_div_iff₀ Kp]
      refine le_trans ?_ hs
      have h2 : ((fc hX fun x => bp K x - bn K x).rank : ℝ) ≤ ((univ.filter fun i => bp K (lam i) - bn K (lam i) ≠ 0).card : ℝ) := by
        exact_mod_cast fc_rank hX _
      refine (mul_le_mul_of_nonneg_right h2 Kp.le).trans ?_
      rw [← nsmul_eq_mul]
      exact (Finset.card_nsmul_le_sum _ (fun i => |lam i|) _ fun i hi => b_ne Kp _ (mem_filter.1 hi).2).trans
        (Finset.sum_le_univ_sum_of_nonneg fun i => abs_nonneg _)
    have F1 : ∑ u ∈ I, ∑ w ∈ I, (Bp - Bn) u w ^ 2 ≤ ((1 / η) ^ 2 + 4 * (δ * K) + 2 * (e * K)) * m := by
      have h1 : ∀ u ∈ I, ∑ w ∈ I, (Bp - Bn) u w ^ 2 ≤ (1 / η) ^ 2 + 2 * ((G.neighborFinset u ∩ I).card : ℝ) + 2 * (e * K) := by
        intro u hu
        obtain ⟨g1, g2, -⟩ := gd u (hI hu)
        rw [← Finset.add_sum_erase _ _ hu]
        have a : (Bp - Bn) u u ^ 2 ≤ (1 / η) ^ 2 := by
          have h1 : (Bp - Bn) u u = y u - x u := rfl
          rw [h1]; exact sq_le_sq' (by linarith [x0 u, y0 u, σ0 u, π0 u]) (by linarith [x0 u, y0 u, σ0 u, π0 u])
        have b : ∑ w ∈ I.erase u, (Bp - Bn) u w ^ 2 ≤ ∑ w ∈ I, 2 * (if w ∈ G.neighborFinset u then (1 : ℝ) else 0) + ∑ w, 2 * Es u w ^ 2 := by
          have b1 : ∀ w ∈ I.erase u, (Bp - Bn) u w ^ 2 ≤ 2 * (if w ∈ G.neighborFinset u then (1 : ℝ) else 0) + 2 * Es u w ^ 2 := by
            intro w hw
            have := off u w (Finset.mem_erase.1 hw).1.symm
            have h1 : (Bp - Bn) u w = -((if G.Adj u w then 1 else 0) + Es u w) := by rw [Matrix.sub_apply]; linarith
            rw [h1]; simp only [SimpleGraph.mem_neighborFinset]
            split_ifs
            · nlinarith [sq_nonneg (1 - Es u w)]
            · nlinarith [sq_nonneg (Es u w)]
          refine (Finset.sum_le_sum b1).trans ?_
          rw [Finset.sum_add_distrib]
          refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by split_ifs <;> norm_num)
            (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity)
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.inter_comm] at b
        linarith
      refine (Finset.sum_le_sum h1).trans ?_
      have h2 : ∑ u ∈ I, ((1 / η) ^ 2 + 2 * ((G.neighborFinset u ∩ I).card : ℝ) + 2 * (e * K))
          = I.card * ((1 / η) ^ 2 + 2 * (e * K)) + 2 * ordE G I := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ordE]; ring
      rw [h2]
      have := mul_le_mul_of_nonneg_right (cV I) (show 0 ≤ (1 / η) ^ 2 + 2 * (e * K) by positivity)
      linarith
    obtain ⟨P, Q, hP, hQ, hPQ, ht⟩ := sparse_trace (H := Bp - Bn) (fun u w => by
      rw [Matrix.sub_apply, Matrix.sub_apply, symm_apply hBp u w, symm_apply hBn u w]) I rk1 F1
    refine ⟨P, Q, hP, hQ, hPQ, ht.trans ?_⟩
    rw [Real.sqrt_le_left (by positivity)]
    have k1 : 8 * (1 / η) ^ 2 ≤ κ ^ 2 * K := by
      have := (le_max_right K₁ (8 * (1 / η) ^ 2 / κ ^ 2)).trans hK1
      rw [div_le_iff₀ (by positivity)] at this; linarith
    have k2 : 2 * m / K * (((1 / η) ^ 2 + 4 * (δ * K) + 2 * (e * K)) * m) = (2 * (1 / η) ^ 2 / K + 8 * δ + 4 * e) * m ^ 2 := by
      field_simp; ring
    have k3 : 2 * (1 / η) ^ 2 / K ≤ κ ^ 2 / 4 := by rw [div_le_iff₀ Kp]; linarith
    rw [k2, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [hδ]; linarith
  -- rows of E on subsets
  have rowE : ∀ (e' : ℝ), e ≤ e' → ∀ T ⊆ V0, ∀ u ∈ T, ∑ w ∈ T.erase u, (Bn u w - Bp u w - if G.Adj u w then 1 else 0) ^ 2 ≤ e' * K := by
    intro e' hee T hT u hu
    have h1 : ∑ w ∈ T.erase u, (Bn u w - Bp u w - if G.Adj u w then 1 else 0) ^ 2 = ∑ w ∈ T.erase u, Es u w ^ 2 :=
      Finset.sum_congr rfl fun w hw => by rw [off u w (Finset.mem_erase.1 hw).1.symm]
    rw [h1]
    exact (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans ((gd u (hT hu)).2.1.trans (mul_le_mul_of_nonneg_right hee Kp.le))
  -- Corollary 4'
  set U := V0.filter fun u => x u ≤ 1 - η ∧ η ≤ |x u - y u| with hU
  have UV : U ⊆ V0 := Finset.filter_subset _ _
  have cU : (U.card : ℝ) ≤ η * m := by
    obtain ⟨I, hI, h1, h2⟩ := HD K ((le_max_left _ _).trans hK1) V G Bp Bn U hBp hBn (fun u hu => (mem_filter.1 hu).2.1)
      (fun u hu => by have := (gd u (UV hu)).1; show y u ≤ _; linarith [x0 u, σ0 u, π0 u]) (rowE _ ea U UV)
    obtain ⟨P, Q, hP, hQ, hPQ, ht⟩ := L3 I (hI.trans UV) (h1.trans (mul_le_mul_of_nonneg_left (cV U) (by positivity)))
    have h3 : (I.card : ℝ) * η ≤ κ * m := by
      refine le_trans ?_ ht
      have : ∀ u ∈ I, η ≤ P u u + Q u u := fun u hu => by
        have hu' := (mem_filter.1 (hI hu)).2.2
        have h4 := congrFun (congrFun hPQ u) u
        simp only [msk, Matrix.sub_apply, Matrix.of_apply, hu, and_self, if_true] at h4
        have h5 : P u u - Q u u = y u - x u := h4
        refine hu'.trans (abs_le.2 ⟨?_, ?_⟩) <;> linarith [diag_nn hP u, diag_nn hQ u]
      rw [← nsmul_eq_mul]
      refine (Finset.card_nsmul_le_sum _ _ _ this).trans ((Finset.sum_le_univ_sum_of_nonneg fun u => add_nonneg (diag_nn hP u) (diag_nn hQ u)).trans
        (le_of_eq (by rw [Finset.sum_add_distrib]; rfl)))
    have h4 : β * U.card * η ≤ η ^ 2 * β * m := (mul_le_mul_of_nonneg_right h2 hη.le).trans (h3.trans (mul_le_mul_of_nonneg_right κ1 m0))
    refine le_of_mul_le_mul_left (?_ : (β * η) * U.card ≤ (β * η) * (η * m)) (by positivity)
    linarith
  -- the weight
  let q : V → ℝ := fun u => 5 / 6 - π u / 3 - 2 * σ u
  set S := V0.filter fun u => u ∉ U ∧ η ≤ q u ∧ max (y u) (x u) ≤ 1 with hS
  have SV : S ⊆ V0 := Finset.filter_subset _ _
  obtain ⟨I, hI, h1, h2⟩ := HW K Kp V G Bp Bn S q hBp hBn (fun u hu => ⟨(mem_filter.1 hu).2.2.1, by
    simp only [q]; linarith [π0 u, σ0 u]⟩) (rowE _ eb S SV)
  obtain ⟨P, Q, hP, hQ, hPQ, ht⟩ := L3 I (hI.trans SV) (h1.trans (mul_le_mul_of_nonneg_left (cV S) (by positivity)))
  -- Lemma B on the graph induced on I
  obtain ⟨M', N', hP', ht'⟩ := exists_pair_induced (G := G) (p := p) I (hSp.add hP) (hSn.add hQ) (by
    intro a ha b hb
    have h4 := congrFun (congrFun hPQ a) b
    simp only [msk, Matrix.sub_apply, Matrix.of_apply, ha, hb, and_self, if_true] at h4
    rw [← hall]; simp only [Matrix.add_apply, Matrix.sub_apply]; linarith)
  obtain ⟨J', hJ', hb⟩ := lemmaB_core _ _ _ _ rfl M' N' hP'
  obtain ⟨I', hI', hc'⟩ := lift_indep I ∅ (by simp) (by simp) (by simp) hJ'
  refine ⟨I', hI', ?_⟩
  rw [hc', Finset.card_empty, zero_add]
  have e1 : M'.trace - N'.trace = ∑ u ∈ I, p u := by
    rw [← Finset.sum_coe_sort I, ← Matrix.trace_sub]; exact Finset.sum_congr rfl fun u _ => hP'.diag u
  have e4 : ∑ u, (1 / 6 + M' u u / 3 + 2 * N' u u) = I.card / 6 + M'.trace / 3 + 2 * N'.trace := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, Matrix.trace,
      Matrix.diag_apply, Finset.card_univ, Fintype.card_coe]; ring
  rw [e4, Fintype.card_coe] at hb
  have PI : ∀ {R : Matrix V V ℝ}, R.PosSemidef → ∑ u ∈ I, R u u ≤ R.trace := fun hR => Finset.sum_le_univ_sum_of_nonneg fun u => diag_nn hR u
  have t1 : M'.trace ≤ ∑ u ∈ I, π u + ∑ u ∈ I, P u u := ht'.trans (le_of_eq (by rw [← Finset.sum_add_distrib]; rfl))
  have e5 : ∑ u ∈ I, π u + ∑ u ∈ I, P u u - (∑ u ∈ I, σ u + ∑ u ∈ I, Q u u) = ∑ u ∈ I, p u := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have h4 := congrFun (congrFun hPQ u) u
    simp only [msk, Matrix.sub_apply, Matrix.of_apply, hu, and_self, if_true] at h4
    have h5 : P u u - Q u u = y u - x u := h4
    linarith [dg u]
  have hPt := PI hP
  have hQt := PI hQ
  have tP : 0 ≤ P.trace := (Finset.sum_nonneg fun u _ => diag_nn hP u).trans hPt
  have tQ : 0 ≤ Q.trace := (Finset.sum_nonneg fun u _ => diag_nn hQ u).trans hQt
  have hq : ∑ u ∈ I, q u = 5 / 6 * I.card - (∑ u ∈ I, π u) / 3 - 2 * ∑ u ∈ I, σ u := by
    simp only [q, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]; ring
  have r1 : ∑ u ∈ I, q u - 7 / 3 * (κ * m) ≤ J'.card := by rw [hq]; linarith
  -- pointwise
  have pw : ∀ u, 1 - (x u + σ u) - (y u + π u) / 6 ≤ (if u ∈ S then q u * (1 - max (y u) (x u)) else 0) + 4 * η
      + (if ¬ good u then 1 else 0) + (if u ∈ U then 1 else 0) := by
    intro u
    by_cases hg : good u
    · have hu0 : u ∈ V0 := mem_filter.2 ⟨mem_univ _, hg⟩
      rw [if_neg (not_not.2 hg)]
      by_cases huU : u ∈ U
      · rw [if_pos huU, if_neg (fun h => (mem_filter.1 h).2.1 huU)]; linarith [x0 u, y0 u, σ0 u, π0 u]
      · rw [if_neg huU]
        have := point_ineq hη hη1 (σ0 u) (π0 u) (x0 u) (y0 u) hg.1 (hxy u hu0) (fun hx1 => by
          by_contra hc; push Not at hc; exact huU (mem_filter.2 ⟨hu0, hx1, hc⟩))
        by_cases hS' : η ≤ q u ∧ max (y u) (x u) ≤ 1
        · rw [if_pos (mem_filter.2 ⟨hu0, huU, hS'.1, hS'.2⟩)]
          have h9 : _ ≤ q u * (1 - max (y u) (x u)) + 4 * η := this.1 hS'.1 hS'.2
          linarith
        · rw [if_neg (fun h => hS' (mem_filter.1 h).2.2)]; linarith [this.2 hS']
    · have : u ∉ S := fun h => hg (gd u (SV h))
      rw [if_pos hg, if_neg this]
      have : (0 : ℝ) ≤ if u ∈ U then 1 else 0 := by split_ifs <;> norm_num
      linarith [x0 u, y0 u, σ0 u, π0 u]
  have spw := Finset.sum_le_sum fun u (_ : u ∈ (univ : Finset V)) => pw u
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_univ, Finset.sum_boole, ← Finset.sum_div] at spw tsum tsum'
  -- the error term of the second lemma
  have qh : ∑ u ∈ S, q u * max (Bp u u) (Bn u u) ≤ m := by
    refine le_trans (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun u hu => ?_) (by simpa using cV S)
    have hu := (mem_filter.1 hu).2.2
    have : max (Bp u u) (Bn u u) ≤ 1 := hu.2
    have q0 : 0 ≤ q u := hη.le.trans hu.1
    have q1 : q u ≤ 1 := by simp only [q]; linarith [π0 u, σ0 u]
    calc _ ≤ 1 * 1 := mul_le_mul q1 this ((x0 u).trans (le_max_right _ _)) zero_le_one
      _ = 1 := one_mul 1
  have h2' : ∑ u ∈ S, q u * (1 - max (y u) (x u)) - η * m ≤ ∑ u ∈ I, q u := by
    have := mul_le_mul_of_nonneg_left qh hη.le
    exact le_trans (sub_le_sub_left this _) h2
  have cm := mul_le_mul_of_nonneg_left hm (show 0 ≤ 4 * η by positivity)
  have km := mul_le_mul_of_nonneg_right κ2 m0
  have em := mul_nonneg hη.le m0
  linarith
end LapEnergy
#print axioms LapEnergy.core_limit
