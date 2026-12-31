/- Limit theorem, second sparse-set lemma: a sparse set of large weight. -/
import LimDense

open Matrix Finset

universe u

namespace LapEnergy

section
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- `M` with all entries outside `T × T` replaced by 0 -/
def msk (T : Finset V) (M : Matrix V V ℝ) : Matrix V V ℝ := Matrix.of fun u w => if u ∈ T ∧ w ∈ T then M u w else 0

lemma msk_psd (T : Finset V) {M : Matrix V V ℝ} (h : M.PosSemidef) : (msk T M).PosSemidef := by
  have := h.conjTranspose_mul_mul_same (diagonal fun u => if u ∈ T then (1 : ℝ) else 0)
  convert this using 1
  ext u w
  rw [diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases a : u ∈ T <;> by_cases b : w ∈ T <;> simp [msk, a, b]

lemma msk_trace (T : Finset V) (M : Matrix V V ℝ) : (msk T M).trace = ∑ u ∈ T, M u u := by
  simp only [msk, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, and_self, Finset.sum_ite_mem, Finset.univ_inter]
end

/-- the elementary inequality for a neighbour; `k = κ²`, `P² ≤ m` -/
lemma elemW {m a b κ P : ℝ} (hκ : 0 < κ) (hP : 0 ≤ P) (h1 : P ^ 2 ≤ m) (h2 : a ^ 2 ≤ m * κ ^ 2) (h3 : b ^ 2 ≤ m * κ ^ 2) :
    P * ((b - a) / κ) ≤ m - a * b / κ ^ 2 ∧ (b - a) ^ 2 / (2 * κ ^ 2) ≤ m - a * b / κ ^ 2 := by
  obtain ⟨α, rfl⟩ : ∃ α, a = κ * α := ⟨a / κ, by field_simp⟩
  obtain ⟨β, rfl⟩ : ∃ β, b = κ * β := ⟨b / κ, by field_simp⟩
  have k2 : 0 < κ ^ 2 := by positivity
  have h2 : α ^ 2 ≤ m := by
    have : (κ * α) ^ 2 = α ^ 2 * κ ^ 2 := by ring
    rw [this] at h2; exact le_of_mul_le_mul_right h2 k2
  have h3 : β ^ 2 ≤ m := by
    have : (κ * β) ^ 2 = β ^ 2 * κ ^ 2 := by ring
    rw [this] at h3; exact le_of_mul_le_mul_right h3 k2
  have e1 : (κ * β - κ * α) / κ = β - α := by field_simp
  have e2 : κ * α * (κ * β) / κ ^ 2 = α * β := by field_simp
  have e3 : (κ * β - κ * α) ^ 2 / (2 * κ ^ 2) = (β - α) ^ 2 / 2 := by field_simp
  rw [e1, e2, e3]
  constructor
  · rcases le_total 0 (β - α) with h | h
    · rcases le_total P β with hb | hb
      · nlinarith [mul_nonneg (sub_nonneg.2 hb) h]
      · rcases le_total P (-α) with ha | ha
        · nlinarith [mul_nonneg (sub_nonneg.2 ha) h]
        · nlinarith [mul_nonneg (sub_nonneg.2 hb) (show 0 ≤ P + α by linarith)]
    · nlinarith [mul_nonneg hP (show 0 ≤ α - β by linarith), sq_nonneg (α - β)]
  · linarith

section
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- the scaled matrix `-√g_u √g_w Z_uw` on `S` -/
noncomputable def HS (Z : Matrix V V ℝ) (g : V → ℝ) (S : Finset V) : Matrix V V ℝ :=
  Matrix.of fun u w => if u ∈ S ∧ w ∈ S then -(√(g u) * √(g w) * Z u w) else 0

set_option maxHeartbeats 2000000 in
/-- the drop of the trace when `N[v]` is deleted -/
lemma dropW {Z : Matrix V V ℝ} {g : V → ℝ} {S : Finset V} {M N : Matrix V V ℝ} {θ e1 G0 : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 4)
    (hM : M.PosSemidef) (hN : N.PosSemidef) (hMN : M * N = 0) (hH : M - N = HS Z g S) (hZ0 : ∀ u, Z u u = 0)
    (hg : ∀ u ∈ S, 0 < g u ∧ g u ≤ 1) {v : V} (hv : v ∈ S) (hmin : ∀ u ∈ S, M v v / g v ≤ M u u / g u)
    (hE : ∑ w ∈ S.erase v, (Z v w - if G.Adj v w then 1 else 0) ^ 2 ≤ e1) (hZs : ∀ u w, Z u w = Z w u)
    (hG0 : G0 = ∑ u ∈ G.neighborFinset v ∩ S, g u) (hcard : e1 < ((G.neighborFinset v ∩ S).card : ℝ)) (h7 : 7 / θ * e1 ≤ θ * G0) :
    ∃ P Q : Matrix V V ℝ, P.PosSemidef ∧ Q.PosSemidef ∧ P - Q = HS Z g (S.filter fun w => w ≠ v ∧ ¬ G.Adj v w) ∧
      P.trace + (1 - 4 * θ) * G0 ≤ M.trace := by
  set T := S.filter fun w => w ≠ v ∧ ¬ G.Adj v w with hT
  set Nv := G.neighborFinset v ∩ S with hNv
  have TS : T ⊆ S := Finset.filter_subset _ _
  have NS : Nv ⊆ S := Finset.inter_subset_right
  have M0 := fun w => diag_nn hM w
  have ent : ∀ u w, M u w - N u w = HS Z g S u w := fun u w => by rw [← hH]; rfl
  have dg : ∀ u, N u u = M u u := fun u => by
    have := ent u u; simp only [HS, Matrix.of_apply, hZ0, mul_zero, neg_zero, ite_self] at this; linarith
  set k := M v v with hk
  let a : V → ℝ := fun u => M u v
  let b : V → ℝ := fun u => N u v
  have rv : 0 < √(g v) := Real.sqrt_pos.2 (hg v hv).1
  have sq : ∀ u ∈ S, √(g u) ^ 2 = g u := fun u hu => Real.sq_sqrt (hg u hu).1.le
  have eS : ∀ u ∈ S, b u - a u = √(g u) * √(g v) * Z v u := fun u hu => by
    have := ent u v; simp only [HS, Matrix.of_apply, hu, hv, and_self, if_true] at this
    simp only [a, b]; rw [hZs v u]; linarith
  have eo : ∀ u ∉ S, b u = a u := fun u hu => by
    have := ent u v; simp only [HS, Matrix.of_apply, hu, false_and, if_false] at this
    simp only [a, b]; linarith
  have ma : ∀ u, a u ^ 2 ≤ M u u * k := fun u => minor hM u v
  have mb : ∀ u, b u ^ 2 ≤ M u u * k := fun u => by have := minor hN u v; rwa [dg, dg] at this
  have e10 : 0 ≤ e1 := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hE
  -- k > 0
  have kpos : 0 < k := by
    rcases (M0 v).eq_or_lt with h0 | h0
    · exfalso
      have az : ∀ u, a u = 0 := fun u => by have := ma u; rw [hk, ← h0, mul_zero] at this; nlinarith [sq_nonneg (a u)]
      have bz : ∀ u, b u = 0 := fun u => by have := mb u; rw [hk, ← h0, mul_zero] at this; nlinarith [sq_nonneg (b u)]
      have : (Nv.card : ℝ) ≤ e1 := by
        refine le_trans ?_ hE
        rw [← mul_one ((Nv.card : ℕ) : ℝ), ← nsmul_eq_mul]
        refine (Finset.card_nsmul_le_sum Nv (fun w => (Z v w - if G.Adj v w then 1 else 0) ^ 2) 1 fun w hw => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun _ _ _ => sq_nonneg _)
        · have hwS := NS hw
          have hvw : G.Adj v w := by simpa using (mem_inter.1 hw).1
          have h1 := eS w hwS
          rw [az, bz, sub_zero] at h1
          have : 0 < √(g w) * √(g v) := mul_pos (Real.sqrt_pos.2 (hg w hwS).1) rv
          have : Z v w = 0 := by rcases mul_eq_zero.1 h1.symm with h | h; exacts [absurd h this.ne', h]
          rw [this, if_pos hvw]; norm_num
        · refine Finset.mem_erase.2 ⟨?_, NS hw⟩
          rintro rfl; simp [hNv] at hw
      linarith
    · exact h0
  set h := k / g v with hh
  have hpos : 0 < h := div_pos kpos (hg v hv).1
  have khg : k = g v * h := by rw [hh]; field_simp [(hg v hv).1.ne']
  -- E
  let ε : V → ℝ := fun w => Z v w - if G.Adj v w then 1 else 0
  have eT : ∀ u ∈ T, (b u - a u) ^ 2 ≤ g v * ε u ^ 2 := fun u hu => by
    rw [eS u (TS hu)]
    have hn : ¬ G.Adj v u := (mem_filter.1 hu).2.2
    have : (√(g u) * √(g v) * Z v u) ^ 2 = g u * (g v * ε u ^ 2) := by
      simp only [ε, if_neg hn, sub_zero]; rw [mul_pow, mul_pow, sq u (TS hu), sq v hv]; ring
    rw [this]
    exact mul_le_of_le_one_left (mul_nonneg (hg v hv).1.le (sq_nonneg _)) (hg u (TS hu)).2
  set e2 := ∑ u ∈ T, (b u - a u) ^ 2 with he2
  have vT : v ∉ T := by simp [hT]
  have vN : v ∉ Nv := by simp [hNv]
  have dj : Disjoint Nv T := by
    rw [Finset.disjoint_left]; intro w hw hw'
    exact (mem_filter.1 hw').2.2 (by simpa using (mem_inter.1 hw).1)
  have dec : S = insert v (Nv ∪ T) := by
    ext w; simp only [hNv, hT, Finset.mem_insert, Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    constructor
    · intro hw; by_cases h1 : w = v
      · exact Or.inl h1
      · by_cases h2 : G.Adj v w
        · exact Or.inr (Or.inl ⟨h2, hw⟩)
        · exact Or.inr (Or.inr ⟨hw, h1, h2⟩)
    · rintro (rfl | ⟨_, h⟩ | ⟨h, _⟩) <;> assumption
  have vNT : v ∉ Nv ∪ T := by simp [vN, vT]
  have spl : ∀ f : V → ℝ, ∑ u, f u = f v + (∑ u ∈ Nv, f u + ∑ u ∈ T, f u) + ∑ u ∈ Sᶜ, f u := fun f => by
    rw [← Finset.sum_add_sum_compl S f]; congr 1
    conv_lhs => rw [dec]
    rw [Finset.sum_insert vNT, Finset.sum_union dj]
  have hEall : ∑ u ∈ Nv ∪ T, ε u ^ 2 ≤ e1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => Finset.mem_erase.2 ⟨fun hh' => vNT (by rw [← hh']; exact hw), by rw [dec]; exact Finset.mem_insert_of_mem hw⟩)
      fun _ _ _ => sq_nonneg _).trans hE
  rw [Finset.sum_union dj] at hEall
  have EN0 : 0 ≤ ∑ u ∈ Nv, ε u ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ET0 : 0 ≤ ∑ u ∈ T, ε u ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he2h : e2 / k ≤ (∑ u ∈ T, ε u ^ 2) / h := by
    rw [khg, div_le_div_iff₀ (mul_pos (hg v hv).1 hpos) hpos]
    have : e2 ≤ g v * ∑ u ∈ T, ε u ^ 2 := by rw [Finset.mul_sum]; exact Finset.sum_le_sum eT
    nlinarith
  -- the row identity
  have row : k ^ 2 + ∑ u ∈ Nv, a u * b u + ∑ u ∈ T, a u * b u + ∑ u ∈ Sᶜ, a u ^ 2 = 0 := by
    have h0 := congrFun (congrFun hMN v) v
    rw [Matrix.mul_apply, spl] at h0
    have e1 : ∀ u, M v u * N u v = a u * b u := fun u => by simp only [a, b]; rw [symm_apply hM v u]
    simp only [e1, Matrix.zero_apply] at h0
    have e2 : ∑ u ∈ Sᶜ, a u * b u = ∑ u ∈ Sᶜ, a u ^ 2 := Finset.sum_congr rfl fun u hu => by rw [eo u (Finset.mem_compl.1 hu)]; ring
    have e3 : a v * b v = k ^ 2 := by simp only [a, b]; rw [dg]; ring
    rw [e2, e3] at h0; linarith
  -- the new matrices
  let P0 : Matrix V V ℝ := (M - Matrix.of fun u w => M u v * M w v / k) + (θ / k) • rk a + (1 / (θ * k)) • rk (fun u => b u - a u)
  let Q0 : Matrix V V ℝ := (N - Matrix.of fun u w => N u v * N w v / k) + (1 / (θ * k)) • rk (fun u => θ * a u + (b u - a u)) + (1 / k) • rk (fun u => b u - a u)
  have hP0 : P0.PosSemidef := ((psd_sub hM v kpos (le_refl _)).add ((rk_psd _).smul (by positivity))).add ((rk_psd _).smul (by positivity))
  have hQ0 : Q0.PosSemidef := ((psd_sub hN v kpos (dg v).le).add ((rk_psd _).smul (by positivity))).add ((rk_psd _).smul (by positivity))
  refine ⟨msk T P0, msk T Q0, msk_psd T hP0, msk_psd T hQ0, ?_, ?_⟩
  · ext u w
    simp only [msk, HS, Matrix.sub_apply, Matrix.of_apply]
    by_cases hu : u ∈ T ∧ w ∈ T
    · have := ent u w
      simp only [HS, Matrix.of_apply, TS hu.1, TS hu.2, and_self, if_true] at this
      simp only [if_pos hu, P0, Q0, rk, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      rw [← this]; simp only [a, b]
      field_simp; ring
    · simp [if_neg hu]
  -- the trace
  rw [msk_trace]
  have tP : ∑ u ∈ T, P0 u u = ∑ u ∈ T, M u u - (1 - θ) * (∑ u ∈ T, a u ^ 2) / k + e2 / (θ * k) := by
    rw [he2, Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [P0, rk, a, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    field_simp; ring
  rw [tP]
  have trM : M.trace = k + (∑ u ∈ Nv, M u u + ∑ u ∈ T, M u u) + ∑ u ∈ Sᶜ, M u u := spl fun u => M u u
  rw [trM]
  set q := (1 - θ) / (1 + θ) with hq
  have q0 : 1 - 2 * θ ≤ q := by rw [hq, le_div_iff₀ (by linarith)]; nlinarith
  have q1 : q ≤ 1 := by rw [hq, div_le_one (by linarith)]; linarith
  have qp : 0 < q := by linarith
  -- lower bound for the sum of a² on T
  have A2 : q * (-k ^ 2 - ∑ u ∈ Nv, a u * b u - ∑ u ∈ Sᶜ, a u ^ 2 - e2 / (4 * θ)) ≤ (1 - θ) * ∑ u ∈ T, a u ^ 2 := by
    have c1 : ∑ u ∈ T, a u * b u ≤ (1 + θ) * ∑ u ∈ T, a u ^ 2 + e2 / (4 * θ) := by
      rw [he2, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      have : 0 ≤ (2 * θ * a u - (b u - a u)) ^ 2 / (4 * θ) := by positivity
      have e : (2 * θ * a u - (b u - a u)) ^ 2 / (4 * θ) = (1 + θ) * a u ^ 2 + (b u - a u) ^ 2 / (4 * θ) - a u * b u := by field_simp; ring
      linarith
    have c2 : -k ^ 2 - ∑ u ∈ Nv, a u * b u - ∑ u ∈ Sᶜ, a u ^ 2 - e2 / (4 * θ) ≤ (1 + θ) * ∑ u ∈ T, a u ^ 2 := by linarith
    calc _ ≤ q * ((1 + θ) * ∑ u ∈ T, a u ^ 2) := mul_le_mul_of_nonneg_left c2 qp.le
      _ = _ := by rw [hq]; field_simp
  have Oo : ∑ u ∈ Sᶜ, a u ^ 2 ≤ k * ∑ u ∈ Sᶜ, M u u := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun u _ => by linarith [ma u]
  set O := ∑ u ∈ Sᶜ, M u u with hO
  have O0 : 0 ≤ O := Finset.sum_nonneg fun u _ => M0 u
  set X := ∑ u ∈ Nv, (M u u - a u * b u / k) with hX
  have eX : X = ∑ u ∈ Nv, M u u - (∑ u ∈ Nv, a u * b u) / k := by rw [hX, Finset.sum_sub_distrib, Finset.sum_div]
  have N0 : 0 ≤ ∑ u ∈ Nv, M u u := Finset.sum_nonneg fun u _ => M0 u
  have e20 : 0 ≤ e2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have drop : q * X - 5 / (4 * θ) * (e2 / k) ≤ k + ∑ u ∈ Nv, M u u + O + (1 - θ) * (∑ u ∈ T, a u ^ 2) / k - e2 / (θ * k) := by
    have A3 := div_le_div_of_nonneg_right A2 kpos.le
    have e3 : q * (-k ^ 2 - ∑ u ∈ Nv, a u * b u - ∑ u ∈ Sᶜ, a u ^ 2 - e2 / (4 * θ)) / k
        = - q * k - q * ((∑ u ∈ Nv, a u * b u) / k) - q * ((∑ u ∈ Sᶜ, a u ^ 2) / k) - q * (e2 / k) / (4 * θ) := by field_simp
    have O2 : (∑ u ∈ Sᶜ, a u ^ 2) / k ≤ O := by rw [div_le_iff₀ kpos]; linarith
    have O3 := mul_le_mul_of_nonneg_left O2 qp.le
    have O4 := mul_le_mul_of_nonneg_right q1 O0
    have O5 := mul_le_mul_of_nonneg_right q1 kpos.le
    have O6 := mul_le_mul_of_nonneg_right q1 N0
    have w0 : 0 ≤ e2 / k := div_nonneg e20 kpos.le
    have O7 : q * (e2 / k) / (4 * θ) ≤ (e2 / k) / (4 * θ) := div_le_div_of_nonneg_right (mul_le_of_le_one_left w0 q1) (by positivity)
    have e4 : e2 / (θ * k) = (e2 / k) / θ := by field_simp
    have e5 : 5 / (4 * θ) * (e2 / k) = (e2 / k) / (4 * θ) + (e2 / k) / θ := by field_simp; ring
    rw [e3] at A3
    rw [e4, e5, eX, mul_sub]
    linarith
  -- the elementary inequality at each neighbour
  have el : ∀ u ∈ Nv, g u * (1 + ε u) ≤ M u u - a u * b u / k ∧ g u * (1 + ε u) ^ 2 / (2 * h) ≤ M u u - a u * b u / k := by
    intro u hu
    have huS := NS hu
    have hvu : G.Adj v u := by simpa using (mem_inter.1 hu).1
    have sh : 0 < √h := Real.sqrt_pos.2 hpos
    have shh : √h ^ 2 = h := Real.sq_sqrt hpos.le
    have κ2 : (√(g v) * √h) ^ 2 = k := by rw [mul_pow, sq v hv, shh, khg]
    have ge : g u * h ≤ M u u := by
      have := hmin u huS
      rw [le_div_iff₀ (hg u huS).1] at this; linarith
    have := elemW (m := M u u) (a := a u) (b := b u) (κ := √(g v) * √h) (P := √(g u) * √h) (by positivity) (by positivity)
      (by rw [mul_pow, sq u huS, shh]; exact ge) (by rw [κ2]; exact ma u) (by rw [κ2]; exact mb u)
    rw [κ2, eS u huS] at this
    have hZe : Z v u = 1 + ε u := by simp only [ε, if_pos hvu]; ring
    rw [hZe] at this
    refine ⟨le_trans (le_of_eq ?_) this.1, le_trans (le_of_eq ?_) this.2⟩
    · rw [show √(g u) * √h * (√(g u) * √(g v) * (1 + ε u) / (√(g v) * √h)) = √(g u) ^ 2 * (1 + ε u) by field_simp, sq u huS]
    · rw [mul_pow, mul_pow, sq u huS, sq v hv, khg]; field_simp [(hg v hv).1.ne']
  have G00 : 0 ≤ G0 := by rw [hG0]; exact Finset.sum_nonneg fun u hu => (hg u (NS hu)).1.le
  have gE : ∑ u ∈ Nv, g u * ε u ^ 2 ≤ ∑ u ∈ Nv, ε u ^ 2 := Finset.sum_le_sum fun u hu =>
    mul_le_of_le_one_left (sq_nonneg _) (hg u (NS hu)).2
  have i1 : 1 ≤ 1 / θ := by rw [le_div_iff₀ hθ]; linarith
  suffices hs : (1 - 3 * θ) * G0 - 7 / θ * e1 ≤ q * X - 5 / (4 * θ) * (e2 / k) by nlinarith
  rcases le_total (1 / 4) h with h4 | h4
  · have w1 : e2 / k ≤ 4 * ∑ u ∈ T, ε u ^ 2 := he2h.trans (by rw [div_le_iff₀ hpos]; nlinarith)
    have X1 : (1 - θ) * G0 - (1 / (4 * θ)) * ∑ u ∈ Nv, ε u ^ 2 ≤ X := by
      have : ∑ u ∈ Nv, ((1 - θ) * g u - (1 / (4 * θ)) * (g u * ε u ^ 2)) ≤ X := Finset.sum_le_sum fun u hu => by
        refine le_trans ?_ (el u hu).1
        have : 0 ≤ g u * ((2 * θ + ε u) ^ 2 / (4 * θ)) := mul_nonneg (hg u (NS hu)).1.le (by positivity)
        have e : g u * ((2 * θ + ε u) ^ 2 / (4 * θ)) = g u * (1 + ε u) - ((1 - θ) * g u - (1 / (4 * θ)) * (g u * ε u ^ 2)) := by field_simp; ring
        linarith
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hG0] at this
      have := mul_le_mul_of_nonneg_left gE (show 0 ≤ 1 / (4 * θ) by positivity)
      linarith
    have X2 := mul_le_mul_of_nonneg_left X1 qp.le
    have f1 : (1 - 3 * θ) * G0 ≤ q * ((1 - θ) * G0) := by
      have : 1 - 3 * θ ≤ q * (1 - θ) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right this G00]
    have f2 : q * (1 / (4 * θ) * ∑ u ∈ Nv, ε u ^ 2) ≤ 1 / θ * ∑ u ∈ Nv, ε u ^ 2 := by
      have : 0 ≤ 1 / (4 * θ) * ∑ u ∈ Nv, ε u ^ 2 := by positivity
      have h1 := mul_le_of_le_one_left this q1
      have : 1 / (4 * θ) ≤ 1 / θ := one_div_le_one_div_of_le hθ (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right this EN0]
    have f3 := mul_le_mul_of_nonneg_left w1 (show 0 ≤ 5 / (4 * θ) by positivity)
    have f4 : 5 / (4 * θ) * (4 * ∑ u ∈ T, ε u ^ 2) = 5 * (1 / θ * ∑ u ∈ T, ε u ^ 2) := by field_simp
    have f5 := mul_le_mul_of_nonneg_left hEall (show 0 ≤ 1 / θ by positivity)
    have f6 : 0 ≤ 1 / θ * ∑ u ∈ T, ε u ^ 2 := by positivity
    have f7 : 0 ≤ 1 / θ * ∑ u ∈ Nv, ε u ^ 2 := by positivity
    have f8 : 7 / θ * e1 = 7 * (1 / θ * e1) := by ring
    rw [f8]; rw [mul_add] at f5; rw [mul_sub] at X2
    linarith
  · have X1 : (G0 / 4 - (∑ u ∈ Nv, ε u ^ 2) / 2) / h ≤ X := by
      have : ∑ u ∈ Nv, (g u / 4 - (g u * ε u ^ 2) / 2) / h ≤ X := Finset.sum_le_sum fun u hu => by
        refine le_trans ?_ (el u hu).2
        rw [div_le_div_iff₀ hpos (by positivity)]
        have : 0 ≤ g u * (1 + 2 * ε u) ^ 2 := mul_nonneg (hg u (NS hu)).1.le (sq_nonneg _)
        have e : g u * (1 + ε u) ^ 2 - (g u / 2 - g u * ε u ^ 2) = g u * (1 + 2 * ε u) ^ 2 / 2 := by ring
        nlinarith
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, ← hG0] at this
      refine le_trans (div_le_div_of_nonneg_right ?_ hpos.le) this
      linarith
    have X2 := mul_le_mul_of_nonneg_left X1 qp.le
    have X3 := mul_le_mul_of_nonneg_left he2h (show 0 ≤ 5 / (4 * θ) by positivity)
    set br := q * (G0 / 4 - (∑ u ∈ Nv, ε u ^ 2) / 2) - 5 / (4 * θ) * ∑ u ∈ T, ε u ^ 2 with hbr
    have X4 : br / h ≤ q * X - 5 / (4 * θ) * (e2 / k) := by
      have : br / h = q * ((G0 / 4 - (∑ u ∈ Nv, ε u ^ 2) / 2) / h) - 5 / (4 * θ) * ((∑ u ∈ T, ε u ^ 2) / h) := by rw [hbr]; ring
      rw [this]; linarith
    have f1 : (1 - 2 * θ) * G0 ≤ q * G0 := mul_le_mul_of_nonneg_right q0 G00
    have f5 := mul_le_mul_of_nonneg_left hEall (show 0 ≤ 1 / θ by positivity)
    have f6 : 0 ≤ 1 / θ * ∑ u ∈ T, ε u ^ 2 := by positivity
    have f7 : 0 ≤ 1 / θ * ∑ u ∈ Nv, ε u ^ 2 := by positivity
    have f8 : 7 / θ * e1 = 7 * (1 / θ * e1) := by ring
    have f9 : 5 / (4 * θ) * ∑ u ∈ T, ε u ^ 2 = 5 / 4 * (1 / θ * ∑ u ∈ T, ε u ^ 2) := by field_simp
    have f10 : q * ∑ u ∈ Nv, ε u ^ 2 ≤ 1 / θ * ∑ u ∈ Nv, ε u ^ 2 := mul_le_mul_of_nonneg_right (q1.trans i1) EN0
    have b4 : (1 - 2 * θ) * G0 - 7 / θ * e1 ≤ 4 * br := by
      rw [hbr, f8, f9]; rw [mul_add] at f5; linarith
    have br0 : 0 ≤ br := by
      have : 0 ≤ (1 - 3 * θ) * G0 := mul_nonneg (by linarith) G00
      linarith
    have : 4 * br ≤ br / h := by rw [le_div_iff₀ hpos]; nlinarith
    have : 0 ≤ θ * G0 := mul_nonneg hθ.le G00
    linarith

lemma HS_msk (Z : Matrix V V ℝ) (g : V → ℝ) {S T : Finset V} (h : T ⊆ S) : msk T (HS Z g S) = HS Z g T := by
  ext u w; simp only [msk, HS, Matrix.of_apply]
  by_cases hu : u ∈ T ∧ w ∈ T
  · simp [hu, h hu.1, h hu.2]
  · simp [hu]

lemma HS_herm {Z : Matrix V V ℝ} (hZs : ∀ u w, Z u w = Z w u) (g : V → ℝ) (S : Finset V) : (HS Z g S).IsHermitian := by
  ext u w; simp only [HS, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
  rw [hZs w u, mul_comm (√(g w))]
  by_cases a : u ∈ S <;> by_cases b : w ∈ S <;> simp [a, b]

set_option maxHeartbeats 1000000 in
/-- the process -/
lemma weight_core {Z : Matrix V V ℝ} {g : V → ℝ} {θ e1 g0 δK : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 8) (hZ0 : ∀ u, Z u u = 0)
    (hZs : ∀ u w, Z u w = Z w u) (hK : 0 ≤ δK) (he1 : e1 < δK) (h7 : 7 / θ * e1 ≤ θ * (g0 * δK)) (n : ℕ) :
    ∀ S : Finset V, S.card = n → (∀ u ∈ S, 0 < g u ∧ g0 ≤ g u ∧ g u ≤ 1) → (0 ≤ g0) →
      (∀ u ∈ S, ∑ w ∈ S.erase u, (Z u w - if G.Adj u w then 1 else 0) ^ 2 ≤ e1) →
      ∀ P Q : Matrix V V ℝ, P.PosSemidef → Q.PosSemidef → P - Q = HS Z g S →
      ∃ I ⊆ S, ordE G I ≤ 2 * δK * S.card ∧ ∑ u ∈ S, g u - (1 + 8 * θ) * P.trace ≤ ∑ u ∈ I, g u := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hn hg hg0 hE P Q hP hQ hPQ
  have tr0 : ∀ {R : Matrix V V ℝ}, R.PosSemidef → 0 ≤ R.trace := fun hR => Finset.sum_nonneg fun u _ => diag_nn hR u
  rcases S.eq_empty_or_nonempty with rfl | hS
  · refine ⟨∅, le_refl _, by simp [ordE], ?_⟩
    have := mul_nonneg (show 0 ≤ 1 + 8 * θ by linarith) (tr0 hP)
    simp; linarith
  obtain ⟨M, N, hM, hN, hMN, hH, -, -, hopt⟩ := parts (HS_herm hZs g S) 0
  rw [zero_smul, sub_zero] at hH hopt
  have hle := hopt P Q hP hQ hPQ
  have hE' : ∀ T ⊆ S, ∀ u ∈ T, ∑ w ∈ T.erase u, (Z u w - if G.Adj u w then 1 else 0) ^ 2 ≤ e1 := fun T hT u hu =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase u hT) fun _ _ _ => sq_nonneg _).trans (hE u (hT hu))
  by_cases hf : ∃ u ∈ S, ((G.neighborFinset u ∩ S).card : ℝ) < δK
  · obtain ⟨u, hu, hd⟩ := hf
    have hsub := Finset.erase_subset u S
    obtain ⟨I, hI, h1, h2⟩ := ih _ (by rw [← hn]; exact Finset.card_erase_lt_of_mem hu) (S.erase u) rfl (fun w hw => hg w (hsub hw)) hg0
      (hE' _ hsub) (msk (S.erase u) M) (msk (S.erase u) N) (msk_psd _ hM) (msk_psd _ hN) (by
        rw [← HS_msk Z g hsub, ← hH]; ext a b; simp only [msk, Matrix.sub_apply, Matrix.of_apply]; split_ifs <;> simp)
    have huI : u ∉ I := fun h => by simpa using hI h
    have cS : ((S.erase u).card : ℝ) = S.card - 1 := by
      rw [Finset.card_erase_of_mem hu, Nat.cast_sub (Finset.card_pos.2 hS)]; simp
    refine ⟨insert u I, Finset.insert_subset hu (hI.trans hsub), ?_, ?_⟩
    · rw [ordE_insert G huI]
      have : ((G.neighborFinset u ∩ I).card : ℝ) ≤ ((G.neighborFinset u ∩ S).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_left (hI.trans hsub))
      rw [cS] at h1; nlinarith
    · rw [Finset.sum_insert huI, ← Finset.add_sum_erase _ _ hu]
      have t : (msk (S.erase u) M).trace ≤ M.trace := by
        rw [msk_trace]; exact Finset.sum_le_univ_sum_of_nonneg fun w => diag_nn hM w
      have := mul_le_mul_of_nonneg_left (t.trans hle) (show 0 ≤ 1 + 8 * θ by linarith)
      linarith
  · push Not at hf
    obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image S (fun u => M u u / g u) hS
    have hdv := hf v hv
    set G0 := ∑ u ∈ G.neighborFinset v ∩ S, g u with hG0
    have hGl : g0 * δK ≤ G0 := by
      have : ((G.neighborFinset v ∩ S).card : ℝ) * g0 ≤ G0 := by
        rw [← nsmul_eq_mul]; exact Finset.card_nsmul_le_sum _ _ _ fun w hw => (hg w (mem_inter.1 hw).2).2.1
      nlinarith [mul_le_mul_of_nonneg_left hdv hg0]
    obtain ⟨P', Q', hP', hQ', hPQ', ht⟩ := dropW G hθ (by linarith) hM hN hMN hH hZ0 (fun u hu => ⟨(hg u hu).1, (hg u hu).2.2⟩) hv hmin
      (hE v hv) hZs hG0 (lt_of_lt_of_le he1 hdv) (h7.trans (mul_le_mul_of_nonneg_left hGl hθ.le))
    set T := S.filter fun w => w ≠ v ∧ ¬ G.Adj v w with hT
    have TS : T ⊆ S := Finset.filter_subset _ _
    have vT : v ∉ T := by simp [hT]
    have cT : T.card < S.card := Finset.card_lt_card ⟨TS, fun h => vT (h hv)⟩
    obtain ⟨I, hI, h1, h2⟩ := ih _ (by rw [← hn]; exact cT) T rfl (fun w hw => hg w (TS hw)) hg0 (hE' _ TS) P' Q' hP' hQ' hPQ'
    have hvI : v ∉ I := fun h => vT (hI h)
    refine ⟨insert v I, Finset.insert_subset hv (hI.trans TS), ?_, ?_⟩
    · have e0 : G.neighborFinset v ∩ I = ∅ := by
        ext w; simp only [mem_inter, SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
        rintro ⟨a, b⟩; exact (mem_filter.1 (hI b)).2.2 a
      rw [ordE_insert G hvI, e0]
      have : (T.card : ℝ) ≤ S.card := by exact_mod_cast cT.le
      simp; nlinarith
    · have dj : Disjoint (G.neighborFinset v ∩ S) T := by
        rw [Finset.disjoint_left]; intro w hw hw'
        exact (mem_filter.1 hw').2.2 (by simpa using (mem_inter.1 hw).1)
      have dec : S = insert v ((G.neighborFinset v ∩ S) ∪ T) := by
        ext w; simp only [hT, Finset.mem_insert, Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]
        constructor
        · intro hw; by_cases h1 : w = v
          · exact Or.inl h1
          · by_cases h2 : G.Adj v w
            · exact Or.inr (Or.inl ⟨h2, hw⟩)
            · exact Or.inr (Or.inr ⟨hw, h1, h2⟩)
        · rintro (rfl | ⟨_, h⟩ | ⟨h, _⟩) <;> assumption
      have sg : ∑ u ∈ S, g u = g v + (G0 + ∑ u ∈ T, g u) := by
        conv_lhs => rw [dec]
        rw [Finset.sum_insert (by simp [vT]), Finset.sum_union dj]
      rw [Finset.sum_insert hvI, sg]
      have c := mul_le_mul_of_nonneg_left (ht.trans hle) (show 0 ≤ 1 + 8 * θ by linarith)
      have G00 : 0 ≤ G0 := (mul_nonneg hg0 hK).trans hGl
      have : G0 ≤ (1 + 8 * θ) * ((1 - 4 * θ) * G0) := by
        have : 1 ≤ (1 + 8 * θ) * (1 - 4 * θ) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right this G00]
      linarith
end

/-- **Second sparse-set lemma.** For all `ε, g₀ ∈ (0,1]` and `δ > 0` there is `η₁ > 0` such that for every `K > 0`: let
`N - M = A + E` off the diagonal of `S`, with `M, N` PSD, and rows of `E` on `S` with square sum at most `η₁ K`. For all weights
`g ∈ [g₀, 1]` on `S` there is `I ⊆ S` with at most `δ K |S|` edges and `g(I) ≥ ∑_S g (1 - h) - ε ∑_S g h`, `h = max(M u u, N u u)`. -/
theorem sparse_weight {ε g₀ δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hg₀ : 0 < g₀) (hg₀1 : g₀ ≤ 1) (hδ : 0 < δ) : ∃ η₁ : ℝ, 0 < η₁ ∧
    ∀ K : ℝ, 0 < K → ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (M N : Matrix V V ℝ)
      (S : Finset V) (g : V → ℝ), M.PosSemidef → N.PosSemidef → (∀ u ∈ S, g₀ ≤ g u ∧ g u ≤ 1) →
      (∀ u ∈ S, ∑ w ∈ S.erase u, (N u w - M u w - if G.Adj u w then 1 else 0) ^ 2 ≤ η₁ * K) →
      ∃ I ⊆ S, ordE G I ≤ 2 * (δ * K) * S.card ∧
        ∑ u ∈ S, g u * (1 - max (M u u) (N u u)) - ε * ∑ u ∈ S, g u * max (M u u) (N u u) ≤ ∑ u ∈ I, g u := by
  set θ := ε / 8 with hθ
  have θ0 : 0 < θ := by positivity
  refine ⟨θ ^ 2 * g₀ * δ / 8, by positivity, ?_⟩
  intro K hK V _ _ G _ M N S g hM hN hg hE
  let h : V → ℝ := fun u => max (M u u) (N u u)
  let Z : Matrix V V ℝ := N - M + diagonal fun u => M u u - N u u
  have Zd : ∀ u, Z u u = 0 := fun u => by simp [Z]
  have Zo : ∀ u w, u ≠ w → Z u w = N u w - M u w := fun u w huw => by simp [Z, huw]
  have Zs : ∀ u w, Z u w = Z w u := fun u w => by
    by_cases huw : u = w
    · rw [huw]
    · rw [Zo u w huw, Zo w u (Ne.symm huw), symm_apply hN u w, symm_apply hM u w]
  let D : Matrix V V ℝ := diagonal fun u => √(g u)
  let P0 : Matrix V V ℝ := Dᴴ * (M + diagonal fun u => h u - M u u) * D
  let Q0 : Matrix V V ℝ := Dᴴ * (N + diagonal fun u => h u - N u u) * D
  have hP0 : P0.PosSemidef := (hM.add (PosSemidef.diagonal fun u => by simp only [Pi.zero_apply, h]; linarith [le_max_left (M u u) (N u u)])).conjTranspose_mul_mul_same D
  have hQ0 : Q0.PosSemidef := (hN.add (PosSemidef.diagonal fun u => by simp only [Pi.zero_apply, h]; linarith [le_max_right (M u u) (N u u)])).conjTranspose_mul_mul_same D
  have eP : ∀ u w, P0 u w = √(g u) * (M u w + if u = w then h u - M u u else 0) * √(g w) := fun u w => by
    simp only [P0, D]; rw [diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]; simp [Matrix.diagonal_apply]
  have eQ : ∀ u w, Q0 u w = √(g u) * (N u w + if u = w then h u - N u u else 0) * √(g w) := fun u w => by
    simp only [Q0, D]; rw [diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]; simp [Matrix.diagonal_apply]
  have t2 : θ ^ 2 ≤ 1 / 64 := by rw [hθ]; nlinarith
  obtain ⟨I, hI, h1, h2⟩ := weight_core G (Z := Z) (g := g) (θ := θ) (e1 := θ ^ 2 * g₀ * δ / 8 * K) (g0 := g₀) (δK := δ * K) θ0 (by rw [hθ]; linarith) Zd Zs
    (by positivity) (by
      have : 0 < δ * K := by positivity
      have h1 : θ ^ 2 * g₀ ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h1 this.le])
    (by
      have e : 7 / θ * (θ ^ 2 * g₀ * δ / 8 * K) = 7 / 8 * (θ * (g₀ * (δ * K))) := by field_simp
      rw [e]; have : 0 ≤ θ * (g₀ * (δ * K)) := by positivity
      linarith) S.card S rfl (fun u hu => ⟨lt_of_lt_of_le hg₀ (hg u hu).1, hg u hu⟩) hg₀.le (fun u hu => by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun w hw => ?_)) (hE u hu)
      rw [Zo u w (Finset.mem_erase.1 hw).1.symm]) (msk S P0) (msk S Q0) (msk_psd _ hP0) (msk_psd _ hQ0) (by
      ext u w
      simp only [msk, HS, Matrix.sub_apply, Matrix.of_apply]
      by_cases hu : u ∈ S ∧ w ∈ S
      · rw [if_pos hu, if_pos hu, if_pos hu, eP, eQ]
        by_cases huw : u = w
        · subst huw; rw [Zd]; simp
        · rw [Zo u w huw]; simp [huw]; ring
      · simp [hu])
  refine ⟨I, hI, h1, le_trans (le_of_eq ?_) h2⟩
  have t : (msk S P0).trace = ∑ u ∈ S, g u * h u := by
    rw [msk_trace]; refine Finset.sum_congr rfl fun u hu => ?_
    rw [eP, if_pos rfl]
    have : √(g u) * √(g u) = g u := Real.mul_self_sqrt (hg₀.le.trans (hg u hu).1)
    calc _ = (√(g u) * √(g u)) * h u := by ring
      _ = _ := by rw [this]
  rw [t]
  have e : ∑ u ∈ S, g u * (1 - max (M u u) (N u u)) = ∑ u ∈ S, g u - ∑ u ∈ S, g u * h u := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun u _ => by simp only [h]; ring
  rw [e, hθ]; ring
end LapEnergy
#print axioms LapEnergy.sparse_weight
