/- Facts about the positive and negative parts `M, N` of `diagonal p - A`, shared by the theorems for 8/5 and 28/19. -/
import EnergyTools

open Matrix Finset

set_option linter.unusedSectionVars false

namespace LapEnergy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `M` and `N` are the positive and negative parts of `diagonal p - A(G)`. -/
structure Pair (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ) (M N : Matrix V V ℝ) : Prop where
  hM : M.PosSemidef
  hN : N.PosSemidef
  hMN : M * N = 0
  hX : M - N = diagonal p - G.adjMatrix ℝ

/-- `2 × 2` minors. -/
lemma minor {Z : Matrix V V ℝ} (hZ : Z.PosSemidef) (u v : V) : Z u v ^ 2 ≤ Z u u * Z v v := by
  have h := (hZ.submatrix ![u, v]).det_nonneg
  rw [Matrix.det_fin_two] at h
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [symm_apply hZ v u] at h
  nlinarith

namespace Pair

variable {G : SimpleGraph V} [DecidableRel G.Adj] {p : V → ℝ} {M N : Matrix V V ℝ}

lemma ent (h : Pair G p M N) (u w : V) :
    M u w - N u w = (if u = w then p u else 0) - (if G.Adj u w then 1 else 0) := by
  have := congrFun (congrFun h.hX u) w
  simpa [Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply] using this

lemma diag (h : Pair G p M N) (u : V) : M u u - N u u = p u := by simpa using h.ent u u

lemma adj (h : Pair G p M N) {u v : V} (huv : G.Adj u v) : N u v = 1 + M u v := by
  have := h.ent u v; rw [ite_eq_right huv.ne, ite_eq_left huv] at this; linarith

lemma farE (h : Pair G p M N) {u w : V} (hw : w ∈ far G u) : N u w = M u w := by
  simp only [LapEnergy.far, mem_filter, mem_univ, true_and] at hw
  have := h.ent u w; rw [ite_eq_right hw.1.symm, ite_eq_right hw.2] at this; linarith

lemma Mc (h : Pair G p M N) (u v : V) : M u v = M v u := symm_apply h.hM u v
lemma Nc (h : Pair G p M N) (u v : V) : N u v = N v u := symm_apply h.hN u v
lemma M0 (h : Pair G p M N) (u : V) : 0 ≤ M u u := diag_nn h.hM u
lemma N0 (h : Pair G p M N) (u : V) : 0 ≤ N u u := diag_nn h.hN u

/-- (K): the diagonal entry of `M N = 0`. Here `t = - M u v` on edges. -/
lemma row (h : Pair G p M N) (u : V) :
    ∑ v ∈ G.neighborFinset u, (-M u v) * (1 + M u v) = M u u * N u u + ∑ w ∈ LapEnergy.far G u, M u w ^ 2 := by
  have h0 := congrFun (congrFun h.hMN u) u
  rw [Matrix.mul_apply, split_sum G u] at h0
  have h1 : ∑ v ∈ G.neighborFinset u, M u v * N v u = - ∑ v ∈ G.neighborFinset u, (-M u v) * (1 + M u v) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [h.Nc v u, h.adj (by simpa using hv)]; ring
  have h2 : ∑ v ∈ LapEnergy.far G u, M u v * N v u = ∑ v ∈ LapEnergy.far G u, M u v ^ 2 :=
    Finset.sum_congr rfl fun v hv => by rw [h.Nc v u, h.farE hv]; ring
  rw [h1, h2] at h0; simp only [Matrix.zero_apply] at h0; linarith

/-- The larger diagonal entry is positive at a vertex that is not isolated. -/
lemma D_pos (h : Pair G p M N) {u v : V} (huv : G.Adj u v) : 0 < max (M u u) (N u u) := by
  rcases (le_max_of_le_left (h.M0 u) : 0 ≤ max (M u u) (N u u)).eq_or_lt with h0 | h0
  · have m0 : M u u = 0 := le_antisymm ((le_max_left _ _).trans h0.ge) (h.M0 u)
    have n0 : N u u = 0 := le_antisymm ((le_max_right _ _).trans h0.ge) (h.N0 u)
    have a := minor h.hM u v
    have b := minor h.hN u v
    rw [m0, zero_mul] at a; rw [n0, zero_mul, h.adj huv] at b
    have : M u v = 0 := by nlinarith [sq_nonneg (M u v)]
    rw [this] at b; norm_num at b
  · exact h0

/-- `∑∑_B N ≥ ∑∑_B M - ∑_B p`. -/
lemma sum_block (h : Pair G p M N) (B : Finset V) :
    ∑ v ∈ B, ∑ w ∈ B, M v w - ∑ v ∈ B, p v ≤ ∑ v ∈ B, ∑ w ∈ B, N v w := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun v hv => ?_
  have : ∑ w ∈ B, M v w ≤ ∑ w ∈ B, ((if v = w then p v else 0) + N v w) := by
    refine Finset.sum_le_sum fun w _ => ?_
    have := h.ent v w
    split_ifs at this ⊢ <;> linarith
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hv] at this
  linarith

/-- The basic inequality behind (R) and (R'): for `q ≥ N u u`, `q' ≥ M u u`, both positive, and `d = deg u ≥ 1`. -/
lemma RR (h : Pair G p M N) (u : V) (hd : 0 < G.degree u) {q q' : ℝ} (hq : 0 < q) (hq' : 0 < q')
    (hN : N u u ≤ q) (hM : M u u ≤ q') :
    (∑ v ∈ G.neighborFinset u, M u v ^ 2 - (∑ v ∈ G.neighborFinset u, M u v) ^ 2 / G.degree u) / q
      + (∑ v ∈ G.neighborFinset u, M u v) ^ 2 / (G.degree u * q')
      ≤ ∑ v ∈ G.neighborFinset u, (N v v + p v / G.degree u) := by
  set B := G.neighborFinset u with hB
  have hdc : (B.card : ℝ) = G.degree u := by simp [hB]
  set d : ℝ := (G.degree u : ℝ) with hdd
  have hd0 : 0 < d := by rw [hdd]; exact_mod_cast hd
  set T := ∑ v ∈ B, M u v with hT
  have a := sum_le_card_trace (psd_sub h.hN u hq hN) B
  simp only [Matrix.sub_apply, Matrix.of_apply, Finset.sum_sub_distrib] at a
  have hNt : ∀ v ∈ B, N v u = 1 + M u v := by
    intro v hv; rw [h.Nc v u, h.adj (by simpa [hB] using hv)]
  have e1 : ∑ v ∈ B, ∑ w ∈ B, N v u * N w u / q = (d + T) ^ 2 / q := by
    have : ∑ v ∈ B, N v u = d + T := by
      rw [Finset.sum_congr rfl hNt, Finset.sum_add_distrib]; simp [hT, ← hdc]
    rw [← this, sq, Finset.sum_mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun v _ => by rw [Finset.sum_div]
  have e2 : ∑ v ∈ B, N v u * N v u / q = (d + 2 * T + ∑ v ∈ B, M u v ^ 2) / q := by
    have : ∑ v ∈ B, N v u * N v u = d + 2 * T + ∑ v ∈ B, M u v ^ 2 := by
      rw [Finset.sum_congr rfl fun v hv => show N v u * N v u = 1 + 2 * M u v + M u v ^ 2 by rw [hNt v hv]; ring]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; simp [hT, ← hdc]
    rw [← this, Finset.sum_div]
  rw [e1, e2, hdc] at a
  have b := h.sum_block B
  have c : T ^ 2 / q' ≤ ∑ v ∈ B, ∑ w ∈ B, M v w := by
    have h1 := cs h.hM u hq' hM (fun v => if v ∈ B then 1 else 0)
    have e : ∑ v, M v u * (if v ∈ B then (1:ℝ) else 0) = T := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter, hT]
      exact Finset.sum_congr rfl fun v _ => h.Mc v u
    have e' : ∑ v, ∑ w, (if v ∈ B then (1:ℝ) else 0) * M v w * (if w ∈ B then 1 else 0)
        = ∑ v ∈ B, ∑ w ∈ B, M v w := by simp
    rwa [e, e'] at h1
  rw [Finset.sum_add_distrib, ← Finset.sum_div]
  set s := ∑ v ∈ B, M u v ^ 2
  set nn := ∑ v ∈ B, N v v
  set P := ∑ v ∈ B, p v
  have key : T ^ 2 / q' - P + ((d * (d + 2 * T + s) - (d + T) ^ 2) / q) ≤ d * nn := by
    have : (d * (d + 2 * T + s) - (d + T) ^ 2) / q = d * ((d + 2 * T + s) / q) - (d + T) ^ 2 / q := by ring
    rw [this]; linarith
  have e3 : (s - T ^ 2 / d) / q + T ^ 2 / (d * q') = (T ^ 2 / q' + (d * (d + 2 * T + s) - (d + T) ^ 2) / q) / d := by
    field_simp; ring
  have e4 : nn + P / d = (d * nn + P) / d := by field_simp
  rw [e3, e4]
  exact div_le_div_of_nonneg_right (by linarith) hd0.le

/-- reversing the order of summation over ordered adjacent pairs -/
lemma _root_.LapEnergy.sum_adj_comm (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V → ℝ) :
    ∑ u, ∑ v ∈ G.neighborFinset u, f u v = ∑ u, ∑ v ∈ G.neighborFinset u, f v u :=
  Finset.sum_comm' (by intro x y; simp [G.adj_comm])
lemma _root_.LapEnergy.sum_far_comm (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V → ℝ) :
    ∑ u, ∑ v ∈ LapEnergy.far G u, f u v = ∑ u, ∑ v ∈ LapEnergy.far G u, f v u :=
  Finset.sum_comm' (by intro x y; simp [LapEnergy.far, G.adj_comm, ne_comm])

/-- (S), the Schur product inequality: for every positive semidefinite `K`. The sum is over ordered adjacent pairs,
`t = - M u v`. -/
lemma schur (h : Pair G p M N) (hd : ∀ u, 0 < G.degree u) {K : Matrix V V ℝ} (hK : K.PosSemidef) :
    0 ≤ ∑ u, ∑ v ∈ G.neighborFinset u, (K u u * M u u * p u * (M u u + N u u) / G.degree u
      + K u u * N u u * ((-M u v) * (1 + M u v)) - K u v * (-M u v) ^ 3) := by
  have h0 : 0 ≤ ∑ u, ∑ w, K u w * M u w ^ 3 := by
    have := quad_nonneg (((hK.hadamard h.hM).hadamard h.hM).hadamard h.hM) (fun _ => 1)
    refine this.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
    simp only [Matrix.hadamard_apply]; ring
  have h1 : ∑ u, ∑ w ∈ LapEnergy.far G u, (K u w * M u w ^ 3 - K u u * N u u * M u w ^ 2) ≤ 0 := by
    have e : ∑ u, ∑ w ∈ LapEnergy.far G u, (K u w * M u w ^ 3 - K u u * N u u * M u w ^ 2)
        = ∑ u, ∑ w ∈ LapEnergy.far G u, M u w ^ 2 * (K u w * M u w - (K u u * N u u + K w w * N w w) / 2) := by
      have c := sum_far_comm G fun u w => K u u * N u u * M u w ^ 2
      have : ∑ u, ∑ w ∈ LapEnergy.far G u, M u w ^ 2 * (K u w * M u w - (K u u * N u u + K w w * N w w) / 2)
          = ∑ u, ∑ w ∈ LapEnergy.far G u, K u w * M u w ^ 3
            - (∑ u, ∑ w ∈ LapEnergy.far G u, K u u * N u u * M u w ^ 2) / 2
            - (∑ u, ∑ w ∈ LapEnergy.far G u, K w w * N w w * M w u ^ 2) / 2 := by
        simp only [Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
        rw [h.Mc w u]; ring
      rw [this, ← c]
      simp only [Finset.sum_sub_distrib]; ring
    rw [e]
    refine Finset.sum_nonpos fun u _ => Finset.sum_nonpos fun w hw => ?_
    refine mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ?_
    have a := minor hK u w
    have b := minor h.hN u w
    rw [h.farE hw] at b
    have k1 := diag_nn hK u
    have k2 := diag_nn hK w
    have n1 := h.N0 u
    have n2 := h.N0 w
    have c : (K u w * M u w) ^ 2 ≤ ((K u u * N u u + K w w * N w w) / 2) ^ 2 := by
      calc _ = K u w ^ 2 * M u w ^ 2 := by ring
        _ ≤ (K u u * K w w) * (N u u * N w w) := mul_le_mul a b (sq_nonneg _) (mul_nonneg k1 k2)
        _ ≤ _ := by nlinarith [sq_nonneg (K u u * N u u - K w w * N w w)]
    have := abs_le_of_sq_le_sq c (by positivity)
    linarith [(abs_le.1 (abs_le_of_sq_le_sq c (by positivity))).2]
  have h2 : ∀ u, ∑ w, K u w * M u w ^ 3 = K u u * M u u ^ 3 + ∑ v ∈ G.neighborFinset u, K u v * M u v ^ 3
      + ∑ w ∈ LapEnergy.far G u, K u w * M u w ^ 3 := fun u => split_sum G u _
  have h3 : ∀ u, ∑ v ∈ G.neighborFinset u, (K u u * M u u * p u * (M u u + N u u) / G.degree u
      + K u u * N u u * ((-M u v) * (1 + M u v)) - K u v * (-M u v) ^ 3)
      = ∑ w, K u w * M u w ^ 3 - ∑ w ∈ LapEnergy.far G u, (K u w * M u w ^ 3 - K u u * N u u * M u w ^ 2) := by
    intro u
    have hr := h.row u
    have hdu : (G.degree u : ℝ) ≠ 0 := by exact_mod_cast (hd u).ne'
    have e : ∑ v ∈ G.neighborFinset u, K u u * M u u * p u * (M u u + N u u) / G.degree u
        = K u u * M u u * p u * (M u u + N u u) := by
      rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]; field_simp
    have e' : ∑ v ∈ G.neighborFinset u, K u v * (-M u v) ^ 3 = - ∑ v ∈ G.neighborFinset u, K u v * M u v ^ 3 := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, e, ← Finset.mul_sum, hr, h2, Finset.sum_sub_distrib,
      ← Finset.mul_sum, e', ← h.diag u]
    ring
  simp only [h3, Finset.sum_sub_distrib]
  simp only [Finset.sum_sub_distrib] at h1
  linarith

end Pair

/-! ### Deleting vertices -/

/-- If `R - R'` agrees with `diagonal p - A` on `S`, with `R, R'` positive semidefinite, then the positive part for the
graph induced on `S` has trace at most `∑_{u ∈ S} R u u`. -/
lemma exists_pair_induced {G : SimpleGraph V} [DecidableRel G.Adj] {p : V → ℝ} (S : Finset V)
    {R R' : Matrix V V ℝ} (hR : R.PosSemidef) (hR' : R'.PosSemidef)
    (h : ∀ a ∈ S, ∀ b ∈ S, R a b - R' a b = (diagonal p - G.adjMatrix ℝ) a b) :
    ∃ M' N' : Matrix {u // u ∈ S} {u // u ∈ S} ℝ,
      Pair (G.comap (Subtype.val : {u // u ∈ S} → V)) (fun u => p u) M' N' ∧ M'.trace ≤ ∑ u ∈ S, R u u := by
  have hH : (diagonal (fun u : {u // u ∈ S} => p u)
      - (G.comap (Subtype.val : {u // u ∈ S} → V)).adjMatrix ℝ).IsHermitian := by
    have := adj_sub_diag_herm (G.comap (Subtype.val : {u // u ∈ S} → V)) (fun u => p u)
    have h2 := this.neg
    rwa [neg_sub] at h2
  obtain ⟨M', N', hM', hN', hMN', hX', -, -, hopt⟩ := parts hH 0
  rw [zero_smul, sub_zero] at hX' hopt
  refine ⟨M', N', ⟨hM', hN', hMN', hX'⟩, ?_⟩
  refine (hopt (R.submatrix Subtype.val Subtype.val) (R'.submatrix Subtype.val Subtype.val)
    (hR.submatrix _) (hR'.submatrix _) ?_).trans (le_of_eq ?_)
  · ext a b
    have := h a a.2 b b.2
    simp only [Matrix.sub_apply, Matrix.submatrix_apply, this, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply,
      SimpleGraph.comap_adj]
    by_cases hab : a = b
    · simp [hab]
    · simp [hab, Subtype.coe_injective.ne hab]
  · exact Finset.sum_coe_sort S fun u => R u u

/-- An independent set of the graph induced on `S` together with `J`, if `J` is independent, disjoint from `S` and has
no neighbours in `S`. -/
lemma lift_indep {G : SimpleGraph V} (S J : Finset V) (hJ : G.IsIndepSet (J : Set V)) (hd : Disjoint J S)
    (hJS : ∀ a ∈ J, ∀ b ∈ S, ¬ G.Adj a b) {I : Finset {u // u ∈ S}}
    (hI : (G.comap (Subtype.val : {u // u ∈ S} → V)).IsIndepSet (I : Set {u // u ∈ S})) :
    ∃ I' : Finset V, G.IsIndepSet (I' : Set V) ∧ I'.card = J.card + I.card := by
  refine ⟨J ∪ I.map (Function.Embedding.subtype _), ?_, ?_⟩
  · intro a ha b hb hab hadj
    simp only [Finset.coe_union, Finset.coe_map, Set.mem_union, Set.mem_image, Finset.mem_coe,
      Function.Embedding.subtype_apply] at ha hb
    rcases ha with ha | ⟨a', ha', rfl⟩ <;> rcases hb with hb | ⟨b', hb', rfl⟩
    · exact hJ ha hb hab hadj
    · exact hJS _ ha _ b'.2 hadj
    · exact hJS _ hb _ a'.2 hadj.symm
    · exact hI (Finset.mem_coe.2 ha') (Finset.mem_coe.2 hb') (fun h => hab (by rw [h])) hadj
  · rw [Finset.card_union_of_disjoint, Finset.card_map]
    rw [Finset.disjoint_left] at hd ⊢
    intro a ha h
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 h
    exact hd ha x.2

/-- (F3): deleting the closed neighbourhood of a vertex `v` that is not isolated. -/
lemma Pair.del_nbhd {G : SimpleGraph V} [DecidableRel G.Adj] {p : V → ℝ} {M N : Matrix V V ℝ} (h : Pair G p M N)
    {v : V} (hD : 0 < max (M v v) (N v v)) :
    ∃ M' N' : Matrix {u // u ∈ far G v} {u // u ∈ far G v} ℝ,
      Pair (G.comap (Subtype.val : {u // u ∈ far G v} → V)) (fun u => p u) M' N' ∧
      M'.trace + (∑ w ∈ far G v, M v w ^ 2) / max (M v v) (N v v) ≤ ∑ u ∈ far G v, M u u := by
  obtain ⟨M', N', hP, ht⟩ := exists_pair_induced (G := G) (p := p) (far G v)
    (psd_sub h.hM v hD (le_max_left _ _)) (psd_sub h.hN v hD (le_max_right _ _)) (by
      intro a ha b hb
      have e := congrFun (congrFun h.hX a) b
      rw [← e]
      simp only [Matrix.sub_apply, Matrix.of_apply]
      rw [h.Nc a v, h.Nc b v, h.farE ha, h.farE hb, h.Mc a v, h.Mc b v]; ring)
  refine ⟨M', N', hP, ?_⟩
  have e : ∑ u ∈ far G v, (M - Matrix.of fun u w => M u v * M w v / max (M v v) (N v v)) u u
      = ∑ u ∈ far G v, M u u - (∑ w ∈ far G v, M v w ^ 2) / max (M v v) (N v v) := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Matrix.sub_apply, Matrix.of_apply]; rw [h.Mc u v]; ring
  rw [e] at ht; linarith

/-- (F1): deleting any set of vertices. -/
lemma Pair.del {G : SimpleGraph V} [DecidableRel G.Adj] {p : V → ℝ} {M N : Matrix V V ℝ} (h : Pair G p M N)
    (S : Finset V) :
    ∃ M' N' : Matrix {u // u ∈ S} {u // u ∈ S} ℝ,
      Pair (G.comap (Subtype.val : {u // u ∈ S} → V)) (fun u => p u) M' N' ∧ M'.trace ≤ ∑ u ∈ S, M u u :=
  exists_pair_induced S h.hM h.hN fun a _ b _ => congrFun (congrFun h.hX a) b

/-- The two ends of an edge: `μ_u + μ_v ≥ (S + c (p_u - p_v) + 2 s)/2` for every point `(c, s)` of the unit circle. -/
lemma Pair.edge_trace {G : SimpleGraph V} [DecidableRel G.Adj] {p : V → ℝ} {M N : Matrix V V ℝ} (h : Pair G p M N)
    {u v : V} (huv : G.Adj u v) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    (p u + p v + c * (p u - p v) + 2 * s) / 2 ≤ M u u + M v v := by
  have key : ∀ m1 m2 t : ℝ, 0 ≤ m1 → 0 ≤ m2 → t ^ 2 ≤ m1 * m2 → ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 →
      c * (m1 - m2) + 2 * s * t ≤ m1 + m2 := by
    intro m1 m2 t h1 h2 h3 c s hcs
    refine (abs_le.1 (abs_le_of_sq_le_sq ?_ (by positivity))).2
    have : (c * (m1 - m2) + 2 * s * t) ^ 2 + (s * (m1 - m2) - 2 * c * t) ^ 2
        = (c ^ 2 + s ^ 2) * ((m1 - m2) ^ 2 + 4 * t ^ 2) := by ring
    rw [hcs] at this
    nlinarith [sq_nonneg (s * (m1 - m2) - 2 * c * t)]
  have a := key _ _ (-M u v) (h.M0 u) (h.M0 v) (by have := minor h.hM u v; nlinarith) c s hcs
  have b := key _ _ (1 + M u v) (h.N0 u) (h.N0 v) (by rw [← h.adj huv]; exact minor h.hN u v) (-c) s (by
    rw [neg_sq]; exact hcs)
  have d1 := h.diag u
  have d2 := h.diag v
  rw [← d1, ← d2]; nlinarith

end LapEnergy
