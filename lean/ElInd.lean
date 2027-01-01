/- Elementary proof with a penalty for lost edges: the sum at a vertex, the induction, and the theorem for one slice. -/
import ElCore
import Univ1

open Finset Matrix
open Kron LapEnergy

universe u

namespace El

section Vertex
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {p : V → ℝ} {M N : Matrix V V ℝ}

/-- (K), (R), (R'), (Y) at the vertex `u`, with multipliers; `B v` is the penalty of `v`. The term with the kernel is kept. -/
lemma vertex_sum (h : Pair G p M N) (u : V) (hd : 0 < G.degree u) (k : Con) (C : Cell) (c m : ℝ) (hm : 0 ≤ m) (hp : p u = pR C c)
    (hmu : M u u = muR C c m) (hnu : N u u = nuR C c m) (hsg : if C.pos then 0 ≤ pR C c else pR C c ≤ 0) (D0 : 0 < m + apR C c)
    (hka : kaR k C m ≤ 1) (hla : 0 ≤ laR k C m) (hr : 0 ≤ rR k C m) (hr0 : C.pos = true → rR k C m = 0) (hze : 0 ≤ zeR k C m)
    (B z : V → ℝ) (hz : ∀ v, 0 ≤ z v) :
    ∑ v ∈ G.neighborFinset u, (eR k C c m (G.degree u) (B v) (z v) (N v v) (p v) (-M u v)
      + KR k C C * (M u u * p u * (M u u + N u u) / G.degree u + N u u * ((-M u v) * (1 + M u v))))
    ≤ (G.degree u + 1) * (GR k C c m + (C.j - G.degree u) * deR k C) - k.A / k.Q * G.degree u + (∑ w ∈ far G u, M u w ^ 2) / (m + apR C c)
      - (G.degree u - 1) * ∑ v ∈ G.neighborFinset u, B v := by
  have hY := h.Y2 u hd z hz
  set d : ℝ := (G.degree u : ℝ) with hdd
  have d0 : 0 < d := by rw [hdd]; exact_mod_cast hd
  set x := apR C c with hx
  have x0 : 0 ≤ x := by rw [hx]; unfold apR; split_ifs at hsg ⊢ <;> linarith
  set D := m + x with hD
  have hprod : M u u * N u u = m * D := by rw [hmu, hnu, hD, hx]; unfold muR nuR apR; split_ifs <;> ring
  have hNle : N u u ≤ D := by rw [hnu, hD, hx]; unfold nuR apR; split_ifs at hsg ⊢ <;> linarith
  have hMle : M u u ≤ D := by rw [hmu, hD, hx]; unfold muR apR; split_ifs at hsg ⊢ <;> linarith
  set S0 := ∑ v ∈ G.neighborFinset u, (-M u v) * (1 - -M u v) with hS0
  set ξ := ∑ w ∈ far G u, M u w ^ 2 with hξ
  have ξ0 : 0 ≤ ξ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrow : S0 = m * D + ξ := by rw [← hprod, ← h.row u, hS0]; exact Finset.sum_congr rfl fun v _ => by ring
  set S1 := ∑ v ∈ G.neighborFinset u, (N v v + p v / d) with hS1
  set S2 := ∑ v ∈ G.neighborFinset u, (-M u v) ^ 2 with hS2
  set S3 := ∑ v ∈ G.neighborFinset u, (-M u v) with hS3
  have eS2 : ∑ v ∈ G.neighborFinset u, M u v ^ 2 = S2 := Finset.sum_congr rfl fun v _ => by ring
  have eS3 : (∑ v ∈ G.neighborFinset u, M u v) ^ 2 = S3 ^ 2 := by rw [hS3, Finset.sum_neg_distrib, neg_sq]
  have R1 : S2 / D ≤ S1 := by
    have := h.RR u hd D0 D0 hNle hMle
    rw [eS2, eS3] at this
    refine le_trans (le_of_eq ?_) this
    field_simp; ring
  have R2 : C.pos = false → 0 ≤ m * S1 - m * S2 / D - x / D * (S3 - 1 / 4 * d) := by
    intro hk
    have cs3 : S3 - 1 / 4 * d ≤ S3 ^ 2 / d := by
      rw [le_div_iff₀ d0]; nlinarith [sq_nonneg (S3 - 1 / 2 * d)]
    have hM' : M u u = m := by rw [hmu, muR, hk]; simp
    rcases hm.eq_or_lt with h0 | hpos
    · have t0 : S3 = 0 := Finset.sum_eq_zero fun v _ => by
        have := minor h.hM u v
        rw [hM', ← h0, zero_mul] at this
        have : M u v = 0 := by nlinarith [sq_nonneg (M u v)]
        rw [this, neg_zero]
      rw [t0]
      have e : m * S1 - m * S2 / D - x / D * (0 - 1 / 4 * d) = m * (S1 - S2 / D) + x / D * (1 / 4 * d) := by ring
      rw [e]; exact add_nonneg (mul_nonneg hm (sub_nonneg.2 R1)) (by positivity)
    · have e := h.RR u hd D0 hpos hNle hM'.le
      rw [eS2, eS3] at e
      have e' := mul_le_mul_of_nonneg_left e hm
      have : m * ((S2 - S3 ^ 2 / d) / D + S3 ^ 2 / (d * m)) = m * S2 / D + x / D * (S3 ^ 2 / d) := by
        rw [hD] at D0 ⊢
        field_simp; ring
      rw [this] at e'
      have := mul_le_mul_of_nonneg_left cs3 (show 0 ≤ x / D by positivity)
      linarith
  have T1 : 0 ≤ rR k C m * (m * S1 - m * S2 / D - x / D * (S3 - 1 / 4 * d)) := by
    cases hk : C.pos
    · exact mul_nonneg hr (R2 hk)
    · rw [hr0 hk, zero_mul]
  have T2 := mul_nonneg hla (sub_nonneg.2 R1)
  have T3 := mul_nonpos_of_nonneg_of_nonpos hze hY
  have T4 := mul_nonneg (sub_nonneg.2 hka) (div_nonneg ξ0 D0.le)
  set ka := kaR k C m
  set la := laR k C m
  set r := rR k C m
  set ze := zeR k C m
  set g := GR k C c m + (C.j - d) * deR k C
  set a := (k.A : ℝ) / k.Q
  have key : ∀ v ∈ G.neighborFinset u, eR k C c m d (B v) (z v) (N v v) (p v) (-M u v)
      + KR k C C * (M u u * p u * (M u u + N u u) / d + N u u * ((-M u v) * (1 + M u v)))
      = ((1 + 1 / d) * g - a - ka * (m * (1 / d))) + ka / D * ((-M u v) * (1 - -M u v)) - (d - 1) * B v - la * (N v v + p v / d) + la / D * (-M u v) ^ 2
        - r * m * (N v v + p v / d) + r * m / D * (-M u v) ^ 2 + r * (x / D) * (-M u v) - r * (x / D) * (1 / 4)
        + ze * (2 * z v * (-M u v) - z v ^ 2 * (N v v + p v * (1 / d)) - M u u) := by
    intro v _
    unfold eR
    rw [← hp, ← hmu, ← hnu]
    ring
  rw [Finset.sum_congr rfl key]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, ← hdd] at T3 ⊢
  rw [← hS0, hrow]
  have e1 : (1 + 1 / d) * (d * g) = (d + 1) * g := by field_simp
  have e2 : ka * (m * (d * (1 / d))) = ka * m := by field_simp
  have e3 : ka / D * (m * D + ξ) = ka * m + ka * (ξ / D) := by field_simp
  have e4 : ∑ v ∈ G.neighborFinset u, N v v + ∑ v ∈ G.neighborFinset u, p v / d = S1 := by rw [hS1, Finset.sum_add_distrib]
  have e5 : la / D * S2 = la * (S2 / D) := by ring
  have e6 : r * m / D * S2 = r * (m * S2 / D) := by ring
  rw [e3, e4, e5, e6, e1, e2]
  linarith
end Vertex

/-! ### Accounting of lost edges -/

/-- The statement (S) for one graph: there is an independent set `I` with
`a (|V| - |I|) + b ∑ (j_u - c) - ∑ Δ(j_u) (j_u - d_u) ≤ tr M`. -/
def Claim (a b c : ℝ) (De : ℕ → ℝ) {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (j : V → ℕ) (M : Matrix V V ℝ) : Prop :=
  ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧
    a * ((Fintype.card V : ℝ) - I.card) + b * ∑ u, ((j u : ℝ) - c) - ∑ u, De (j u) * ((j u : ℝ) - G.degree u) ≤ M.trace

lemma degree_comap {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (x : {u // u ∈ S}) : (G.comap (Subtype.val : {u // u ∈ S} → V)).degree x + (G.neighborFinset x \ S).card = G.degree x := by
  have h1 : ((G.comap (Subtype.val : {u // u ∈ S} → V)).neighborFinset x).map (Function.Embedding.subtype _)
      = G.neighborFinset x ∩ S := by
    ext w
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj, Function.Embedding.subtype_apply, mem_inter]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨ha, a.2⟩
    · rintro ⟨a, b⟩; exact ⟨⟨w, b⟩, a, rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map (Function.Embedding.subtype _), h1]
  exact Finset.card_inter_add_card_sdiff _ _

/-- the step from the graph induced on `S` to `G`; the edges between `S` and the rest are lost -/
lemma Claim.step {a b c : ℝ} {De : ℕ → ℝ} {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {j : V → ℕ}
    {M : Matrix V V ℝ} (S J : Finset V) {M' : Matrix {u // u ∈ S} {u // u ∈ S} ℝ}
    (hc : Claim a b c De (G.comap (Subtype.val : {u // u ∈ S} → V)) (fun u => j u) M')
    (hJ : G.IsIndepSet (J : Set V)) (hd : Disjoint J S) (hJS : ∀ x ∈ J, ∀ y ∈ S, ¬ G.Adj x y)
    (h : M'.trace + a * ((Fintype.card V : ℝ) - S.card - J.card) + b * (∑ u, ((j u : ℝ) - c) - ∑ u ∈ S, ((j u : ℝ) - c))
      - (∑ u, De (j u) * ((j u : ℝ) - G.degree u) - ∑ u ∈ S, De (j u) * ((j u : ℝ) - G.degree u))
      + ∑ u ∈ S, De (j u) * ((G.neighborFinset u \ S).card : ℝ) ≤ M.trace) :
    Claim a b c De G j M := by
  obtain ⟨I, hI, hb⟩ := hc
  obtain ⟨I', h1, h2⟩ := lift_indep S J hJ hd hJS hI
  refine ⟨I', h1, ?_⟩
  rw [h2]; push_cast
  have e : ∑ u : {u // u ∈ S}, ((j u : ℝ) - c) = ∑ u ∈ S, ((j u : ℝ) - c) := Finset.sum_coe_sort S fun u => (j u : ℝ) - c
  have e2 : ∑ u : {u // u ∈ S}, De (j u) * ((j u : ℝ) - (G.comap (Subtype.val : {u // u ∈ S} → V)).degree u)
      = ∑ u ∈ S, De (j u) * ((j u : ℝ) - G.degree u) + ∑ u ∈ S, De (j u) * ((G.neighborFinset u \ S).card : ℝ) := by
    rw [← Finset.sum_coe_sort S, ← Finset.sum_coe_sort S, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hdg := degree_comap G S u
    have : (G.degree (u : V) : ℝ) = (G.comap (Subtype.val : {u // u ∈ S} → V)).degree u + ((G.neighborFinset u \ S).card : ℝ) := by
      exact_mod_cast hdg.symm
    rw [this]; ring
  rw [e, e2, Fintype.card_coe] at hb
  linarith

/-- `g_u = μ_u - b p_u + Δ(j_u) (j_u - d_u)` -/
noncomputable def gg {V : Type*} [Fintype V] (s : Par) (c : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] (j : V → ℕ) (M : Matrix V V ℝ) (u : V) : ℝ :=
  M u u - s.b * ((j u : ℝ) - c) + s.De (j u) * ((j u : ℝ) - G.degree u)

set_option maxHeartbeats 2000000 in
/-- If no vertex is isolated and `g_u < a + d_u Dm` for all `u`, then some `T_v ≥ 0`. -/
lemma exists_T {s : Par} (hs : Good s) {c : ℝ} (hc : InS s c) {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {j : V → ℕ} {M N : Matrix V V ℝ} (h : Pair G (fun u => (j u : ℝ) - c) M N)
    (hd : ∀ u, 0 < G.degree u) (hj : ∀ u, G.degree u ≤ j u) (hG : ∀ u, gg s c G j M u < s.a + G.degree u * s.Dm) :
    ∃ v, 0 ≤ gg s c G j M v + ∑ u ∈ G.neighborFinset v, gg s c G j M u + (∑ w ∈ far G v, M v w ^ 2) / max (M v v) (N v v) - s.a * G.degree v
      - ∑ w ∈ far G v, s.De (j w) * ((G.neighborFinset w ∩ G.neighborFinset v).card : ℝ) := by
  have sc := sc_of_static hs.st hc
  have b0 := sc.b0
  have b1 := sc.b1
  set p : V → ℝ := fun u => (j u : ℝ) - c with hp
  set m : V → ℝ := fun u => min (M u u) (N u u) with hm
  have m0 : ∀ u, 0 ≤ m u := fun u => le_min (h.M0 u) (h.N0 u)
  have hjr : ∀ u, (G.degree u : ℝ) ≤ j u := fun u => by exact_mod_cast hj u
  -- the sign of p and the value of G = m + h(p)
  have hh : ∀ u, M u u - s.b * p u = m u + s.h c (j u) := by
    intro u
    have h1 : M u u - N u u = (j u : ℝ) - c := h.diag u
    unfold Par.h
    split_ifs with hn
    · have : (s.n : ℝ) + 1 ≤ j u := by exact_mod_cast hn
      have e : m u = N u u := min_eq_right (by linarith [sc.cn])
      rw [e]; simp only [hp]; linarith
    · have : (j u : ℝ) ≤ s.n := by exact_mod_cast not_lt.1 hn
      have e : m u = M u u := min_eq_left (by linarith [sc.nc])
      rw [e]; simp only [hp]; ring
  have gle : ∀ u, m u + s.h c (j u) ≤ s.a + G.degree u * s.Dm - (j u - G.degree u) * s.De (j u) := by
    intro u
    have := hG u
    unfold gg at this
    have e := hh u; simp only [hp] at e
    linarith
  -- j lies in the list
  have inJ : ∀ u, s.j0 ≤ j u ∧ j u < s.j0 + s.del.length := by
    intro u
    by_contra hcon
    have := sc.out (j u) (by omega)
    have h1 := hG u
    unfold gg at h1
    have e := hh u; simp only [hp] at e
    have h2 := mul_nonneg (sc.De0 (j u)) (sub_nonneg.2 (hjr u))
    have h3 := mul_le_mul_of_nonneg_right (hjr u) sc.Dm0
    linarith [m0 u]
  have cell := fun u => sc.cover (j u) (G.degree u) (m u) (inJ u).1 (inJ u).2 (hd u) (hj u) (m0 u) (gle u)
  choose C hC hCj hC1 hC2 hm0 hm1 using cell
  have hin : ∀ u, InC s (C u) (G.degree u) (m u) := fun u => ⟨hC1 u, hC2 u, hm0 u, hm1 u⟩
  have f := fun u => cf sc (hC u) (hin u)
  have hpR : ∀ u, p u = pR (C u) c := fun u => by unfold pR; rw [hCj u]
  have st : ∀ u, M u u = muR (C u) c (m u) ∧ N u u = nuR (C u) c (m u) ∧ max (M u u) (N u u) = m u + apR (C u) c := by
    intro u
    have h1 : M u u - N u u = pR (C u) c := (h.diag u).trans (hpR u)
    have sg := (f u).sg
    unfold muR nuR apR
    split_ifs at sg ⊢
    · have e : m u = N u u := min_eq_right (by linarith)
      rw [e, max_eq_left (by linarith)]; refine ⟨?_, ?_, ?_⟩ <;> linarith
    · have e : m u = M u u := min_eq_left (by linarith)
      rw [e, max_eq_right (by linarith)]; refine ⟨?_, ?_, ?_⟩ <;> linarith
  have Dp : ∀ u, 0 < m u + apR (C u) c := fun u => by
    obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj u).1 (hd u)
    rw [← (st u).2.2]; exact h.D_pos hw
  have hGR : ∀ u, GR s.k (C u) c (m u) = M u u - s.b * p u := fun u => by unfold GR; rw [← (st u).1, hpR]; rfl
  have hde : ∀ u, deR s.k (C u) = s.De (j u) := fun u => by rw [(f u).de, hCj]
  have hgg : ∀ u, GR s.k (C u) c (m u) + ((C u).j - G.degree u) * deR s.k (C u) = gg s c G j M u := fun u => by
    rw [hGR, hde, hCj]; unfold gg; ring
  -- the edge inequality
  have hE : ∀ u v, G.Adj u v → ∃ z z' : ℝ, 0 ≤ z ∧ 0 ≤ z' ∧
      0 ≤ eR s.k (C u) c (m u) (G.degree u) (s.De (j v)) z (N v v) (p v) (-M u v) + eR s.k (C v) c (m v) (G.degree v) (s.De (j u)) z' (N u u) (p u) (-M u v)
        + 2 * KR s.k (C u) (C v) * (-M u v) ^ 3 := by
    intro u v huv
    have mM := minor h.hM u v
    have mN := minor h.hN u v
    rw [h.adj huv] at mN
    have g' : ∀ u, GR s.k (C u) c (m u) ≤ s.a + G.degree u * s.Dm - ((C u).j - G.degree u) * s.De (C u).j := fun u => by
      rw [hGR, hh, hCj]; exact gle u
    have := EI hs hc (hC u) (hC v) (by rw [hCj]; exact (inJ u).2) (by rw [hCj]; exact (inJ v).2) (hin u) (hin v) (m0 u) (m0 v) (t := -M u v)
      ⟨Dp u, Dp v, by rw [← (st u).1, ← (st v).1]; linarith, by rw [← (st u).2.1, ← (st v).2.1]; linarith, g' u, g' v⟩
    rw [hde, hde, ← (st u).2.1, ← (st v).2.1, ← hpR, ← hpR] at this
    exact this
  have hE' : ∀ u v, ∃ q : ℝ × ℝ, 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ (G.Adj u v →
      0 ≤ eR s.k (C u) c (m u) (G.degree u) (s.De (j v)) q.1 (N v v) (p v) (-M u v) + eR s.k (C v) c (m v) (G.degree v) (s.De (j u)) q.2 (N u u) (p u) (-M u v)
        + 2 * KR s.k (C u) (C v) * (-M u v) ^ 3) := by
    intro u v
    by_cases huv : G.Adj u v
    · obtain ⟨z, z', h1, h2, h3⟩ := hE u v huv; exact ⟨(z, z'), h1, h2, fun _ => h3⟩
    · exact ⟨(0, 0), le_refl _, le_refl _, fun h => absurd h huv⟩
  choose Z hZ1 hZ2 hZ using hE'
  -- two families of numbers z, for the two ends of the ordered pairs
  let E1 : V → V → ℝ := fun u v => eR s.k (C u) c (m u) (G.degree u) (s.De (j v)) (Z u v).1 (N v v) (p v) (-M u v)
  let E2 : V → V → ℝ := fun u v => eR s.k (C u) c (m u) (G.degree u) (s.De (j v)) (Z v u).2 (N v v) (p v) (-M u v)
  let K : Matrix V V ℝ := Matrix.of fun u v => KR s.k (C u) (C v)
  have hEsum : 0 ≤ ∑ u, ∑ v ∈ G.neighborFinset u, (E1 u v + E2 u v + 2 * (K u v * (-M u v) ^ 3)) := by
    have h1 := Finset.sum_nonneg fun u (_ : u ∈ (univ : Finset V)) => Finset.sum_nonneg fun v (hv : v ∈ G.neighborFinset u) => hZ u v (by simpa using hv)
    have h2 := sum_adj_comm G E2
    simp only [Finset.sum_add_distrib] at h1 ⊢
    have e : ∑ u, ∑ v ∈ G.neighborFinset u, eR s.k (C v) c (m v) (G.degree v) (s.De (j u)) (Z u v).2 (N u u) (p u) (-M u v) = ∑ u, ∑ v ∈ G.neighborFinset u, E2 v u := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      simp only [E2]; rw [h.Mc v u]
    have e' : ∑ u, ∑ v ∈ G.neighborFinset u, 2 * KR s.k (C u) (C v) * (-M u v) ^ 3 = ∑ u, ∑ v ∈ G.neighborFinset u, 2 * (K u v * (-M u v) ^ 3) :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by simp only [K, Matrix.of_apply]; ring
    rw [e, e', ← h2] at h1
    exact h1
  -- the kernel
  have hK : K.PosSemidef := by
    have dsum : ∀ (n : ℕ) (t u v : List ℤ), t.length ≤ n → dot t u v = ∑ i : Fin n, t.getD i 0 * (u.getD i 0 * v.getD i 0) := by
      intro n
      induction n with
      | zero => intro t u v ht; have : t = [] := by simpa using ht
                subst this; simp [dot]
      | succ n ih =>
        intro t u v ht
        rcases t with _ | ⟨t, l⟩
        · simp [dot]
        rcases u with _ | ⟨x, u⟩
        · simp [dot]
        rcases v with _ | ⟨y, v⟩
        · simp [dot]
        rw [Fin.sum_univ_succ]
        show t * (x * y) + dot l u v = _
        rw [ih l u v (by simpa using ht)]; simp
    have nn : ∀ i : Fin 8, (0 : ℝ) ≤ ((s.k.th.getD i 0 : ℤ) : ℝ) / s.k.Q := by
      intro i
      refine div_nonneg ?_ sc.Q0.le
      have : 0 ≤ s.k.th.getD i 0 := by
        rcases lt_or_ge (i : ℕ) s.k.th.length with hl | hl
        · rw [List.getD_eq_getElem _ _ hl]; exact sc.th0 _ (List.getElem_mem hl)
        · rw [List.getD_eq_default _ _ hl]
      exact_mod_cast this
    have := posSemidef_gram (V := V) (fun i : Fin 8 => ((s.k.th.getD i 0 : ℤ) : ℝ) / s.k.Q) nn (fun i u => (((C u).w.getD i 0 : ℤ) : ℝ))
    convert this using 1
    ext u v
    simp only [K, Matrix.of_apply, KR]
    rw [dsum 8 _ _ _ sc.thl]
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hS := h.schur hd hK
  -- the sum at each vertex
  have hV : ∀ (Y : V → V → ℝ), (∀ u v, 0 ≤ Y u v) → ∀ u, ∑ v ∈ G.neighborFinset u, (eR s.k (C u) c (m u) (G.degree u) (s.De (j v)) (Y u v) (N v v) (p v) (-M u v)
      + KR s.k (C u) (C u) * (M u u * p u * (M u u + N u u) / G.degree u + N u u * ((-M u v) * (1 + M u v))))
      ≤ (G.degree u + 1) * gg s c G j M u - s.a * G.degree u + (∑ w ∈ far G u, M u w ^ 2) / max (M u u) (N u u)
        - (G.degree u - 1) * ∑ v ∈ G.neighborFinset u, s.De (j v) := by
    intro Y hY u
    have := vertex_sum h u (hd u) s.k (C u) c (m u) (m0 u) (hpR u) (st u).1 (st u).2.1 (f u).sg (Dp u) (f u).ka1 (f u).la (f u).r (f u).r0 (f u).ze
      (fun v => s.De (j v)) (Y u) (hY u)
    rw [hgg, ← (st u).2.2] at this
    exact this
  have V1 := Finset.sum_le_sum fun u (_ : u ∈ (univ : Finset V)) => hV (fun u v => (Z u v).1) (fun u v => hZ1 u v) u
  have V2 := Finset.sum_le_sum fun u (_ : u ∈ (univ : Finset V)) => hV (fun u v => (Z v u).2) (fun u v => hZ2 v u) u
  have tot : 0 ≤ ∑ u, ((G.degree u + 1) * gg s c G j M u - s.a * G.degree u + (∑ w ∈ far G u, M u w ^ 2) / max (M u u) (N u u)
        - (G.degree u - 1) * ∑ v ∈ G.neighborFinset u, s.De (j v)) := by
    have e : ∑ u, ∑ v ∈ G.neighborFinset u, (K u u * M u u * p u * (M u u + N u u) / G.degree u + K u u * N u u * ((-M u v) * (1 + M u v)) - K u v * (-M u v) ^ 3)
        = ∑ u, ∑ v ∈ G.neighborFinset u, KR s.k (C u) (C u) * (M u u * p u * (M u u + N u u) / G.degree u + N u u * ((-M u v) * (1 + M u v)))
          - ∑ u, ∑ v ∈ G.neighborFinset u, K u v * (-M u v) ^ 3 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [K, Matrix.of_apply]; ring
    rw [e] at hS
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hEsum
    simp only [Finset.sum_add_distrib] at V1 V2
    simp only [← Finset.mul_sum] at hS V1 V2 ⊢
    have V1' : ∑ u, ∑ v ∈ G.neighborFinset u, E1 u v + _ ≤ _ := V1
    have V2' : ∑ u, ∑ v ∈ G.neighborFinset u, E2 u v + _ ≤ _ := V2
    linarith
  by_contra hcon
  push Not at hcon
  have hneg := Finset.sum_lt_sum_of_nonempty (univ_nonempty (α := V)) fun v _ => hcon v
  have L := lost_edges G (fun v => s.De (j v)) (fun v => sc.De0 (j v))
  have e : ∑ v, (gg s c G j M v + ∑ u ∈ G.neighborFinset v, gg s c G j M u) = ∑ u, (G.degree u + 1) * gg s c G j M u := by
    have h2 := sum_adj_comm G fun u _ => gg s c G j M u
    simp only [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul] at h2
    simp only [Finset.sum_add_distrib, add_mul, one_mul]
    linarith
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const_zero] at hneg tot e
  linarith

set_option maxHeartbeats 1000000 in
/-- **Theorem (S)** for one slice. -/
theorem ind {s : Par} (hs : Good s) {c : ℝ} (hc : InS s c) (k : ℕ) : ∀ (V : Type u) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (j : V → ℕ), Fintype.card V = k → (∀ v, G.degree v ≤ j v) →
    ∀ M N : Matrix V V ℝ, Pair G (fun u => (j u : ℝ) - c) M N → Claim s.a s.b c s.De G j M := by
  have sc := sc_of_static hs.st hc
  have b0 := sc.b0
  have b1 := sc.b1
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro V _ _ G _ j hk hj M N h
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨∅, by simp, by simp [Matrix.trace]⟩
  have pn0 : ∀ u, 0 ≤ s.De (j u) * ((j u : ℝ) - G.degree u) := fun u => mul_nonneg (sc.De0 _) (sub_nonneg.2 (by exact_mod_cast hj u))
  have IH : ∀ (S : Finset V), S.card < Fintype.card V → ∀ (M' N' : Matrix {u // u ∈ S} {u // u ∈ S} ℝ),
      Pair (G.comap (Subtype.val : {u // u ∈ S} → V)) (fun u => (j u : ℝ) - c) M' N' →
      Claim s.a s.b c s.De (G.comap (Subtype.val : {u // u ∈ S} → V)) (fun u => j u) M' := by
    intro S hS M' N' h'
    refine ih _ (by rw [← hk]; exact hS) _ _ _ (Fintype.card_coe S) (fun v => ?_) M' N' h'
    have := degree_comap G S v
    have := hj v
    omega
  have er : ∀ (x : V) (f : V → ℝ), ∑ u, f u = f x + ∑ u ∈ univ.erase x, f u := fun x f =>
    (Finset.add_sum_erase _ f (mem_univ x)).symm
  have ce : ∀ x : V, ((univ.erase x).card : ℝ) = Fintype.card V - 1 := fun x => by
    rw [Finset.card_erase_of_mem (mem_univ x), Finset.card_univ, Nat.cast_sub Fintype.card_pos]; simp
  have cl : ∀ x : V, (univ.erase x).card < Fintype.card V := fun x => by
    rw [Finset.card_erase_of_mem (mem_univ x), Finset.card_univ]
    exact Nat.sub_lt Fintype.card_pos one_pos
  -- the edges lost by deleting one vertex
  have lost1 : ∀ x : V, ∑ u ∈ univ.erase x, s.De (j u) * ((G.neighborFinset u \ univ.erase x).card : ℝ) ≤ G.degree x * s.Dm := by
    intro x
    have s1 : ∀ u ∈ univ.erase x, s.De (j u) * ((G.neighborFinset u \ univ.erase x).card : ℝ) ≤ if u ∈ G.neighborFinset x then s.Dm else 0 := by
      intro u _
      by_cases hux : G.Adj x u
      · have : G.neighborFinset u \ univ.erase x = {x} := by
          ext w; simp only [mem_sdiff, SimpleGraph.mem_neighborFinset, mem_erase, mem_univ, and_true, not_not, mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hux.symm, h⟩⟩
        rw [this, if_pos (by simpa using hux)]; simp; exact sc.DeD (j u)
      · have : G.neighborFinset u \ univ.erase x = ∅ := by
          ext w; simp only [mem_sdiff, SimpleGraph.mem_neighborFinset, mem_erase, mem_univ, and_true, not_not, Finset.notMem_empty, iff_false]
          rintro ⟨h1, rfl⟩; exact hux h1.symm
        rw [this, if_neg (by simpa using hux)]; simp
    refine (Finset.sum_le_sum s1).trans ((Finset.sum_le_univ_sum_of_nonneg fun w => by split_ifs; exacts [sc.Dm0, le_refl _]).trans (le_of_eq ?_))
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
  -- (i) an isolated vertex
  by_cases h1 : ∃ x, G.degree x = 0
  · obtain ⟨x, hx⟩ := h1
    obtain ⟨M', N', h', ht⟩ := h.del (univ.erase x)
    refine (IH _ (cl x) M' N' h').step _ {x} (by simp) (by simp) ?_ ?_
    · intro a ha w _ hadj
      rw [Finset.mem_singleton.1 ha] at hadj
      have : 0 < G.degree x := (G.degree_pos_iff_exists_adj x).2 ⟨w, hadj⟩
      omega
    · have m0 := h.M0 x
      have n0 := h.N0 x
      have hd : M x x - N x x = (j x : ℝ) - c := h.diag x
      have l1 := lost1 x
      rw [hx] at l1; push_cast at l1; rw [zero_mul] at l1
      have e1 : M.trace = M x x + ∑ u ∈ univ.erase x, M u u := er x fun u => M u u
      rw [e1, er x fun u => (j u : ℝ) - c, er x fun u => s.De (j u) * ((j u : ℝ) - G.degree u), ce x, Finset.card_singleton]; push_cast
      have : s.b * ((j x : ℝ) - c) ≤ M x x := by
        rcases le_total 0 ((j x : ℝ) - c) with h0 | h0
        · nlinarith
        · nlinarith
      have := pn0 x
      linarith
  push Not at h1
  -- (ii) peeling
  by_cases h2 : ∃ x, s.a + G.degree x * s.Dm ≤ gg s c G j M x
  · obtain ⟨x, hx⟩ := h2
    obtain ⟨M', N', h', ht⟩ := h.del (univ.erase x)
    refine (IH _ (cl x) M' N' h').step _ ∅ (by simp) (by simp) (by simp) ?_
    have l1 := lost1 x
    have e1 : M.trace = M x x + ∑ u ∈ univ.erase x, M u u := er x fun u => M u u
    rw [e1, er x fun u => (j u : ℝ) - c, er x fun u => s.De (j u) * ((j u : ℝ) - G.degree u), ce x, Finset.card_empty]; push_cast
    unfold gg at hx
    linarith
  push Not at h2
  -- (iii) some T_v is nonnegative
  have dpos : ∀ u, 0 < G.degree u := fun u => Nat.pos_of_ne_zero (h1 u)
  obtain ⟨v, hv⟩ := exists_T hs hc h dpos hj h2
  obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).1 (dpos v)
  obtain ⟨M', N', h', ht⟩ := h.del_nbhd (h.D_pos hw)
  have hcard : (Fintype.card V : ℝ) = 1 + G.degree v + (far G v).card := by
    have := split_sum G v (fun _ => (1:ℝ)); simpa using this
  have hlt : (far G v).card < Fintype.card V := by
    have : ((far G v).card : ℝ) < Fintype.card V := by
      rw [hcard]; have : (0:ℝ) ≤ G.degree v := by positivity
      linarith
    exact_mod_cast this
  refine (IH _ hlt M' N' h').step _ {v} (by simp) (by simp [far]) ?_ ?_
  · intro a ha z hz hadj
    rw [Finset.mem_singleton.1 ha] at hadj
    simp only [far, mem_filter, mem_univ, true_and] at hz
    exact hz.2 hadj
  · have l0 : ∑ u ∈ far G v, s.De (j u) * ((G.neighborFinset u \ far G v).card : ℝ)
        = ∑ u ∈ far G v, s.De (j u) * ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu : u ≠ v ∧ ¬ G.Adj v u := by simpa [far] using hu
      congr 3
      ext x; simp only [far, mem_sdiff, mem_inter, SimpleGraph.mem_neighborFinset, mem_filter, mem_univ, true_and, not_and, not_not]
      constructor
      · rintro ⟨a1, a2⟩
        refine ⟨a1, a2 ?_⟩
        rintro rfl; exact hu.2 a1.symm
      · rintro ⟨a1, a2⟩; exact ⟨a1, fun _ => a2⟩
    have e1 : M.trace = M v v + ∑ u ∈ G.neighborFinset v, M u u + ∑ u ∈ far G v, M u u := split_sum G v fun u => M u u
    rw [e1, split_sum G v fun u => (j u : ℝ) - c, split_sum G v fun u => s.De (j u) * ((j u : ℝ) - G.degree u), hcard, Finset.card_singleton, l0]; push_cast
    have g2 : ∑ u ∈ G.neighborFinset v, gg s c G j M u = ∑ u ∈ G.neighborFinset v, M u u - s.b * ∑ u ∈ G.neighborFinset v, ((j u : ℝ) - c)
        + ∑ u ∈ G.neighborFinset v, s.De (j u) * ((j u : ℝ) - G.degree u) := by
      unfold gg; rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [g2] at hv
    unfold gg at hv
    linarith

/-- An accepted certificate proves `LE(G) ≥ (8/5) τ(G)` for every graph whose mean degree lies in its slice. -/
theorem lapEnergy_of_good {s : Par} (hs : Good s) {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : InS s (2 * (G.edgeFinset.card : ℝ) / Fintype.card V)) :
    8 / 5 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  obtain ⟨M, N, hM, hN, hMN, hX, tM, tN, -⟩ := parts (G.isHermitian_lapMatrix ℝ) (2 * (G.edgeFinset.card : ℝ) / Fintype.card V)
  have hX2 : M - N = diagonal (fun u => (G.degree u : ℝ) - 2 * (G.edgeFinset.card : ℝ) / Fintype.card V) - G.adjMatrix ℝ := by
    rw [hX]; ext a b
    by_cases h : a = b <;> simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, h]
  obtain ⟨I, hI, h⟩ := ind hs hc _ V G (fun u => G.degree u) rfl (fun u => le_refl _) M N ⟨hM, hN, hMN, hX2⟩
  have hα : (I.card : ℝ) ≤ G.indepNum := by exact_mod_cast hI.card_le_indepNum
  have htr : M.trace - N.trace = 0 := by
    rw [← Matrix.trace_sub, hX2, Matrix.trace_sub, Matrix.trace_diagonal, sum_shift G]; simp
  rw [sum_shift G, (sc_of_static hs.st hc).a45] at h
  simp only [sub_self, mul_zero, Finset.sum_const_zero, add_zero, sub_zero] at h
  have : lapEnergy G = M.trace + N.trace := by
    rw [tM, tN, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => abs_split _ _
  rw [this]; linarith
end El
#print axioms El.lapEnergy_of_good
