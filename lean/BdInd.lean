/- Bounded mean degree: the induction. -/
import BdCore
import Frac2

open Finset Matrix
open Kron LapEnergy

universe u

namespace Bdg
open Edge2 (Claim Claim.step)

/-- degrees drop in an induced subgraph -/
lemma comap_deg_le {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : {u // u ∈ S}) :
    (G.comap (Subtype.val : {u // u ∈ S} → V)).degree v ≤ G.degree (v : V) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn Subtype.val (fun w hw => ?_) (Subtype.val_injective.injOn)
  simpa using hw

/-- If all degrees are at least 2 and all `G_v < a`, then some `T_v ≥ 0`. -/
lemma exists_T {s : Par} (hs : Good s) {a b : ℝ} (hab : AB s.n a b) {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p : V → ℝ} {M N : Matrix V V ℝ} (h : Pair G p M N)
    (hd : ∀ u, 2 ≤ G.degree u) (hp : ∀ u, (G.degree u : ℝ) - s.cN / s.cD ≤ p u) (hG : ∀ u, M u u - b * p u < a) :
    ∃ v, 0 ≤ (M v v - b * p v) + ∑ u ∈ G.neighborFinset v, (M u u - b * p u)
      + (∑ w ∈ far G v, M v w ^ 2) / max (M v v) (N v v) - a * G.degree v := by
  have sc := sc_of_static hs.st
  have b1 := hab.b1
  have a1 := hab.a1
  have ba := hab.ba
  have hab2 := hab.ab
  have n3 := hab.n3
  set ρ : ℝ := s.n / (s.n - 1) with hρ
  have pos : (0 : ℝ) < s.n - 1 := by linarith
  have ρb : b * ρ = a := by rw [hρ, ← mul_div_assoc, ← hab.abn]; field_simp
  have ρ1 : ρ = 1 + 1 / (s.n - 1) := by rw [hρ]; field_simp; ring
  have ρ0 : 1 ≤ ρ := by rw [ρ1]; have : 0 < 1 / ((s.n : ℝ) - 1) := by positivity
                        linarith
  -- bounds for the state of a vertex
  have pu : ∀ u, p u ≤ 2 := fun u => by
    by_contra hc; push Not at hc
    have := h.diag u; have := h.N0 u; have := hG u
    nlinarith [mul_nonneg (show 0 ≤ 1 - b by linarith) (show 0 ≤ p u - 2 by linarith)]
  have pl : ∀ u, -ρ ≤ p u := fun u => by
    by_contra hc; push Not at hc
    have := h.M0 u; have := hG u
    nlinarith [mul_nonneg (show 0 ≤ b by linarith) (show 0 ≤ -ρ - p u by linarith)]
  have Mb : ∀ u, M u u ≤ 2 := fun u => by
    have := mul_le_mul_of_nonneg_left (pu u) (show 0 ≤ b by linarith)
    linarith [hG u]
  have Nb : ∀ u, N u u ≤ ρ := fun u => by
    have h1 := h.diag u; have := hG u
    rcases le_total 0 (p u) with h0 | h0
    · have := mul_nonneg (show 0 ≤ 1 - b by linarith) h0
      linarith
    · have := mul_nonneg (show 0 ≤ 1 - b by linarith) (show 0 ≤ p u + ρ by linarith [pl u])
      linarith
  -- choose a cell for every vertex
  have cell : ∀ u, ∃ c ∈ s.cells, c.d1 ≤ G.degree u ∧ G.degree u ≤ c.d2 ∧ InC s c (p u) (min (M u u) (N u u)) := by
    intro u
    have h1 := h.diag u; have := hG u
    refine cover sc hab (hd u) (hp u) (pl u) (pu u) (le_min (h.M0 u) (h.N0 u)) (fun h0 => ?_) (fun h0 => ?_)
    · rw [min_eq_right (by linarith)]; linarith
    · rw [min_eq_left (by linarith)]; linarith
  choose c hc hc1 hc2 hin using cell
  set m : V → ℝ := fun u => min (M u u) (N u u) with hm
  have m0 : ∀ u, 0 ≤ m u := fun u => le_min (h.M0 u) (h.N0 u)
  have st : ∀ u, M u u = muR (c u) (p u) (m u) ∧ N u u = nuR (c u) (p u) (m u) ∧ max (M u u) (N u u) = m u + apR (c u) (p u) ∧
      M u u - b * p u = GR b (c u) (p u) (m u) := by
    intro u
    have h1 := h.diag u
    have sg := (hin u).sg
    unfold muR nuR apR GR
    split_ifs at sg ⊢
    · have e : m u = N u u := min_eq_right (by linarith)
      rw [e, max_eq_left (by linarith)]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · have e : m u = M u u := min_eq_left (by linarith)
      rw [e, max_eq_right (by linarith)]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have Dp : ∀ u, 0 < m u + apR (c u) (p u) := fun u => by
    obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj u).1 (by have := hd u; omega)
    rw [← (st u).2.2.1]; exact h.D_pos hw
  let E : V → V → ℝ := fun u v => eR a b s.Q (c u) (p u) (m u) (G.degree u) (G.degree v) (M v v) (N v v) (p v) (-M u v)
  -- the edge inequality
  have hE : ∀ u, ∀ v ∈ G.neighborFinset u, 0 ≤ E u v + E v u := by
    intro u v huv
    have huv : G.Adj u v := by simpa using huv
    have mM := minor h.hM u v
    have mN := minor h.hN u v
    rw [h.adj huv] at mN
    have t1 : (-M u v) ^ 2 ≤ 2 ^ 2 := by
      have := mul_le_mul (Mb u) (Mb v) (h.M0 v) (by norm_num)
      linarith
    have t2 : (1 + M u v) ^ 2 ≤ ρ ^ 2 := by
      have := mul_le_mul (Nb u) (Nb v) (h.N0 v) (by linarith)
      linarith
    have t2' := (abs_le.1 (abs_le_of_sq_le_sq t2 (by linarith))).2
    have := EI hs hab (hc u) (hc v) ⟨hc1 u, hc2 u⟩ ⟨hc1 v, hc2 v⟩ (m0 u) (m0 v) (hin u) (hin v) (t := -M u v)
      ⟨Dp u, Dp v, by rw [ρ1] at t2'; linarith, (abs_le.1 (abs_le_of_sq_le_sq t1 (by norm_num))).2,
        by rw [← (st u).1, ← (st v).1]; linarith, by rw [← (st u).2.1, ← (st v).2.1]; linarith,
        by rw [← (st u).2.2.2]; exact (hG u).le, by rw [← (st v).2.2.2]; exact (hG v).le⟩
    rw [← (st u).1, ← (st v).1, ← (st u).2.1, ← (st v).2.1] at this
    show 0 ≤ E u v + eR a b s.Q (c v) (p v) (m v) (G.degree v) (G.degree u) (M u u) (N u u) (p u) (-M v u)
    rw [h.Mc v u]; exact this
  have hEsum : 0 ≤ ∑ u, ∑ v ∈ G.neighborFinset u, E u v := by
    have h1 := Finset.sum_nonneg fun u (_ : u ∈ (univ : Finset V)) => Finset.sum_nonneg (hE u)
    have h2 := sum_adj_comm G E
    simp only [Finset.sum_add_distrib] at h1
    linarith
  -- sum at each vertex
  have hV : ∀ u, ∑ v ∈ G.neighborFinset u, E u v
      ≤ (G.degree u + 1) * (M u u - b * p u) - a * G.degree u + (∑ w ∈ far G u, M u w ^ 2) / max (M u u) (N u u) := by
    intro u
    obtain ⟨k, l, q, r, r0, -, -⟩ := mult_ok sc (hc u) (hin u)
    have := vertex_sum h u (by have := hd u; omega) a b s.Q (c u) (m u) (m0 u) (st u).1 (st u).2.1 (hin u).sg (Dp u) k.2 l q r r0
    rw [(st u).2.2.1, (st u).2.2.2]; exact this
  have hsum := Finset.sum_le_sum fun u (_ : u ∈ (univ : Finset V)) => hV u
  by_contra hcon
  push Not at hcon
  have hneg := Finset.sum_lt_sum_of_nonempty (univ_nonempty (α := V)) fun v _ => hcon v
  have e : ∑ v, ((M v v - b * p v) + ∑ u ∈ G.neighborFinset v, (M u u - b * p u)
      + (∑ w ∈ far G v, M v w ^ 2) / max (M v v) (N v v) - a * G.degree v)
      = ∑ u, ((G.degree u + 1) * (M u u - b * p u) - a * G.degree u + (∑ w ∈ far G u, M u w ^ 2) / max (M u u) (N u u)) := by
    have h2 := sum_adj_comm G fun u _ => M u u - b * p u
    simp only [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul] at h2
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, add_mul, one_mul] at h2 ⊢
    linarith
  rw [e] at hneg
  simp only [Finset.sum_const_zero] at hneg
  linarith

/-- **The inequality (S_c)**: if `p u ≥ deg u - c` for all `u`, then `tr (diagonal p - A)^+ ≥ a τ + b tr p`. -/
theorem ind {s : Par} (hs : Good s) {a b : ℝ} (hab : AB s.n a b) (k : ℕ) : ∀ (V : Type u) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ), Fintype.card V = k → (∀ u, (G.degree u : ℝ) - s.cN / s.cD ≤ p u) →
    ∀ M N : Matrix V V ℝ, Pair G p M N → Claim a b G p M := by
  have b1 := hab.b1
  have a1 := hab.a1
  have ba := hab.ba
  have hab2 := hab.ab
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro V _ _ G _ p hk hp M N h
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨∅, by simp, by simp [Matrix.trace]⟩
  have IH : ∀ (S : Finset V), S.card < Fintype.card V → ∀ (M' N' : Matrix {u // u ∈ S} {u // u ∈ S} ℝ),
      Pair (G.comap (Subtype.val : {u // u ∈ S} → V)) (fun u => p u) M' N' →
      Claim a b (G.comap (Subtype.val : {u // u ∈ S} → V)) (fun u => p u) M' := by
    intro S hS M' N' h'
    refine ih _ (by rw [← hk]; exact hS) _ _ _ (Fintype.card_coe S) (fun v => ?_) M' N' h'
    have : ((G.comap (Subtype.val : {u // u ∈ S} → V)).degree v : ℝ) ≤ G.degree (v : V) := by exact_mod_cast comap_deg_le G S v
    linarith [hp v]
  have er : ∀ (x : V) (f : V → ℝ), ∑ u, f u = f x + ∑ u ∈ univ.erase x, f u := fun x f =>
    (Finset.add_sum_erase _ f (mem_univ x)).symm
  have ce : ∀ x : V, ((univ.erase x).card : ℝ) = Fintype.card V - 1 := fun x => by
    rw [Finset.card_erase_of_mem (mem_univ x), Finset.card_univ, Nat.cast_sub Fintype.card_pos]; simp
  have cl : ∀ x : V, (univ.erase x).card < Fintype.card V := fun x => by
    rw [Finset.card_erase_of_mem (mem_univ x), Finset.card_univ]
    exact Nat.sub_lt Fintype.card_pos one_pos
  -- (i) an isolated vertex
  by_cases h1 : ∃ x, G.degree x = 0
  · obtain ⟨x, hx⟩ := h1
    obtain ⟨M', N', h', ht⟩ := h.del (univ.erase x)
    refine (IH _ (cl x) M' N' h').step _ {x} (by simp) (by simp) ?_ ?_
    · intro y hy z _ hadj
      rw [Finset.mem_singleton.1 hy] at hadj
      have : 0 < G.degree x := (G.degree_pos_iff_exists_adj x).2 ⟨z, hadj⟩
      omega
    · have m0 := h.M0 x
      have n0 := h.N0 x
      have hd := h.diag x
      have e1 : M.trace = M x x + ∑ u ∈ univ.erase x, M u u := er x fun u => M u u
      rw [e1, er x p, ce x, Finset.card_singleton]; push_cast
      have : b * p x ≤ M x x := by
        rcases le_total 0 (p x) with h0 | h0 <;> nlinarith
      linarith
  push Not at h1
  -- (ii) a vertex with large G_x
  by_cases h2 : ∃ x, a ≤ M x x - b * p x
  · obtain ⟨x, hx⟩ := h2
    obtain ⟨M', N', h', ht⟩ := h.del (univ.erase x)
    refine (IH _ (cl x) M' N' h').step _ ∅ (by simp) (by simp) (by simp) ?_
    have e1 : M.trace = M x x + ∑ u ∈ univ.erase x, M u u := er x fun u => M u u
    rw [e1, er x p, ce x, Finset.card_empty]; push_cast
    linarith
  push Not at h2
  -- (iii) a vertex of degree 1
  by_cases h3 : ∃ x, G.degree x = 1
  · obtain ⟨x, hx⟩ := h3
    obtain ⟨y, hy, huniq⟩ := G.degree_eq_one_iff_existsUnique_adj.1 hx
    set S := (univ.erase x).erase y with hS
    have hyx : y ∈ univ.erase x := by simp [hy.ne']
    obtain ⟨M', N', h', ht⟩ := h.del S
    have e2 : ∀ f : V → ℝ, ∑ u, f u = f x + f y + ∑ u ∈ S, f u := fun f => by
      rw [er x f, ← Finset.add_sum_erase _ f hyx]; ring
    have cS : (S.card : ℝ) = Fintype.card V - 2 := by
      have := e2 fun _ => 1
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at this; linarith
    have cS' : S.card < Fintype.card V := by
      have : (S.card : ℝ) < Fintype.card V := by linarith
      exact_mod_cast this
    refine (IH _ cS' M' N' h').step _ {x} (by simp) (by simp [hS]) ?_ ?_
    · intro w hw z hz hadj
      rw [Finset.mem_singleton.1 hw] at hadj
      have := huniq z hadj
      simp [hS, this] at hz
    · have e1 : M.trace = M x x + M y y + ∑ u ∈ S, M u u := e2 fun u => M u u
      rw [e1, e2 p, cS, Finset.card_singleton]; push_cast
      suffices a + b * (p x + p y) ≤ M x x + M y y by linarith
      have q1 := minor h.hM x y
      have q2 := minor h.hN x y
      rw [h.adj hy] at q2
      have mx := h.M0 x; have my := h.M0 y; have nx := h.N0 x; have ny := h.N0 y
      have r1 : (2 * M x y) ^ 2 ≤ (M x x + M y y) ^ 2 := by nlinarith [sq_nonneg (M x x - M y y)]
      have r2 : (2 * (1 + M x y)) ^ 2 ≤ (N x x + N y y) ^ 2 := by nlinarith [sq_nonneg (N x x - N y y)]
      have r1 := (abs_le.1 (abs_le_of_sq_le_sq r1 (by linarith))).1
      have r2 := (abs_le.1 (abs_le_of_sq_le_sq r2 (by linarith))).2
      have s1 := mul_nonneg (show 0 ≤ 1 - b by linarith) (show 0 ≤ M x x + M y y + N x x + N y y - 2 by linarith)
      have s2 := mul_nonneg (show 0 ≤ 2 * b - 1 by linarith) (show 0 ≤ N x x + N y y by linarith)
      have d1 := h.diag x; have d2 := h.diag y
      rw [← d1, ← d2]
      linarith
  push Not at h3
  -- (iv) all degrees are at least 2
  obtain ⟨v, hv⟩ := exists_T hs hab h (fun u => by have := h1 u; have := h3 u; omega) hp h2
  have hdv : 0 < G.degree v := by have := h1 v; omega
  obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).1 hdv
  obtain ⟨M', N', h', ht⟩ := h.del_nbhd (h.D_pos hw)
  have hcard : (Fintype.card V : ℝ) = 1 + G.degree v + (far G v).card := by
    have := split_sum G v (fun _ => (1:ℝ)); simpa using this
  have hlt : (far G v).card < Fintype.card V := by
    have : ((far G v).card : ℝ) < Fintype.card V := by
      rw [hcard]; have : (0:ℝ) ≤ G.degree v := by positivity
      linarith
    exact_mod_cast this
  refine (IH _ hlt M' N' h').step _ {v} (by simp) (by simp [far]) ?_ ?_
  · intro x hx z hz hadj
    rw [Finset.mem_singleton.1 hx] at hadj
    simp only [far, mem_filter, mem_univ, true_and] at hz
    exact hz.2 hadj
  · have e1 : M.trace = M v v + ∑ u ∈ G.neighborFinset v, M u u + ∑ u ∈ far G v, M u u := split_sum G v fun u => M u u
    rw [e1, split_sum G v p, hcard, Finset.card_singleton]; push_cast
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hv
    linarith

/-- An accepted certificate for `n` and `c = cN/cD` proves `LE(G) ≥ 4n/(3n-2) τ(G)` for mean degree at most `c`. -/
theorem lapEnergy_of_good {s : Par} (hs : Good s) {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : 2 * (G.edgeFinset.card : ℝ) / Fintype.card V ≤ s.cN / s.cD) :
    4 * s.n / (3 * s.n - 2) * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  obtain ⟨M, N, hM, hN, hMN, hX, tM, tN, -⟩ := parts (G.isHermitian_lapMatrix ℝ) (2 * (G.edgeFinset.card : ℝ) / Fintype.card V)
  have hX2 : M - N = diagonal (fun u => (G.degree u : ℝ) - 2 * (G.edgeFinset.card : ℝ) / Fintype.card V) - G.adjMatrix ℝ := by
    rw [hX]; ext a b
    by_cases h : a = b <;> simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, h]
  obtain ⟨I, hI, h⟩ := ind hs (AB.mk' s.n (sc_of_static hs.st).n3) _ V G _ rfl (fun u => by linarith) M N ⟨hM, hN, hMN, hX2⟩
  have hα : (I.card : ℝ) ≤ G.indepNum := by exact_mod_cast hI.card_le_indepNum
  have htr : M.trace - N.trace = 0 := by
    rw [← Matrix.trace_sub, hX2, Matrix.trace_sub, Matrix.trace_diagonal, sum_shift G]; simp
  rw [sum_shift G] at h
  have : lapEnergy G = M.trace + N.trace := by
    rw [tM, tN, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => abs_split _ _
  rw [this]
  have n3 : (3 : ℝ) ≤ s.n := by exact_mod_cast (sc_of_static hs.st).n3
  have e : (4 * s.n / (3 * s.n - 2) : ℝ) = 2 * (2 * s.n / (3 * s.n - 2)) := by ring
  have : 0 ≤ 2 * (s.n : ℝ) / (3 * s.n - 2) := div_nonneg (by linarith) (by linarith)
  have := mul_le_mul_of_nonneg_left hα this
  rw [e]; linarith
end Bdg
