/- The theorem of Kumar and Pragada, `‖A‖_* ≥ 2 τ(G)`, with a proof in the style of theirs, and LE + QE ≥ 2 ‖A‖_* ≥ 4 τ. -/
import MatrixFacts
import Frac2
import EnergyTools

open Matrix Finset

universe u

namespace LapEnergy
open Edge2 (Claim Claim.step)

/-- the inequality for one edge -/
lemma kp_edge {h k t : ℝ} (hh : 0 < h) (hk : 0 < k) (h1 : t ^ 2 ≤ h * k) (h2 : (1 - t) ^ 2 ≤ h * k) :
    0 ≤ (h - 1 + t * (1 - t) / h) + (k - 1 + t * (1 - t) / k) := by
  set S := h + k with hS
  have S0 : 0 < S := by linarith
  have Y0 : 0 < h * k := mul_pos hh hk
  have e : t * (1 - t) / h + t * (1 - t) / k = t * (1 - t) * S / (h * k) := by rw [hS]; field_simp; ring
  obtain ⟨a1, a2⟩ := abs_le.1 (abs_le_of_sq_le_sq (show (2 * t) ^ 2 ≤ S ^ 2 by nlinarith [sq_nonneg (h - k)]) S0.le)
  obtain ⟨b1, b2⟩ := abs_le.1 (abs_le_of_sq_le_sq (show (2 * (1 - t)) ^ 2 ≤ S ^ 2 by nlinarith [sq_nonneg (h - k)]) S0.le)
  suffices 0 ≤ S - 2 + t * (1 - t) * S / (h * k) by rw [← e] at this; linarith
  have key : ∀ s : ℝ, s ≤ 0 → (1 - s) ^ 2 ≤ h * k → 2 * (1 - s) ≤ S → 0 ≤ S - 2 + s * (1 - s) * S / (h * k) := by
    intro s hs hy hS2
    have q : s * S / (1 - s) ≤ s * (1 - s) * S / (h * k) := by
      rw [div_le_div_iff₀ (by linarith) Y0]
      have := mul_nonneg (mul_nonneg (neg_nonneg.2 hs) S0.le) (sub_nonneg.2 hy)
      linarith
    have q2 : S - 2 + s * S / (1 - s) = (S - 2 * (1 - s)) / (1 - s) := by
      have : 1 - s ≠ 0 := by linarith
      field_simp; ring
    have q3 : 0 ≤ (S - 2 * (1 - s)) / (1 - s) := div_nonneg (by linarith) (by linarith)
    linarith
  rcases le_total t 0 with ht | ht
  · exact key t ht h2 b2
  rcases le_total 1 t with ht1 | ht1
  · have := key (1 - t) (by linarith) (by rw [sub_sub_cancel]; exact h1) (by linarith)
    rw [sub_sub_cancel, mul_comm (1 - t) t] at this; exact this
  · have q : 4 * (t * (1 - t)) / S ≤ t * (1 - t) * S / (h * k) := by
      rw [div_le_div_iff₀ S0 Y0]
      have := mul_nonneg (mul_nonneg ht (show 0 ≤ 1 - t by linarith)) (sq_nonneg (h - k))
      nlinarith
    have q2 : S - 2 + 4 * (t * (1 - t)) / S = (S - 2 * t) * (S - 2 * (1 - t)) / S := by field_simp; ring
    have q3 : 0 ≤ (S - 2 * t) * (S - 2 * (1 - t)) / S := div_nonneg (mul_nonneg (by linarith) (by linarith)) S0.le
    linarith

/-- For `p = 0` and no isolated vertex some deletion of a closed neighbourhood is good. -/
lemma kp_exists {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {M N : Matrix V V ℝ}
    (h : Pair G (fun _ => 0) M N) (hd : ∀ u, 0 < G.degree u) :
    ∃ v, 0 ≤ M v v + ∑ u ∈ G.neighborFinset v, M u u + (∑ w ∈ far G v, M v w ^ 2) / max (M v v) (N v v) - G.degree v := by
  have dg : ∀ u, N u u = M u u := fun u => by have := h.diag u; linarith
  have pos : ∀ u, 0 < M u u := fun u => by
    obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj u).1 (hd u)
    have := h.D_pos hw; rwa [dg, max_self] at this
  let E : V → V → ℝ := fun u v => M u u - 1 + (-M u v) * (1 - -M u v) / M u u
  have hE : ∀ u, ∀ v ∈ G.neighborFinset u, 0 ≤ E u v + E v u := by
    intro u v huv
    have huv : G.Adj u v := by simpa using huv
    have a := minor h.hM u v
    have b := minor h.hN u v
    rw [h.adj huv, dg, dg] at b
    have := kp_edge (t := -M u v) (pos u) (pos v) (by linarith) (by linarith)
    simp only [E]; rw [h.Mc v u]; exact this
  have hEsum : 0 ≤ ∑ u, ∑ v ∈ G.neighborFinset u, E u v := by
    have h1 := Finset.sum_nonneg fun u (_ : u ∈ (univ : Finset V)) => Finset.sum_nonneg (hE u)
    have h2 := sum_adj_comm G E
    simp only [Finset.sum_add_distrib] at h1
    linarith
  have hV : ∀ u, ∑ v ∈ G.neighborFinset u, E u v = (G.degree u + 1) * M u u - G.degree u + (∑ w ∈ far G u, M u w ^ 2) / max (M u u) (N u u) := by
    intro u
    rw [dg, max_self]
    have r := h.row u
    rw [dg] at r
    simp only [E, Finset.sum_add_distrib, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, ← Finset.sum_div]
    rw [show ∑ v ∈ G.neighborFinset u, (-M u v) * (1 - -M u v) = ∑ v ∈ G.neighborFinset u, (-M u v) * (1 + M u v) from
      Finset.sum_congr rfl fun v _ => by ring, r]
    have := (pos u).ne'
    field_simp; ring
  by_contra hcon
  push Not at hcon
  have hneg := Finset.sum_lt_sum_of_nonempty (univ_nonempty (α := V)) fun v _ => hcon v
  have h2 := sum_adj_comm G fun u _ => M u u
  simp only [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul] at h2
  simp only [hV] at hEsum
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, add_mul, one_mul, Finset.sum_const_zero] at h2 hneg hEsum
  linarith

theorem kp_core (k : ℕ) : ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = k → ∀ M N : Matrix V V ℝ, Pair G (fun _ => 0) M N → Claim 1 0 G (fun _ => 0) M := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro V _ _ G _ hk M N h
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨∅, by simp, by simp [Matrix.trace]⟩
  have cl : ∀ (S : Finset V) x, x ∉ S → S.card < Fintype.card V := fun S x hx =>
    Finset.card_lt_univ_of_notMem hx
  have hcard : ∀ v, (Fintype.card V : ℝ) = 1 + G.degree v + (far G v).card := fun v => by
    have := split_sum G v (fun _ => (1:ℝ)); simpa using this
  have indep : ∀ v, ∀ a ∈ ({v} : Finset V), ∀ z ∈ far G v, ¬ G.Adj a z := by
    intro v a ha z hz hadj
    rw [Finset.mem_singleton.1 ha] at hadj
    simp only [far, mem_filter, mem_univ, true_and] at hz
    exact hz.2 hadj
  by_cases h1 : ∃ x, G.degree x = 0
  · obtain ⟨x, hx⟩ := h1
    obtain ⟨M', N', h', ht⟩ := h.del (far G x)
    refine (ih _ (by rw [← hk]; exact cl (far G x) x (by simp [far])) _ _ (Fintype.card_coe _) M' N' h').step _ {x} (by simp) (by simp [far]) (indep x) ?_
    have := Finset.sum_le_univ_sum_of_nonneg (s := far G x) h.M0
    rw [hcard x, hx, Finset.card_singleton]; push_cast
    have e : M.trace = ∑ u, M u u := rfl
    linarith
  push Not at h1
  obtain ⟨v, hv⟩ := kp_exists h fun u => Nat.pos_of_ne_zero (h1 u)
  obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).1 (Nat.pos_of_ne_zero (h1 v))
  obtain ⟨M', N', h', ht⟩ := h.del_nbhd (h.D_pos hw)
  refine (ih _ (by rw [← hk]; exact cl (far G v) v (by simp [far])) _ _ (Fintype.card_coe _) M' N' h').step _ {v} (by simp) (by simp [far]) (indep v) ?_
  have e1 : M.trace = M v v + ∑ u ∈ G.neighborFinset v, M u u + ∑ u ∈ far G v, M u u := split_sum G v fun u => M u u
  rw [e1, hcard v, Finset.card_singleton]; push_cast
  linarith

section
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma adj_herm : (G.adjMatrix ℝ).IsHermitian := by
  have := adj_sub_diag_herm G (fun _ => 0); simpa using this

/-- **Kumar and Pragada:** the energy `∑ |λ_i|` of every graph (`λ_i` the eigenvalues of the adjacency matrix) is at least twice the vertex
cover number `|V| - α(G)`. -/
theorem energy_ge_two_tau : 2 * ((Fintype.card V : ℝ) - G.indepNum) ≤ ∑ i, |(adj_herm G).eigenvalues i| := by
  obtain ⟨M, N, hM, hN, hMN, hX, tM, tN, -⟩ := parts (adj_herm G) 0
  rw [zero_smul, sub_zero] at hX
  have hNM : N * M = 0 := by
    have := congrArg conjTranspose hMN
    rwa [conjTranspose_mul, hM.isHermitian.eq, hN.isHermitian.eq, conjTranspose_zero] at this
  obtain ⟨I, hI, h⟩ := kp_core _ V G rfl N M ⟨hN, hM, hNM, by rw [← neg_sub M N, hX]; ext a b; simp [Matrix.diagonal_apply]⟩
  have hα : (I.card : ℝ) ≤ G.indepNum := by exact_mod_cast hI.card_le_indepNum
  have htr : M.trace - N.trace = 0 := by rw [← Matrix.trace_sub, hX]; simp
  have habs : ∑ i, |(adj_herm G).eigenvalues i| = M.trace + N.trace := by
    rw [tM, tN, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simpa using abs_split ((adj_herm G).eigenvalues i) 0
  rw [habs]; linarith

/-- **LE(G) + QE(G) ≥ 2 ‖A‖_*.** -/
theorem lap_add_signless_ge : 2 * ∑ i, |(adj_herm G).eigenvalues i| ≤ lapEnergy G + signlessEnergy G := by
  set c : ℝ := 2 * (G.edgeFinset.card : ℝ) / Fintype.card V with hc
  obtain ⟨M, N, hM, hN, -, hX, tM, tN, -⟩ := parts (G.isHermitian_lapMatrix ℝ) c
  obtain ⟨M', N', hM', hN', -, hX', tM', tN', -⟩ := parts (signlessLap_herm G) c
  have e1 : lapEnergy G = M.trace + N.trace := by
    rw [tM, tN, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => abs_split _ _
  have e2 : signlessEnergy G = M'.trace + N'.trace := by
    rw [tM', tN', ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => abs_split _ _
  have b := sum_abs_le (adj_herm G) ((hM'.add hN).smul (show (0:ℝ) ≤ 1 / 2 by norm_num)) ((hN'.add hM).smul (show (0:ℝ) ≤ 1 / 2 by norm_num)) (by
    have : (M' + N) - (N' + M) = (2 : ℝ) • G.adjMatrix ℝ := by
      have : (M' + N) - (N' + M) = (M' - N') - (M - N) := by abel
      rw [this, hX, hX']; ext a b; simp [signlessLap, SimpleGraph.lapMatrix]; split_ifs <;> norm_num
    rw [← smul_sub, this, smul_smul]; norm_num)
  rw [Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add, smul_eq_mul, smul_eq_mul] at b
  rw [e1, e2]; linarith

/-- **LE(G) + QE(G) ≥ 4 τ(G)**, so the two energies cannot both be smaller than `2 τ(G)`. -/
theorem lap_add_signless_ge_four_tau : 4 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G + signlessEnergy G := by
  linarith [energy_ge_two_tau G, lap_add_signless_ge G]
end
end LapEnergy
#print axioms LapEnergy.energy_ge_two_tau
#print axioms LapEnergy.lap_add_signless_ge_four_tau
