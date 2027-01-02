/- Triangle-free graphs: the sum at a vertex, the edge inequality for all degrees, and the induction. -/
import TfReal
import TfStatic
import BdInd

open Finset Matrix
open Kron LapEnergy

universe u

namespace Tf
open Edge2 (InI Claim Claim.step)

lemma sum_RQ {ι : Type*} (B : Finset ι) (F c : ι → ℝ) (m D x s : ℝ) : ∑ v ∈ B, (m * F v - m * c v ^ 2 / D - x / D * (2 * s * c v - s ^ 2))
    = m * ∑ v ∈ B, F v - m * (∑ v ∈ B, c v ^ 2) / D - x / D * (2 * s * ∑ v ∈ B, c v - s ^ 2 * B.card) := by
  have : ∀ v, m * F v - m * c v ^ 2 / D - x / D * (2 * s * c v - s ^ 2) = m * F v + (-(m / D)) * c v ^ 2 + (-(x / D * (2 * s))) * c v + x / D * s ^ 2 := fun v => by ring
  rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  ring

section vertex
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {p : V → ℝ} {M N : Matrix V V ℝ}

set_option maxHeartbeats 1000000 in
/-- **The sum at a vertex** of a triangle-free graph. -/
lemma vertex_sum (h : Pair G p M N) (u : V) (htf : ∀ v ∈ G.neighborFinset u, ∀ w ∈ G.neighborFinset u, ¬ G.Adj v w) (hd : 0 < G.degree u) (a b PM PN : ℝ) (pos : Bool) (g : Mul) (m : ℝ)
    (hmu : M u u = muT pos (p u) m) (hnu : N u u = nuT pos (p u) m) (hsg : if pos then 0 ≤ p u else p u ≤ 0) (D0 : 0 < DT pos (p u) m)
    (k1 : g.k ≤ g.w) (l0 : 0 ≤ g.l) (q0 : 0 ≤ g.q) (r0 : 0 ≤ g.r) (L0 : 0 ≤ g.L) (M0 : 0 ≤ g.M) (Y0 : 0 ≤ g.Y) (Z0 : 0 ≤ g.Z)
    (PM0 : 0 ≤ PM) (PN0 : 0 ≤ PN) (hPM : ∀ v, p v ≤ PM) (hPN : ∀ v, -p v ≤ PN) {h1 h2 h3 h4 : V → ℝ}
    (H : ∀ v ∈ G.neighborFinset u, Hs pos (p u) m (M v v) (N v v) ((G.degree u : ℝ) - 1) (-M u v) (h1 v) (h2 v) (h3 v) (h4 v)) :
    ∑ v ∈ G.neighborFinset u, eT a b PM PN pos g (1 / G.degree u) (p u) m (M v v) (N v v) (p v) (M v v - b * p v) (-M u v) (h1 v) (h2 v) (h3 v) (h4 v)
      ≤ g.w * ((M u u - b * p u) + ∑ v ∈ G.neighborFinset u, (M v v - b * p v) + (∑ w ∈ far G u, M u w ^ 2) / DT pos (p u) m - a * G.degree u) := by
  set B := G.neighborFinset u with hB
  have hBne : B.Nonempty := by rw [← Finset.card_pos, hB, SimpleGraph.card_neighborFinset_eq_degree]; exact hd
  have cB : (B.card : ℝ) = G.degree u := by rw [hB, SimpleGraph.card_neighborFinset_eq_degree]
  set d : ℝ := (G.degree u : ℝ) with hdd
  have d0 : 0 < d := by rw [hdd]; exact_mod_cast hd
  set D := DT pos (p u) m with hD
  have m0 : 0 ≤ m := by have := h.M0 u; have := h.N0 u; rw [hmu] at *; rw [hnu] at *; unfold muT nuT at *; split_ifs at * <;> linarith
  have MD : M u u ≤ D := by rw [hmu, hD]; unfold muT DT; split_ifs at hsg ⊢ <;> linarith
  have ND : N u u ≤ D := by rw [hnu, hD]; unfold nuT DT; split_ifs at hsg ⊢ <;> linarith
  have prod : M u u * N u u = m * D := by rw [hmu, hnu, hD]; unfold muT nuT DT; split_ifs <;> ring
  have adj : ∀ v ∈ B, G.Adj u v := fun v hv => by simpa [hB] using hv
  have hu : u ∉ B := fun hh => G.irrefl (adj u hh)
  -- entries
  have nu1 : ∀ v ∈ B, N v u = 1 + M v u := fun v hv => by rw [h.Nc v u, h.adj (adj v hv), h.Mc v u]
  have mn1 : ∀ v ∈ B, M v u = -1 + N v u := fun v hv => by rw [nu1 v hv]; ring
  have off : ∀ v ∈ B, ∀ w ∈ B, v ≠ w → M v w = N v w := fun v hv w hw hvw => by
    have := h.ent v w
    rw [if_neg hvw, if_neg (htf v hv w hw)] at this; linarith
  have off' : ∀ v ∈ B, ∀ w ∈ B, v ≠ w → N v w = M v w := fun v hv w hw hvw => (off v hv w hw hvw).symm
  have dg : ∀ v ∈ B, M v v - N v v = p v := fun v _ => h.diag v
  have dg' : ∀ v ∈ B, N v v - M v v = -p v := fun v _ => by have := h.diag v; linarith
  have tM : ∀ v, -M u v = -M v u := fun v => by rw [h.Mc v u]
  have tN : ∀ v ∈ B, 1 - -M u v = N v u := fun v hv => by rw [nu1 v hv, h.Mc v u]; ring
  -- the inequalities
  have R1 := genR h.hM h.hN u B hBne 1 p nu1 off dg D0 ND MD
  have Q1 := genR h.hN h.hM u B hBne (-1) (fun v => -p v) mn1 off' dg' D0 MD ND
  have X1 := genX h.hM h.hN u B 1 p nu1 off dg D0 ND MD PM0 fun v _ => hPM v
  have X2 := genX h.hN h.hM u B (-1) (fun v => -p v) mn1 off' dg' D0 MD ND PN0 fun v _ => hPN v
  rw [cB] at R1 Q1
  set S1 := ∑ v ∈ B, (N v v + p v / d) with hS1
  set S4 := ∑ v ∈ B, (M v v + -p v / d) with hS4
  set S2 := ∑ v ∈ B, M v u ^ 2 with hS2
  set S5 := ∑ v ∈ B, N v u ^ 2 with hS5
  have row : ∑ v ∈ B, (-M u v) * (1 - -M u v) = m * D + ∑ w ∈ far G u, M u w ^ 2 := by
    rw [← prod, ← h.row u]; exact Finset.sum_congr rfl fun v _ => by ring
  have eS2 : ∑ v ∈ B, (-M u v) ^ 2 = S2 := Finset.sum_congr rfl fun v _ => by rw [tM v, neg_sq]
  have eS5 : ∑ v ∈ B, (1 - -M u v) ^ 2 = S5 := Finset.sum_congr rfl fun v hv => by rw [tN v hv]
  have H1 : ∑ v ∈ B, h1 v ≤ PM := (Finset.sum_le_sum fun v hv => by have := (H v hv).h1; rw [tM v, neg_sq] at this; exact this).trans X1
  have H2 : ∑ v ∈ B, h2 v ≤ PN := (Finset.sum_le_sum fun v hv => by have := (H v hv).h2; rw [tN v hv] at this; exact this).trans X2
  have H3 : ∑ v ∈ B, h3 v ≤ N u u := by
    choose! θ y t0 t1 ht using fun v hv => (H v hv).h3
    have := genY h.hM h.hN u B hu off y θ fun v hv => ⟨t0 v hv, t1 v hv⟩
    refine (Finset.sum_le_sum fun v hv => ?_).trans this
    have := ht v hv; rw [tN v hv] at this; rw [cB]; exact this
  have H4 : ∑ v ∈ B, h4 v ≤ M u u := by
    choose! θ y t0 t1 ht using fun v hv => (H v hv).h4
    have := genY h.hN h.hM u B hu off' (fun v => -y v) θ fun v hv => ⟨t0 v hv, t1 v hv⟩
    refine (Finset.sum_le_sum fun v hv => ?_).trans this
    have := ht v hv; rw [tM v] at this; rw [cB]
    refine this.trans (le_of_eq ?_); ring
  -- (R') or (Q')
  have RQ : 0 ≤ ∑ v ∈ B, (if pos then m * (M v v - p v * (1 / d)) - m * (1 - -M u v) ^ 2 / D - p u / D * (2 * g.s * (1 - -M u v) - g.s ^ 2)
      else m * (N v v + p v * (1 / d)) - m * (-M u v) ^ 2 / D - -p u / D * (2 * g.s * (-M u v) - g.s ^ 2)) := by
    cases hp : pos
    · simp only [Bool.false_eq_true, if_false]
      rw [hp] at hmu hnu hsg hD
      simp only [Bool.false_eq_true, if_false, muT, nuT, DT] at hmu hnu hsg hD
      have := genR' h.hM h.hN u B hBne 1 p nu1 off dg (x := -p u) (by linarith) (by rw [hmu, ← sub_eq_add_neg, ← hD]; exact D0) (by rw [hmu, hnu]; linarith)
        (fun v => -M u v) (fun v _ => by rw [tM v, neg_sq]) (by rw [Finset.sum_congr rfl fun v _ => tM v, Finset.sum_neg_distrib, neg_sq]) g.s
      rw [hmu, cB, ← sub_eq_add_neg, ← hD, eS2] at this
      refine this.trans (le_of_eq ?_)
      rw [sum_RQ B (fun v => N v v + p v * (1 / d)) (fun v => -M u v), eS2, cB]
      have : ∑ v ∈ B, (N v v + p v * (1 / d)) = S1 := Finset.sum_congr rfl fun v _ => by ring
      rw [this]
    · simp only [if_true]
      rw [hp] at hmu hnu hsg hD
      simp only [if_true, muT, nuT, DT] at hmu hnu hsg hD
      have := genR' h.hN h.hM u B hBne (-1) (fun v => -p v) mn1 off' dg' (x := p u) hsg (by rw [hnu, ← hD]; exact D0) (by rw [hmu, hnu])
        (fun v => 1 - -M u v) (fun v hv => by rw [tN v hv]) (by rw [Finset.sum_congr rfl fun v hv => tN v hv]) g.s
      rw [hnu, cB, ← hD, eS5] at this
      refine this.trans (le_of_eq ?_)
      rw [sum_RQ B (fun v => M v v - p v * (1 / d)) (fun v => 1 - -M u v), eS5, cB]
      have : ∑ v ∈ B, (M v v - p v * (1 / d)) = S4 := Finset.sum_congr rfl fun v _ => by ring
      rw [this]
  -- summation
  have cst : ∀ x : ℝ, ∑ _v ∈ B, x = d * x := fun x => by rw [Finset.sum_const, nsmul_eq_mul, cB]
  have key : ∑ v ∈ B, eT a b PM PN pos g (1 / d) (p u) m (M v v) (N v v) (p v) (M v v - b * p v) (-M u v) (h1 v) (h2 v) (h3 v) (h4 v)
      = g.w * ((M u u - b * p u) + ∑ v ∈ B, (M v v - b * p v) - a * d) + g.k * ((∑ v ∈ B, (-M u v) * (1 - -M u v)) / D - m) - g.l * (S1 - S2 / D) - g.q * (S4 - S5 / D)
        - g.r * (∑ v ∈ B, (if pos then m * (M v v - p v * (1 / d)) - m * (1 - -M u v) ^ 2 / D - p u / D * (2 * g.s * (1 - -M u v) - g.s ^ 2)
          else m * (N v v + p v * (1 / d)) - m * (-M u v) ^ 2 / D - -p u / D * (2 * g.s * (-M u v) - g.s ^ 2)))
        + g.L * (∑ v ∈ B, h1 v - PM) + g.M * (∑ v ∈ B, h2 v - PN) + g.Y * (∑ v ∈ B, h3 v - N u u) + g.Z * (∑ v ∈ B, h4 v - M u u) := by
    have c1 : ∀ x : ℝ, x = ∑ _v ∈ B, x * (1 / d) := fun x => by rw [cst]; field_simp
    have e1 : (M u u - b * p u) + ∑ v ∈ B, (M v v - b * p v) - a * d = ∑ v ∈ B, ((M u u - b * p u) * (1 / d) + (M v v - b * p v) - a) := by
      have : ∀ v, (M u u - b * p u) * (1 / d) + (M v v - b * p v) - a = (M v v - b * p v) + ((M u u - b * p u) * (1 / d) - a) := fun v => by ring
      rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_add_distrib (f := fun v => M v v - b * p v), cst]; field_simp; ring
    have e2 : (∑ v ∈ B, (-M u v) * (1 - -M u v)) / D - m = ∑ v ∈ B, ((-M u v) * (1 - -M u v) / D - m * (1 / d)) := by rw [Finset.sum_sub_distrib, ← c1, Finset.sum_div]
    have e3 : S1 - S2 / D = ∑ v ∈ B, (N v v + p v * (1 / d) - (-M u v) ^ 2 / D) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, eS2]; congr 1; exact Finset.sum_congr rfl fun v _ => by ring
    have e4 : S4 - S5 / D = ∑ v ∈ B, (M v v - p v * (1 / d) - (1 - -M u v) ^ 2 / D) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, eS5]; congr 1; exact Finset.sum_congr rfl fun v _ => by ring
    have e5 : ∑ v ∈ B, h1 v - PM = ∑ v ∈ B, (h1 v - PM * (1 / d)) := by rw [Finset.sum_sub_distrib, ← c1]
    have e6 : ∑ v ∈ B, h2 v - PN = ∑ v ∈ B, (h2 v - PN * (1 / d)) := by rw [Finset.sum_sub_distrib, ← c1]
    have e7 : ∑ v ∈ B, h3 v - N u u = ∑ v ∈ B, (h3 v - N u u * (1 / d)) := by rw [Finset.sum_sub_distrib, ← c1]
    have e8 : ∑ v ∈ B, h4 v - M u u = ∑ v ∈ B, (h4 v - M u u * (1 / d)) := by rw [Finset.sum_sub_distrib, ← c1]
    rw [e1, e2, e3, e4, e5, e6, e7, e8]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold eT
    simp only
    rw [← hmu, ← hnu, ← hD]
  rw [key, row]
  set ξ := ∑ w ∈ far G u, M u w ^ 2
  have ξ0 : 0 ≤ ξ / D := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) D0.le
  have e : (m * D + ξ) / D - m = ξ / D := by field_simp; ring
  rw [e]
  have z1 := mul_nonneg (sub_nonneg.2 k1) ξ0
  have z2 := mul_nonneg l0 (sub_nonneg.2 R1)
  have z3 := mul_nonneg q0 (sub_nonneg.2 Q1)
  have z4 := mul_nonneg r0 RQ
  have z5 := mul_nonneg L0 (sub_nonneg.2 H1)
  have z6 := mul_nonneg M0 (sub_nonneg.2 H2)
  have z7 := mul_nonneg Y0 (sub_nonneg.2 H3)
  have z8 := mul_nonneg Z0 (sub_nonneg.2 H4)
  linarith
end vertex
end Tf
