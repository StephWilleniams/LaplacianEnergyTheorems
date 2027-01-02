/- Fractional-part theorem with a general constant `a = Ac/1000`: the induction. This is a copy of Frac2.lean with `a` in place of 4/5. -/
import FcL1

open Finset Matrix
open Kron LapEnergy

universe u

namespace EdgeC


/-! ### The matrix K is positive semidefinite -/

lemma dotW_sum (f g : ℤ × ℤ → ℤ) (hf : f (0, 0) = 0) (hg : g (0, 0) = 0) : ∀ (n : ℕ) (l l' : List (ℤ × ℤ)),
    l.length ≤ n → l'.length ≤ n → dotW l l' f g = ∑ i : Fin n, f (l.getD i (0, 0)) * g (l'.getD i (0, 0))
  | n, [], l', _, _ => by simp [dotW, hf]
  | n, a :: l, [], _, _ => by simp [dotW, hg]
  | 0, a :: l, b :: l', h, _ => by simp at h
  | n + 1, a :: l, b :: l', h, h' => by
    rw [dotW, dotW_sum f g hf hg n l l' (by simpa using h) (by simpa using h'), Fin.sum_univ_succ]; simp

noncomputable def wR (c : Cell) (m : ℝ) (i : Fin 20) : ℝ := lin m (c.w.getD i (0, 0))

lemma KR_eq (c c' : Cell) (m m' : ℝ) (h : c.w.length ≤ 20) (h' : c'.w.length ≤ 20) :
    KR c c' m m' = ∑ i, 1 * wR c m i * wR c' m' i := by
  unfold KR
  rw [dotW_sum _ _ rfl rfl 20 _ _ h h', dotW_sum _ _ rfl rfl 20 _ _ h h', dotW_sum _ _ rfl rfl 20 _ _ h h',
    dotW_sum _ _ rfl rfl 20 _ _ h h']
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [wR, lin]; ring

/-! ### Sums at a vertex -/

section Vertex
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {p : V → ℝ}
  {M N : Matrix V V ℝ}

lemma sum_lin (B : Finset V) (al be ga de ep x : ℝ) (t ν p : V → ℝ) :
    ∑ v ∈ B, (al + be * (t v * (1 - t v)) + ga * (ν v + p v * x) + de * t v ^ 2 + ep * t v)
      = B.card * al + be * ∑ v ∈ B, t v * (1 - t v) + ga * ∑ v ∈ B, (ν v + p v * x) + de * ∑ v ∈ B, t v ^ 2
        + ep * ∑ v ∈ B, t v := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]

/-- (K), (R), (R') at the vertex `u`, with multipliers. -/
lemma vertex_sum (h : Pair G p M N) (u : V) (hd : 0 < G.degree u) (a b : ℝ) {φ : ℝ} (hφ : 0 < φ) (c : Cell) (m : ℝ)
    (hm : 0 ≤ m) (hmu : M u u = muR c φ m) (hnu : N u u = nuR c φ m) (hap : 0 < apR c φ)
    (hka : 0 ≤ lin m (c.ka0, c.ka1)) (hka1 : lin m (c.ka0, c.ka1) ≤ 1) (hla : 0 ≤ lin m (c.la0, c.la1))
    (hr1 : 0 ≤ lin m c.r1) (hr2 : 0 ≤ lin m c.r2) (hr3 : 0 ≤ lin m c.r3) (hr4 : 0 ≤ lin m c.r4) :
    ∑ v ∈ G.neighborFinset u, (eR a b c φ m (1 / G.degree u) (N v v) (p v) (-M u v)
      + KR c c m m * (M u u * p u * (M u u + N u u) / G.degree u + N u u * ((-M u v) * (1 + M u v))))
    ≤ (G.degree u + 1) * GR b c φ m - a * G.degree u + (∑ w ∈ far G u, M u w ^ 2) / (m + apR c φ) := by
  set d : ℝ := (G.degree u : ℝ) with hdd
  have d0 : 0 < d := by rw [hdd]; exact_mod_cast hd
  have hp : p u = pR c φ := by
    rw [← h.diag u, hmu, hnu]; unfold muR nuR pR; split_ifs with h0
    · rw [h0]; push_cast; ring
    · ring
  set q := apR c φ with hq
  have D0 : 0 < m + q := by linarith
  have hprod : M u u * N u u = m * (m + q) := by
    rw [hmu, hnu, hq]; unfold muR nuR apR; split_ifs <;> ring
  have hNle : N u u ≤ m + q := by
    rw [hnu, hq]; unfold nuR apR; split_ifs with h0
    · linarith
    · have : 0 < (c.k : ℝ) - φ := by have := hap; rw [hq] at this; unfold apR at this; simpa [h0] using this
      linarith
  have hMle : M u u ≤ m + q := by
    rw [hmu, hq]; unfold muR apR; split_ifs with h0
    · linarith
    · linarith
  set S0 := ∑ v ∈ G.neighborFinset u, (-M u v) * (1 - -M u v) with hS0
  have hrow : S0 = m * (m + q) + ∑ w ∈ far G u, M u w ^ 2 := by
    rw [← hprod, ← h.row u, hS0]; exact Finset.sum_congr rfl fun v _ => by ring
  set ξ := ∑ w ∈ far G u, M u w ^ 2 with hξ
  have ξ0 : 0 ≤ ξ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set S1 := ∑ v ∈ G.neighborFinset u, (N v v + p v * (1 / d)) with hS1
  set S2 := ∑ v ∈ G.neighborFinset u, (-M u v) ^ 2 with hS2
  set S3 := ∑ v ∈ G.neighborFinset u, (-M u v) with hS3
  have eS2 : ∑ v ∈ G.neighborFinset u, M u v ^ 2 = S2 := Finset.sum_congr rfl fun v _ => by ring
  have eS3 : (∑ v ∈ G.neighborFinset u, M u v) ^ 2 = S3 ^ 2 := by
    rw [hS3, Finset.sum_neg_distrib, neg_sq]
  have eS1 : ∑ v ∈ G.neighborFinset u, (N v v + p v / d) = S1 :=
    Finset.sum_congr rfl fun v _ => by ring
  -- (R)
  have R1 : S2 / (m + q) ≤ S1 := by
    have := h.RR u hd D0 D0 hNle hMle
    rw [eS2, eS3, eS1] at this
    refine le_trans (le_of_eq ?_) this
    field_simp; ring
  -- (R')
  have R2 : ∀ s : ℝ, c.k = 0 → 0 ≤ m * S1 - m * S2 / (m + q) - q / (m + q) * (2 * s * S3 - s ^ 2 * d) := by
    intro s hk
    have cs3 : 2 * s * S3 - s ^ 2 * d ≤ S3 ^ 2 / d := by
      rw [le_div_iff₀ d0]; nlinarith [sq_nonneg (S3 - s * d)]
    rcases hm.eq_or_lt with h0 | hpos
    · have m0 : M u u = 0 := by rw [hmu, muR, if_pos hk, ← h0]
      have t0 : S3 = 0 := Finset.sum_eq_zero fun v _ => by
        have := minor h.hM u v
        rw [m0, zero_mul] at this
        have : M u v = 0 := by nlinarith [sq_nonneg (M u v)]
        rw [this, neg_zero]
      rw [t0, ← h0]
      have e : 0 * S1 - 0 * S2 / (0 + q) - q / (0 + q) * (2 * s * 0 - s ^ 2 * d) = q / (0 + q) * (s ^ 2 * d) := by ring
      rw [e]; positivity
    · have e := h.RR u hd D0 hpos hNle (by rw [hmu, muR, if_pos hk])
      rw [eS2, eS3, eS1] at e
      have e' := mul_le_mul_of_nonneg_left e hm
      have : m * ((S2 - S3 ^ 2 / d) / (m + q) + S3 ^ 2 / (d * m)) = m * S2 / (m + q) + q / (m + q) * (S3 ^ 2 / d) := by
        field_simp; ring
      rw [this] at e'
      have := mul_le_mul_of_nonneg_left cs3 (show 0 ≤ q / (m + q) by positivity)
      linarith
  have T : ∀ (f : ℤ × ℤ) (s : ℝ), 0 ≤ lin m f →
      0 ≤ rR c m f * (m * S1 - m * S2 / (m + q) - q / (m + q) * (2 * s * S3 - s ^ 2 * d)) := by
    intro f s hf
    unfold rR; split_ifs with hk
    · exact mul_nonneg hf (R2 s hk)
    · simp
  set ka := lin m (c.ka0, c.ka1)
  set la := lin m (c.la0, c.la1)
  set K := KR c c m m
  set g := GR b c φ m
  have T1 := T c.r1 0 hr1
  have T2 := T c.r2 (3 / 20) hr2
  have T3 := T c.r3 (3 / 10) hr3
  have T4 := T c.r4 (1 / 2) hr4
  set r1 := rR c m c.r1
  set r2 := rR c m c.r2
  set r3 := rR c m c.r3
  set r4 := rR c m c.r4
  have key : ∀ v ∈ G.neighborFinset u, eR a b c φ m (1 / d) (N v v) (p v) (-M u v)
      + K * (M u u * p u * (M u u + N u u) / d + N u u * ((-M u v) * (1 + M u v)))
      = (g * (1 + 1 / d) - a - ka * (m * (1 / d))
          - q / (m + q) * (r1 * 0 ^ 2 + r2 * (3 / 20) ^ 2 + r3 * (3 / 10) ^ 2 + r4 * (1 / 2) ^ 2))
        + ka / (m + q) * ((-M u v) * (1 - -M u v)) + (-(la + (r1 + r2 + r3 + r4) * m)) * (N v v + p v * (1 / d))
        + (la + (r1 + r2 + r3 + r4) * m) / (m + q) * (-M u v) ^ 2
        + q / (m + q) * (2 * 0 * r1 + 2 * (3 / 20) * r2 + 2 * (3 / 10) * r3 + 2 * (1 / 2) * r4) * (-M u v) := by
    intro v _
    rw [hp, hmu, hnu]
    unfold eR
    ring
  rw [Finset.sum_congr rfl key, sum_lin, SimpleGraph.card_neighborFinset_eq_degree, ← hdd, ← hS0, ← hS1, ← hS2, ← hS3, hrow]
  have L1 := mul_nonneg hla (sub_nonneg.2 R1)
  have L2 := mul_nonneg (sub_nonneg.2 hka1) (show 0 ≤ ξ / (m + q) by positivity)
  have ed : d * (1 / d) = 1 := by field_simp
  have em : ka / (m + q) * (m * (m + q) + ξ) = ka * m + ka * (ξ / (m + q)) := by field_simp
  rw [em]
  have e1 : d * (g * (1 + 1 / d) - a - ka * (m * (1 / d))
          - q / (m + q) * (r1 * 0 ^ 2 + r2 * (3 / 20) ^ 2 + r3 * (3 / 10) ^ 2 + r4 * (1 / 2) ^ 2))
      = (d + 1) * g - a * d - ka * m
        - q / (m + q) * (r1 * 0 ^ 2 + r2 * (3 / 20) ^ 2 + r3 * (3 / 10) ^ 2 + r4 * (1 / 2) ^ 2) * d := by
    linear_combination (g - ka * m) * ed
  rw [e1]
  have q1 : la * (S1 - S2 / (m + q)) = la * S1 - la / (m + q) * S2 := by ring
  have q2 : (la + (r1 + r2 + r3 + r4) * m) / (m + q) * S2 = la / (m + q) * S2 + (r1 + r2 + r3 + r4) * (m * S2 / (m + q)) := by ring
  rw [q1] at L1
  rw [q2]
  linarith
end Vertex


/-! ### The step at a vertex, summed over all vertices -/

/-- If all degrees are at least 2, all `p v = k - φ` with `k ∈ {0,1,2}` and all `G_v ≤ a`, then some `T_v ≥ 0`. -/
lemma exists_T {s : Strip} (hs : Good s) {φ : ℝ} (hφ : InI φ s.phi) {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p : V → ℝ} {M N : Matrix V V ℝ} (h : Pair G p M N)
    (hd : ∀ u, 2 ≤ G.degree u) (hk : ∀ u, ∃ k : ℕ, k ≤ 2 ∧ p u = k - φ)
    (hG : ∀ u, M u u - s.B / 1000 * p u ≤ s.Ac / 1000) :
    ∃ v, 0 ≤ (M v v - s.B / 1000 * p v) + ∑ u ∈ G.neighborFinset v, (M u u - s.B / 1000 * p u)
      + (∑ w ∈ far G v, M v w ^ 2) / max (M v v) (N v v) - s.Ac / 1000 * G.degree v := by
  have sc := sc_of_static hs.st hφ
  set b : ℝ := (s.B : ℝ) / 1000 with hb
  have φ0 : 0 < φ := by linarith [sc.p1]
  -- choose a cell for every vertex
  have cell : ∀ u, ∃ c ∈ s.cells, ∃ m : ℝ, 0 ≤ m ∧ M u u = muR c φ m ∧ N u u = nuR c φ m ∧ p u = pR c φ ∧
      0 < apR c φ ∧ max (M u u) (N u u) = m + apR c φ ∧ M u u - b * p u = GR b c φ m ∧
      ((c.cl = 0 ∧ (1 : ℝ) / G.degree u = 1 / 2) ∨ (c.cl ≠ 0 ∧ 0 ≤ (1 : ℝ) / G.degree u ∧ (1 : ℝ) / G.degree u ≤ 1 / 3)) ∧
      (c.x0 : ℝ) ≤ m * s.U ∧ m * s.U ≤ c.x1 := by
    intro u
    obtain ⟨k, hk2, hp⟩ := hk u
    have hdg := h.diag u
    have hM0 := h.M0 u
    have hN0 := h.N0 u
    have hGu := hG u
    have a0 : k ≠ 0 → 0 < (k : ℝ) - φ := fun hk0 => by
      have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk0
      linarith [sc.p2]
    set cl := if G.degree u = 2 then 0 else 1 with hcl
    have hcl1 : cl ≤ 1 := by rw [hcl]; split_ifs <;> omega
    have hx : ∀ c : Cell, c.cl = cl → ((c.cl = 0 ∧ (1 : ℝ) / G.degree u = 1 / 2) ∨
        (c.cl ≠ 0 ∧ 0 ≤ (1 : ℝ) / G.degree u ∧ (1 : ℝ) / G.degree u ≤ 1 / 3)) := by
      intro c hc
      by_cases h2 : G.degree u = 2
      · left; rw [hc, hcl, if_pos h2, h2]; norm_num
      · right; rw [hc, hcl, if_neg h2]
        have h3 : 3 ≤ G.degree u := by have := hd u; omega
        have h3' : (3 : ℝ) ≤ G.degree u := by exact_mod_cast h3
        exact ⟨one_ne_zero, by positivity, one_div_le_one_div_of_le (by norm_num) h3'⟩
    by_cases hk0 : k = 0
    · have hp' : p u = -φ := by rw [hp, hk0]; simp
      obtain ⟨c, hc, ck, ccl, c1, c2⟩ := sc.cover k cl (M u u) hk2 hcl1 hM0 (by
        rw [if_pos hk0, ← hb]; rw [hp'] at hGu; linarith)
      have ck0 : c.k = 0 := by rw [ck, hk0]
      refine ⟨c, hc, M u u, hM0, ?_, ?_, ?_, ?_, ?_, ?_, hx c ccl, c1, c2⟩
      · rw [muR, if_pos ck0]
      · rw [nuR, if_pos ck0]; linarith
      · rw [pR, ck0, hp']; simp
      · rw [apR, if_pos ck0]; exact φ0
      · rw [apR, if_pos ck0, max_eq_right (by linarith)]; linarith
      · rw [GR, if_pos ck0, hp']; ring
    · have hpp := a0 hk0
      obtain ⟨c, hc, ck, ccl, c1, c2⟩ := sc.cover k cl (N u u) hk2 hcl1 hN0 (by
        rw [if_neg hk0, ← hb]; rw [hp] at hGu hdg; linarith)
      have ck0 : c.k ≠ 0 := by rw [ck]; exact hk0
      refine ⟨c, hc, N u u, hN0, ?_, ?_, ?_, ?_, ?_, ?_, hx c ccl, c1, c2⟩
      · rw [muR, if_neg ck0, ck]; linarith
      · rw [nuR, if_neg ck0]
      · rw [pR, ck, hp]
      · rw [apR, if_neg ck0, ck]; exact hpp
      · rw [apR, if_neg ck0, ck, max_eq_left (by linarith)]; linarith
      · rw [GR, if_neg ck0, ck, ← hp, ← hdg]; ring
  choose c hc m hm hmu hnu hp hap hD hGR hx hx0 hx1 using cell
  have sgn : ∀ u, ∀ f : ℤ × ℤ, nnAt s (c u) f = true → 0 ≤ lin (m u) f := by
    intro u f hf
    simp only [nnAt, Bool.and_eq_true, decide_eq_true_eq] at hf
    have h1 : (0 : ℝ) ≤ f.1 * s.U + f.2 * (c u).x0 := by exact_mod_cast hf.1
    have h2 : (0 : ℝ) ≤ f.1 * s.U + f.2 * (c u).x1 := by exact_mod_cast hf.2
    have U0 := sc.U0
    have : 0 ≤ ((f.1 : ℝ) + f.2 * m u) * s.U := by
      rcases le_total 0 (f.2 : ℝ) with h0 | h0
      · nlinarith [mul_le_mul_of_nonneg_left (hx0 u) h0]
      · nlinarith [mul_le_mul_of_nonpos_left (hx1 u) h0]
    exact div_nonneg (nonneg_of_mul_nonneg_left this U0) (by norm_num)
  -- the matrix K
  set K : Matrix V V ℝ := Matrix.of fun u v => ∑ i, 1 * wR (c u) (m u) i * wR (c v) (m v) i with hK
  have hKp : K.PosSemidef := by
    have := posSemidef_gram (V := V) (fun _ : Fin 20 => 1) (fun _ => zero_le_one) (fun i u => wR (c u) (m u) i)
    exact this
  have cOK := fun u => sc.cells _ (hc u)
  have len : ∀ u, (c u).w.length ≤ 20 := fun u => by
    have := cOK u; simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at this; tauto
  have hKe : ∀ u v, K u v = KR (c u) (c v) (m u) (m v) := fun u v => by rw [KR_eq _ _ _ _ (len u) (len v)]; rfl
  have hS := h.schur (fun u => by have := hd u; omega) hKp
  -- the edge inequality
  have hE : ∀ u, ∀ v ∈ G.neighborFinset u, 0 ≤ eR (s.Ac / 1000) b (c u) φ (m u) (1 / G.degree u) (N v v) (p v) (-M u v)
      + eR (s.Ac / 1000) b (c v) φ (m v) (1 / G.degree v) (N u u) (p u) (-M v u) + 2 * K u v * (-M u v) ^ 3 := by
    intro u v huv
    have huv : G.Adj u v := by simpa using huv
    have mM := minor h.hM u v
    have mN := minor h.hN u v
    rw [h.adj huv] at mN
    have bound : ∀ w, M w w ≤ 2 := fun w => by
      obtain ⟨k, hk2, hpw⟩ := hk w
      have : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
      have := hG w
      have c4 := sc.c4
      have b1 := sc.b1
      rw [← hb] at c4 b1
      have : b * p w ≤ b * (2 - φ) := mul_le_mul_of_nonneg_left (by rw [hpw]; linarith) (by linarith)
      linarith
    have ht : (-M u v) ^ 2 ≤ 2 ^ 2 := by
      calc _ = M u v ^ 2 := by ring
        _ ≤ M u u * M v v := mM
        _ ≤ 2 * 2 := mul_le_mul (bound u) (bound v) (h.M0 v) (by norm_num)
        _ = _ := by norm_num
    have := EI hs hφ (hc u) (hc v) (t := -M u v) (hx u) (hx v) ⟨hx0 u, hx1 u⟩ ⟨hx0 v, hx1 v⟩
      (by linarith [hm u, hap u]) (by linarith [hm v, hap v]) (abs_le.1 (abs_le_of_sq_le_sq ht (by norm_num)))
      (by rw [← hmu, ← hmu]; linarith [mM]) (by rw [← hnu, ← hnu]; linarith [mN])
      (by rw [← hb, ← hGR]; exact hG u) (by rw [← hb, ← hGR]; exact hG v)
    rw [← hb, ← hnu, ← hnu, ← hp, ← hp] at this
    rw [hKe, h.Mc v u]; exact this
  have hEsum : 0 ≤ ∑ u, ∑ v ∈ G.neighborFinset u, (eR (s.Ac / 1000) b (c u) φ (m u) (1 / G.degree u) (N v v) (p v) (-M u v)
      + K u v * (-M u v) ^ 3) := by
    have h1 := Finset.sum_nonneg fun u (_ : u ∈ (univ : Finset V)) => Finset.sum_nonneg (hE u)
    have h2 := sum_adj_comm G fun u v => eR (s.Ac / 1000) b (c u) φ (m u) (1 / G.degree u) (N v v) (p v) (-M u v)
    have e : ∑ u, ∑ v ∈ G.neighborFinset u, (eR (s.Ac / 1000) b (c u) φ (m u) (1 / G.degree u) (N v v) (p v) (-M u v)
      + eR (s.Ac / 1000) b (c v) φ (m v) (1 / G.degree v) (N u u) (p u) (-M v u) + 2 * K u v * (-M u v) ^ 3)
      = 2 * ∑ u, ∑ v ∈ G.neighborFinset u, (eR (s.Ac / 1000) b (c u) φ (m u) (1 / G.degree u) (N v v) (p v) (-M u v)
      + K u v * (-M u v) ^ 3) := by
      simp only [Finset.sum_add_distrib]
      rw [← h2]
      simp only [mul_assoc, ← Finset.mul_sum]; ring
    rw [e] at h1; linarith
  -- sum at each vertex
  have hV : ∀ u, ∑ v ∈ G.neighborFinset u, (eR (s.Ac / 1000) b (c u) φ (m u) (1 / G.degree u) (N v v) (p v) (-M u v)
      + K u v * (-M u v) ^ 3)
      + ∑ v ∈ G.neighborFinset u, (K u u * M u u * p u * (M u u + N u u) / G.degree u
        + K u u * N u u * ((-M u v) * (1 + M u v)) - K u v * (-M u v) ^ 3)
      ≤ (G.degree u + 1) * (M u u - b * p u) - s.Ac / 1000 * G.degree u + (∑ w ∈ far G u, M u w ^ 2) / max (M u u) (N u u) := by
    intro u
    have hc0 := cOK u
    simp only [cellOK, Bool.and_eq_true] at hc0
    obtain ⟨⟨⟨⟨⟨⟨⟨-, k1⟩, k2⟩, l1⟩, r1⟩, r2⟩, r3⟩, r4⟩ := hc0
    have k2' := sgn u _ k2
    have := vertex_sum h u (by have := hd u; omega) (s.Ac / 1000) b φ0 (c u) (m u) (hm u) (hmu u) (hnu u) (hap u) (sgn u _ k1)
      (by simp only [lin] at k2' ⊢; push_cast at k2'; linarith) (sgn u _ l1) (sgn u _ r1) (sgn u _ r2) (sgn u _ r3) (sgn u _ r4)
    rw [hGR u, hD u]
    refine le_trans (le_of_eq ?_) this
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← hKe]; ring
  have hsum := Finset.sum_le_sum fun u (_ : u ∈ (univ : Finset V)) => hV u
  rw [Finset.sum_add_distrib] at hsum
  -- the sum of the T_v
  by_contra hcon
  push Not at hcon
  have hneg := Finset.sum_lt_sum_of_nonempty (univ_nonempty (α := V)) fun v _ => hcon v
  have e : ∑ v, ((M v v - b * p v) + ∑ u ∈ G.neighborFinset v, (M u u - b * p u)
      + (∑ w ∈ far G v, M v w ^ 2) / max (M v v) (N v v) - s.Ac / 1000 * G.degree v)
      = ∑ u, ((G.degree u + 1) * (M u u - b * p u) - s.Ac / 1000 * G.degree u + (∑ w ∈ far G u, M u w ^ 2) / max (M u u) (N u u)) := by
    have h2 := sum_adj_comm G fun u _ => M u u - b * p u
    simp only [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul] at h2
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, add_mul, one_mul] at h2 ⊢
    linarith
  rw [e] at hneg
  simp only [Finset.sum_const_zero] at hneg
  linarith

/-! ### The induction -/

/-- The statement (L) for one graph: there is an independent set `I` with
`a (|V| - |I|) + b tr p ≤ tr M`. -/
def Claim (a b : ℝ) {V : Type u} [Fintype V] (G : SimpleGraph V) (p : V → ℝ) (M : Matrix V V ℝ) : Prop :=
  ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ a * ((Fintype.card V : ℝ) - I.card) + b * ∑ u, p u ≤ M.trace

/-- the step from the graph induced on `S` to `G` -/
lemma Claim.step {a b : ℝ} {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {p : V → ℝ}
    {M : Matrix V V ℝ} (S J : Finset V) {M' : Matrix {u // u ∈ S} {u // u ∈ S} ℝ}
    (hc : Claim a b (G.comap (Subtype.val : {u // u ∈ S} → V)) (fun u => p u) M')
    (hJ : G.IsIndepSet (J : Set V)) (hd : Disjoint J S) (hJS : ∀ x ∈ J, ∀ y ∈ S, ¬ G.Adj x y)
    (h : M'.trace + a * ((Fintype.card V : ℝ) - S.card - J.card) + b * (∑ u, p u - ∑ u ∈ S, p u) ≤ M.trace) :
    Claim a b G p M := by
  obtain ⟨I, hI, hb⟩ := hc
  obtain ⟨I', h1, h2⟩ := lift_indep S J hJ hd hJS hI
  refine ⟨I', h1, ?_⟩
  rw [h2]; push_cast
  have e : ∑ u : {u // u ∈ S}, p u = ∑ u ∈ S, p u := Finset.sum_coe_sort S p
  rw [e, Fintype.card_coe] at hb
  linarith

set_option maxHeartbeats 1000000 in
theorem fracL {s : Strip} (hs : Good s) {φ : ℝ} (hφ : InI φ s.phi) (k : ℕ) : ∀ (V : Type u) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ), Fintype.card V = k → (∀ v, ∃ j : ℤ, p v = j - φ) →
    ∀ M N : Matrix V V ℝ, Pair G p M N → Claim (s.Ac / 1000) (s.B / 1000) G p M := by
  have sc := sc_of_static hs.st hφ
  set b : ℝ := (s.B : ℝ) / 1000 with hb
  have p1 := sc.p1
  have p2 := sc.p2
  have b1 := sc.b1
  have b2 := sc.b2
  have c1 := sc.c1
  have c1' := sc.c1'
  have c2 := sc.c2
  rw [← hb] at b1 b2 c1 c1' c2
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro V _ _ G _ p hk hp M N h
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨∅, by simp, by simp [Matrix.trace]⟩
  -- the induction hypothesis for an induced subgraph
  have IH : ∀ (S : Finset V), S.card < Fintype.card V → ∀ (M' N' : Matrix {u // u ∈ S} {u // u ∈ S} ℝ),
      Pair (G.comap (Subtype.val : {u // u ∈ S} → V)) (fun u => p u) M' N' →
      Claim (s.Ac / 1000) b (G.comap (Subtype.val : {u // u ∈ S} → V)) (fun u => p u) M' := by
    intro S hS M' N' h'
    exact ih _ (by rw [← hk]; exact hS) _ _ _ (Fintype.card_coe S) (fun v => hp v) M' N' h'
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
    · intro a ha y _ hadj
      rw [Finset.mem_singleton.1 ha] at hadj
      have : 0 < G.degree x := (G.degree_pos_iff_exists_adj x).2 ⟨y, hadj⟩
      omega
    · have m0 := h.M0 x
      have n0 := h.N0 x
      have hd := h.diag x
      have e1 : M.trace = M x x + ∑ u ∈ univ.erase x, M u u := er x fun u => M u u
      rw [e1, er x p, ce x, Finset.card_singleton]; push_cast
      have : b * p x ≤ M x x := by
        rcases le_total 0 (p x) with h0 | h0
        · nlinarith
        · nlinarith
      linarith
  push Not at h1
  -- (ii) a vertex with large G_x
  by_cases h2 : ∃ x, s.Ac / 1000 ≤ M x x - b * p x
  · obtain ⟨x, hx⟩ := h2
    obtain ⟨M', N', h', ht⟩ := h.del (univ.erase x)
    refine (IH _ (cl x) M' N' h').step _ ∅ (by simp) (by simp) (by simp) ?_
    have e1 : M.trace = M x x + ∑ u ∈ univ.erase x, M u u := er x fun u => M u u
    rw [e1, er x p, ce x, Finset.card_empty]; push_cast
    linarith
  push Not at h2
  -- (iii) now k ∈ {0,1,2}
  have hk3 : ∀ u, ∃ j : ℕ, j ≤ 2 ∧ p u = j - φ := by
    intro u
    obtain ⟨j, hj⟩ := hp u
    have m0 := h.M0 u
    have n0 := h.N0 u
    have hd := h.diag u
    have hu := h2 u
    have j0 : 0 ≤ j := by
      by_contra hc
      have : j ≤ -1 := by omega
      have : (j : ℝ) ≤ -1 := by exact_mod_cast this
      nlinarith
    have j2 : j ≤ 2 := by
      by_contra hc
      have : 3 ≤ j := by omega
      have : (3 : ℝ) ≤ j := by exact_mod_cast this
      nlinarith
    refine ⟨j.toNat, by omega, ?_⟩
    have : ((j.toNat : ℕ) : ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg j0
    rw [hj, this]
  -- (iv) a vertex of degree 1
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
    · intro a ha z hz hadj
      rw [Finset.mem_singleton.1 ha] at hadj
      have := huniq z hadj
      simp [hS, this] at hz
    · have e1 : M.trace = M x x + M y y + ∑ u ∈ S, M u u := e2 fun u => M u u
      rw [e1, e2 p, cS, Finset.card_singleton]; push_cast
      suffices (s.Ac : ℝ) / 1000 + b * (p x + p y) ≤ M x x + M y y by linarith
      have q0 : p x + p y ≤ M x x + M y y := by linarith [h.diag x, h.diag y, h.N0 x, h.N0 y]
      have q1 := h.edge_trace hy (c := 0) (s := 1) (by norm_num)
      have q2 := h.edge_trace hy (c := 8 / 17) (s := 15 / 17) (by norm_num)
      have q3 := h.edge_trace hy (c := -8 / 17) (s := 15 / 17) (by norm_num)
      have q4 := h.edge_trace hy (c := 20 / 29) (s := 21 / 29) (by norm_num)
      have q5 := h.edge_trace hy (c := -20 / 29) (s := 21 / 29) (by norm_num)
      obtain ⟨i, hi, hpx⟩ := hk3 x
      obtain ⟨j, hj, hpy⟩ := hk3 y
      rw [hpx, hpy] at q0 q1 q2 q3 q4 q5 ⊢
      obtain ⟨z0, z1, z2, z3, z4, z5⟩ := c2
      unfold C2R at z0 z1 z2 z3 z4 z5
      interval_cases i <;> interval_cases j <;> push_cast at q0 q1 q2 q3 q4 q5 ⊢ <;>
        first
        | (rcases z0 with z | z <;> linarith)
        | (rcases z1 with z | z <;> linarith)
        | (rcases z2 with z | z <;> linarith)
        | (rcases z3 with z | z <;> linarith)
        | (rcases z4 with z | z <;> linarith)
        | (rcases z5 with z | z <;> linarith)
  push Not at h3
  -- (v) all degrees are at least 2
  obtain ⟨v, hv⟩ := exists_T hs hφ h (fun u => by have := h1 u; have := h3 u; omega) hk3 (fun u => (h2 u).le)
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
  · intro a ha z hz hadj
    rw [Finset.mem_singleton.1 ha] at hadj
    simp only [far, mem_filter, mem_univ, true_and] at hz
    exact hz.2 hadj
  · have e1 : M.trace = M v v + ∑ u ∈ G.neighborFinset v, M u u + ∑ u ∈ far G v, M u u := split_sum G v fun u => M u u
    rw [e1, split_sum G v p, hcard, Finset.card_singleton]; push_cast
    rw [← hb, Finset.sum_sub_distrib, ← Finset.mul_sum] at hv
    linarith

end EdgeC
#print axioms EdgeC.fracL
