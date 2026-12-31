/- LE ≥ (28/19) τ: some vertex has T_v ≥ 0, and the induction. -/
import Univ2

open Finset Matrix
open LapEnergy

universe u

namespace Edge3

/-- the pair of cells is settled: by Lemma H', because it does not occur, or by the certificate -/
def Ok2 (A B : Cell) : Prop := (A.hand = true ∧ B.hand = true) ∨ (A.cl = 0 ∧ B.cl = 0) ∨ Acc A B []
def AllOk : Prop := ∀ A ∈ cells, ∀ B ∈ cells, Ok2 A B ∨ Ok2 B A

lemma InCl.pos {cl : ℕ} {y p d : ℝ} (h : InCl cl y p d) : 1 ≤ d := by
  obtain ⟨-, ⟨-, rfl⟩ | ⟨-, h2, -⟩ | ⟨-, h2⟩⟩ := h <;> linarith

lemma CellFor.g_eq {C : Cell} {cl : ℕ} {μ ν p m : ℝ} (h : CellFor C cl μ ν p m) (y θ : ℝ) :
    gR C y p m θ = μ - 14 / 19 * (1 - y) * p + (1 - 7 * y) * (1 + p * y - θ) * pen p := by
  unfold gR GR; rw [← h.mu, ← h.B]

set_option maxHeartbeats 1000000 in
/-- (EI) for one edge; the conditions at a leaf are assumed for both ends. -/
lemma edge3 (hR : AllOk) {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1 / 7) {C C' : Cell} {cl cl' : ℕ} {μ ν p m μ' ν' p' m' d d' t : ℝ}
    (h : CellFor C cl μ ν p m) (h' : CellFor C' cl' μ' ν' p' m') (hd : InCl cl y p d) (hd' : InCl cl' y p' d')
    (hcl : ¬ (cl = 0 ∧ cl' = 0)) (D0 : 0 < max μ ν) (D0' : 0 < max μ' ν') (ht : -(1 / 2) ≤ t ∧ t ≤ 2)
    (c1 : t ^ 2 ≤ μ * μ') (c2 : (1 - t) ^ 2 ≤ ν * ν') (r : p ≤ 0 → μ ≤ 833 / 950 + 14 / 19 * p) (r' : p' ≤ 0 → μ' ≤ 833 / 950 + 14 / 19 * p')
    (rp : -(119 / 100) ≤ p) (rp' : -(119 / 100) ≤ p')
    (pu : gR C y p m (d * y) ≤ 14 / 19 + (1 - 7 * y) * (d * y) * (7 / 50))
    (pv : gR C' y p' m' (d' * y) ≤ 14 / 19 + (1 - 7 * y) * (d' * y) * (7 / 50))
    (l1 : cl = 0 → μ * ν ≤ t * (1 - t)) (l1' : cl' = 0 → μ' * ν' ≤ t * (1 - t))
    (l2 : cl = 0 → gR C y p m (d * y) + gR C' y p' m' (d' * y) + t * (1 - t) / max μ ν - m ≤ 14 / 19 + (1 - 7 * y) * (d' * y - y) * (7 / 50))
    (l2' : cl' = 0 → gR C' y p' m' (d' * y) + gR C y p m (d * y) + t * (1 - t) / max μ' ν' - m' ≤ 14 / 19 + (1 - 7 * y) * (d * y - y) * (7 / 50)) :
    ∃ zu zv : ℝ, 0 ≤ zu ∧ 0 ≤ zv ∧ 0 ≤ eR C y p m (1 / d) (d * y) t zu ν' p' (pen p') + eR C' y p' m' (1 / d') (d' * y) t zv ν p (pen p)
      + 2 * wR C * wR C' * t ^ 3 := by
  -- the certificate for an ordered pair of cells
  have acc : ∀ {C C' : Cell} {cl cl' : ℕ} {μ ν p m μ' ν' p' m' d d' : ℝ}, CellFor C cl μ ν p m → CellFor C' cl' μ' ν' p' m' →
      Acc C C' [] → InCl cl y p d → InCl cl' y p' d' → 0 < max μ ν → 0 < max μ' ν' →
      t ^ 2 ≤ μ * μ' → (1 - t) ^ 2 ≤ ν * ν' →
      gR C y p m (d * y) ≤ 14 / 19 + (1 - 7 * y) * (d * y) * (7 / 50) →
      gR C' y p' m' (d' * y) ≤ 14 / 19 + (1 - 7 * y) * (d' * y) * (7 / 50) → (cl = 0 → μ * ν ≤ t * (1 - t)) →
      (cl = 0 → gR C y p m (d * y) + gR C' y p' m' (d' * y) + t * (1 - t) / max μ ν - m ≤ 14 / 19 + (1 - 7 * y) * (d' * y - y) * (7 / 50)) →
      ∃ zu zv : ℝ, 0 ≤ zu ∧ 0 ≤ zv ∧ 0 ≤ eR C y p m (1 / d) (d * y) t zu ν' p' (pen p') + eR C' y p' m' (1 / d') (d' * y) t zv ν p (pen p)
        + 2 * wR C * wR C' * t ^ 3 := by
    intro C C' cl cl' μ ν p m μ' ν' p' m' d d' h h' ha hd hd' D0 D0' c1 c2 pu pv l1 l2
    have mk : ∀ {C : Cell} {cl : ℕ} {μ ν p m : ℝ}, CellFor C cl μ ν p m →
        InI m ⟨0, C.mh, C.md⟩ ∧ InI p ⟨C.pl, C.ph, C.pd⟩ := by
      intro C cl μ ν p m h
      have md : (0 : ℝ) < C.md := by exact_mod_cast h.st.1
      exact ⟨⟨by simpa using mul_nonneg h.hm.1 md.le, h.hm.2⟩, h.hp⟩
    have hB : InB y t m p m' p' (rootBx C C') :=
      ⟨⟨by show ((0 : ℤ) : ℝ) ≤ y * ((7 : ℕ) : ℝ); push_cast; linarith, by show y * ((7 : ℕ) : ℝ) ≤ ((1 : ℤ) : ℝ); push_cast; linarith⟩,
        ⟨by show ((-1 : ℤ) : ℝ) ≤ t * ((2 : ℕ) : ℝ); push_cast; linarith [ht.1], by show t * ((2 : ℕ) : ℝ) ≤ ((4 : ℤ) : ℝ); push_cast; linarith [ht.2]⟩,
        (mk h).1, (mk h).2, (mk h').1, (mk h').2⟩
    have := EI_acc (Cu := C) (Cv := C') (fun hx => ha.sound h.cl2 h'.cl2 h.st h'.st hx) hy hy' hB (d := d) (d' := d')
      (by rw [h.cl_eq]; exact hd) (by rw [h'.cl_eq]; exact hd') (by rw [← h.D]; exact D0) (by rw [← h'.D]; exact D0')
      (by rw [← h.B]; exact pen_nonneg _) (by rw [← h'.B]; exact pen_nonneg _) (by rw [← h.mu, ← h'.mu]; exact c1)
      (by rw [← h.nu, ← h'.nu]; exact c2) pu pv (by rw [h.cl_eq, ← h.mu, ← h.nu]; exact l1) (by rw [h.cl_eq, ← h.D]; exact l2)
    rw [← h.nu, ← h'.nu, ← h.B, ← h'.B] at this
    exact this
  -- two hand cells
  have hand : C.hand = true → C'.hand = true → ∃ zu zv : ℝ, 0 ≤ zu ∧ 0 ≤ zv ∧
      0 ≤ eR C y p m (1 / d) (d * y) t zu ν' p' (pen p') + eR C' y p' m' (1 / d') (d' * y) t zv ν p (pen p)
        + 2 * wR C * wR C' * t ^ 3 := by
    intro e e'
    obtain ⟨a1, a2, a3, a4, a5⟩ := h.hand e
    obtain ⟨b1, b2, b3, b4, b5⟩ := h'.hand e'
    refine ⟨0, 0, le_refl _, le_refl _, ?_⟩
    have mu : μ = m := by rw [h.mu]; unfold muR; rw [a2]; simp
    have nu : ν = m - p := by rw [h.nu]; unfold nuR; rw [a2]; simp
    have mu' : μ' = m' := by rw [h'.mu]; unfold muR; rw [b2]; simp
    have nu' : ν' = m' - p' := by rw [h'.nu]; unfold nuR; rw [b2]; simp
    have DD : max μ ν = m - p := by rw [mu, nu, max_eq_right (by linarith)]
    have DD' : max μ' ν' = m' - p' := by rw [mu', nu', max_eq_right (by linarith)]
    have H := lemmaH (y := y) (m := m) (m' := m') (P := -p) (P' := -p') (t := t) (d := d) (d' := d') hy hy' h.hm.1 h'.hm.1
      (by linarith) (by linarith) (by linarith) (by linarith) (by rw [← sub_eq_add_neg, ← DD]; exact D0) (by rw [← sub_eq_add_neg, ← DD']; exact D0')
      hd.pos hd'.pos (by linarith [hd.1]) (by linarith [hd'.1]) (by linarith [r a1]) (by linarith [r' b1])
      (by rw [← mu, ← mu']; exact c1) (by rw [← sub_eq_add_neg, ← sub_eq_add_neg, ← nu, ← nu']; exact c2)
    refine le_of_le_of_eq H ?_
    unfold eR
    rw [h.g_eq, h'.g_eq, ← h.D, ← h'.D, DD, DD', pen_neg a1, pen_neg b1, a3, b3, a4, b4, a5, b5, mu, mu', sub_eq_add_neg m, sub_eq_add_neg m']
    ring
  rcases hR C h.mem C' h'.mem with h0 | h0
  · rcases h0 with ⟨e, e'⟩ | ⟨e, e'⟩ | ha
    · exact hand e e'
    · exact absurd ⟨h.cl_eq ▸ e, h'.cl_eq ▸ e'⟩ hcl
    · exact acc h h' ha hd hd' D0 D0' c1 c2 pu pv l1 l2
  · rcases h0 with ⟨e, e'⟩ | ⟨e, e'⟩ | ha
    · exact hand e' e
    · exact absurd ⟨h.cl_eq ▸ e', h'.cl_eq ▸ e⟩ hcl
    · obtain ⟨zv, zu, z1, z2, z3⟩ := acc h' h ha hd' hd D0' D0 (by linarith) (by linarith) pv pu l1' l2'
      exact ⟨zu, zv, z2, z1, by linarith⟩

section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {p : V → ℝ} {M N : Matrix V V ℝ}

/-- `g_u = G_u + s eps_u B(p_u)` -/
noncomputable def gg (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ) (M : Matrix V V ℝ) (y : ℝ) (u : V) : ℝ :=
  M u u - 14 / 19 * (1 - y) * p u + (1 - 7 * y) * (1 + p u * y - G.degree u * y) * pen (p u)

set_option maxHeartbeats 2000000 in
/-- Under the reductions of section 3 some `T_v` is nonnegative. -/
lemma exists_T3 (hR : AllOk) [Nonempty V] {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1 / 7) (h : Pair G p M N) (hd : ∀ u, 0 < G.degree u)
    (he : ∀ u, (G.degree u : ℝ) * y ≤ 1 + p u * y) (hK : ∀ u v, G.Adj u v → ¬ (G.degree u = 1 ∧ G.degree v = 1))
    (hP : ∀ u, gg G p M y u ≤ 14 / 19 + (1 - 7 * y) * (G.degree u * y) * (7 / 50)) :
    ∃ v, 0 ≤ gg G p M y v + ∑ u ∈ G.neighborFinset v, gg G p M y u + (∑ w ∈ far G v, M v w ^ 2) / max (M v v) (N v v)
      - 14 / 19 * G.degree v
      - (1 - 7 * y) * y * ∑ w ∈ far G v, pen (p w) * ((G.neighborFinset w ∩ G.neighborFinset v).card : ℝ) := by
  by_contra hcon
  push Not at hcon
  have hs : 0 ≤ 1 - 7 * y := by linarith
  have dg : ∀ u, (1 : ℝ) ≤ G.degree u := fun u => by exact_mod_cast hd u
  -- ranges and cells
  have rg := fun u => ranges (θ := G.degree u * y) (h.M0 u) (h.N0 u) (h.diag u) hy.le hy' (he u) (hP u)
  let cl : V → ℕ := fun u => if G.degree u = 1 then 0 else if G.degree u ≤ 6 then 1 else 2
  have cl2 : ∀ u, cl u ≤ 2 := fun u => by simp only [cl]; split_ifs <;> omega
  have cl0 : ∀ u, cl u = 0 → G.degree u = 1 := fun u hu => by
    simp only [cl] at hu; split_ifs at hu; assumption
  have hin : ∀ u, InCl (cl u) y (p u) (G.degree u) := by
    intro u
    refine ⟨he u, ?_⟩
    simp only [cl]
    by_cases h1 : G.degree u = 1
    · left; simp [h1]
    · by_cases h6 : G.degree u ≤ 6
      · right; left
        have : 2 ≤ G.degree u := by have := hd u; omega
        exact ⟨by simp [h1, h6], by exact_mod_cast this, by exact_mod_cast h6⟩
      · right; right
        have : 7 ≤ G.degree u := by omega
        exact ⟨by simp [h1, h6], by exact_mod_cast this⟩
  have cell := fun u => exists_cell (cl2 u) (h.M0 u) (h.N0 u) (h.diag u) (rg u).1 (rg u).2.1 (rg u).2.2.1 (rg u).2.2.2
  choose C m hC using cell
  have hgg : ∀ u, gR (C u) y (p u) (m u) (G.degree u * y) = gg G p M y u := fun u => (hC u).g_eq y _
  have Dpos : ∀ u, 0 < max (M u u) (N u u) := fun u => by
    obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj u).1 (hd u)
    exact h.D_pos hw
  -- bounds for t
  have nu32 : ∀ u, N u u ≤ 3 / 2 := fun u => by
    obtain ⟨r1, r2, r3, r4⟩ := rg u
    have := h.diag u
    rcases le_total 0 (p u) with h0 | h0
    · linarith [r3 h0]
    · linarith [r4 h0]
  have muPM : ∀ u, M u u ≤ 833 / 250 := fun u => by
    obtain ⟨r1, r2, r3, r4⟩ := rg u
    have := h.diag u
    rcases le_total 0 (p u) with h0 | h0
    · linarith [r3 h0]
    · linarith [r4 h0]
  have tb : ∀ u v, G.Adj u v → -(1 / 2) ≤ -M u v ∧ -M u v ≤ 2 := by
    intro u v huv
    have mM := minor h.hM u v
    have mN := minor h.hN u v
    rw [h.adj huv] at mN
    have b1 : (1 + M u v) ^ 2 ≤ (3 / 2) ^ 2 := mN.trans (by
      calc _ ≤ 3 / 2 * (3 / 2) := mul_le_mul (nu32 u) (nu32 v) (h.N0 v) (by norm_num)
        _ = _ := by norm_num)
    have b1 := abs_le.1 (abs_le_of_sq_le_sq b1 (by norm_num))
    refine ⟨by linarith [b1.2], ?_⟩
    have cs : ∀ a b, G.Adj a b → p a ≤ 0 → M a b ^ 2 ≤ 4 := by
      intro a b _ ha
      calc _ ≤ M a a * M b b := minor h.hM a b
        _ ≤ 833 / 950 * (833 / 250) := mul_le_mul (by linarith [(rg a).2.2.2 ha]) (muPM b) (h.M0 b) (by norm_num)
        _ ≤ 4 := by norm_num
    rcases le_total (p u) 0 with h0 | h0
    · have := cs u v huv h0
      have := abs_le.1 (abs_le_of_sq_le_sq (show M u v ^ 2 ≤ 2 ^ 2 by linarith) (by norm_num))
      linarith [this.1]
    rcases le_total (p v) 0 with h1 | h1
    · have := cs v u huv.symm h1
      rw [h.Mc v u] at this
      have := abs_le.1 (abs_le_of_sq_le_sq (show M u v ^ 2 ≤ 2 ^ 2 by linarith) (by norm_num))
      linarith [this.1]
    · have n1 : N u u ≤ 1 := by linarith [(rg u).2.2.1 h0]
      have n2 : N v v ≤ 1 := by linarith [(rg v).2.2.1 h1]
      have : (1 + M u v) ^ 2 ≤ 1 ^ 2 := mN.trans (by
        calc _ ≤ (1 : ℝ) * 1 := mul_le_mul n1 n2 (h.N0 v) (by norm_num)
          _ = _ := by norm_num)
      have := abs_le.1 (abs_le_of_sq_le_sq this (by norm_num))
      linarith [this.1]
  -- a leaf u with neighbour v
  have leaf : ∀ u v, G.Adj u v → cl u = 0 → M u u * N u u ≤ (-M u v) * (1 - -M u v) ∧
      gR (C u) y (p u) (m u) (G.degree u * y) + gR (C v) y (p v) (m v) (G.degree v * y) + (-M u v) * (1 - -M u v) / max (M u u) (N u u) - m u
        ≤ 14 / 19 + (1 - 7 * y) * (G.degree v * y - y) * (7 / 50) := by
    intro u v huv h0
    have d1 := cl0 u h0
    have nb : G.neighborFinset u = {v} := by
      have hc : (G.neighborFinset u).card = 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree, d1]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hc
      have : v ∈ G.neighborFinset u := by simpa using huv
      rw [hw] at this ⊢; rw [Finset.mem_singleton.1 this]
    have row := h.row u
    rw [nb, Finset.sum_singleton] at row
    have ξ0 : 0 ≤ ∑ w ∈ far G u, M u w ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have e : (-M u v) * (1 - -M u v) = (-M u v) * (1 + M u v) := by ring
    rw [e, row]
    refine ⟨by linarith, ?_⟩
    have T := hcon u
    rw [nb, Finset.sum_singleton, d1] at T
    rw [hgg, hgg]
    have hprod : M u u * N u u = max (M u u) (N u u) * m u := by
      rw [(hC u).D, (hC u).mu, (hC u).nu]; unfold muR nuR DR; split_ifs <;> ring
    have e2 : (M u u * N u u + ∑ w ∈ far G u, M u w ^ 2) / max (M u u) (N u u)
        = m u + (∑ w ∈ far G u, M u w ^ 2) / max (M u u) (N u u) := by
      rw [hprod, add_div, mul_div_cancel_left₀ _ (Dpos u).ne']
    rw [e2]
    have lost : ∑ w ∈ far G u, pen (p w) * ((G.neighborFinset w ∩ {v}).card : ℝ) ≤ 7 / 50 * (G.degree v - 1) := by
      have s1 : ∀ w ∈ far G u, pen (p w) * ((G.neighborFinset w ∩ {v}).card : ℝ) ≤ if w ∈ (G.neighborFinset v).erase u then 7 / 50 else 0 := by
        intro w hw
        have hwu : w ≠ u := by simp only [far, mem_filter, mem_univ, true_and] at hw; exact hw.1
        by_cases hwv : G.Adj v w
        · have : G.neighborFinset w ∩ {v} = {v} := by
            ext x; simp only [mem_inter, mem_singleton, SimpleGraph.mem_neighborFinset]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ hwv.symm, h⟩⟩
          rw [this, if_pos (by simp [hwu, hwv])]; simp; linarith [pen_le (p w)]
        · have : G.neighborFinset w ∩ {v} = ∅ := by
            ext x; simp only [mem_inter, mem_singleton, SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
            rintro ⟨h1, rfl⟩; exact hwv h1.symm
          rw [this]; simp; split_ifs <;> norm_num
      refine (Finset.sum_le_sum s1).trans ((Finset.sum_le_univ_sum_of_nonneg fun w => by split_ifs <;> norm_num).trans (le_of_eq ?_))
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.card_erase_of_mem (by simpa using huv.symm),
        SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, Nat.cast_sub (hd v)]; push_cast; ring
    have := mul_le_mul_of_nonneg_left lost (mul_nonneg hs hy.le)
    push_cast at T
    linarith
  -- the edge inequality
  have hE : ∀ u v, ∃ zu zv : ℝ, 0 ≤ zu ∧ 0 ≤ zv ∧ (G.Adj u v →
      0 ≤ eR (C u) y (p u) (m u) (1 / G.degree u) (G.degree u * y) (-M u v) zu (N v v) (p v) (pen (p v))
        + eR (C v) y (p v) (m v) (1 / G.degree v) (G.degree v * y) (-M v u) zv (N u u) (p u) (pen (p u))
        + 2 * wR (C u) * wR (C v) * (-M u v) ^ 3) := by
    intro u v
    by_cases huv : G.Adj u v
    · have mM := minor h.hM u v
      have mN := minor h.hN u v
      rw [h.adj huv] at mN
      have L1 := leaf u v huv
      have L2 := leaf v u huv.symm
      rw [h.Mc v u] at L2
      obtain ⟨zu, zv, a, b, c⟩ := edge3 hR hy hy' (hC u) (hC v) (hin u) (hin v) (fun hc => hK u v huv ⟨cl0 u hc.1, cl0 v hc.2⟩)
        (Dpos u) (Dpos v) (tb u v huv) (by linarith) (by linarith) (rg u).2.2.2 (rg v).2.2.2 (rg u).1 (rg v).1
        (by rw [hgg]; exact hP u) (by rw [hgg]; exact hP v) (fun h0 => (L1 h0).1) (fun h0 => (L2 h0).1)
        (fun h0 => (L1 h0).2) (fun h0 => (L2 h0).2)
      refine ⟨zu, zv, a, b, fun _ => ?_⟩
      rw [h.Mc v u]; exact c
    · exact ⟨0, 0, le_refl _, le_refl _, fun h => absurd h huv⟩
  choose z z' hz hz' hE using hE
  -- the Schur product with K = w wᵀ
  set K : Matrix V V ℝ := Matrix.of fun u v => ∑ _i : Fin 1, 1 * wR (C u) * wR (C v) with hKd
  have hKp : K.PosSemidef := by
    have := posSemidef_gram (V := V) (fun _ : Fin 1 => 1) (fun _ => zero_le_one) (fun _ u => wR (C u))
    exact this
  have hKe : ∀ u v, K u v = wR (C u) * wR (C v) := fun u v => by simp [hKd]
  have hS := h.schur hd hKp
  let e : (V → V → ℝ) → V → V → ℝ := fun ζ u v =>
    eR (C u) y (p u) (m u) (1 / G.degree u) (G.degree u * y) (-M u v) (ζ u v) (N v v) (p v) (pen (p v))
  let R : V → ℝ := fun u => (G.degree u + 1) * gg G p M y u - 14 / 19 * G.degree u
      + (∑ w ∈ far G u, M u w ^ 2) / max (M u u) (N u u)
      - (1 - 7 * y) * y * ((G.degree u - 1) * ∑ v ∈ G.neighborFinset u, pen (p v))
  let W : ℝ := ∑ u, ∑ v ∈ G.neighborFinset u, K u v * (-M u v) ^ 3
  -- each choice of z gives the same bound
  have bd : ∀ ζ : V → V → ℝ, (∀ u v, 0 ≤ ζ u v) → ∑ u, ∑ v ∈ G.neighborFinset u, e ζ u v + W ≤ ∑ u, R u := by
    intro ζ hζ
    have h1 := Finset.sum_le_sum fun u (_ : u ∈ (univ : Finset V)) => vertex_sum3 (y := y) h u (hd u) (hC u) (ζ u) (hζ u)
    have h2 : ∑ u, ∑ v ∈ G.neighborFinset u, (K u u * M u u * p u * (M u u + N u u) / G.degree u
      + K u u * N u u * ((-M u v) * (1 + M u v)) - K u v * (-M u v) ^ 3)
        = ∑ u, ∑ v ∈ G.neighborFinset u, (wR (C u) ^ 2 * (M u u * p u * (M u u + N u u) / G.degree u + N u u * ((-M u v) * (1 + M u v)))) - W := by
      simp only [W, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [hKe u u]; ring
    rw [h2] at hS
    have h3 : ∑ u, ∑ v ∈ G.neighborFinset u, (e ζ u v
        + wR (C u) ^ 2 * (M u u * p u * (M u u + N u u) / G.degree u + N u u * ((-M u v) * (1 + M u v)))) ≤ ∑ u, R u := by
      refine h1.trans (le_of_eq (Finset.sum_congr rfl fun u _ => ?_))
      simp only [R]; rw [hgg]
    simp only [Finset.sum_add_distrib] at h3
    linarith
  have b1 := bd z hz
  have b2 := bd (fun u v => z' v u) (fun u v => hz' v u)
  have hsum : 0 ≤ ∑ u, ∑ v ∈ G.neighborFinset u, (e z u v + e (fun u v => z' v u) v u + 2 * (K u v * (-M u v) ^ 3)) := by
    refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v hv => ?_
    have := hE u v (by simpa using hv)
    refine le_of_le_of_eq this ?_
    rw [hKe]; simp only [e]; ring
  have hR0 : 0 ≤ ∑ u, R u := by
    have c := sum_adj_comm G (e fun u v => z' v u)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    rw [← c] at hsum
    simp only [W] at b1 b2
    linarith
  -- the sum of the T_v
  have hneg := Finset.sum_lt_sum_of_nonempty (univ_nonempty (α := V)) fun v _ => hcon v
  simp only [Finset.sum_const_zero] at hneg
  have dc := lost_edges G (fun u => pen (p u)) (fun u => pen_nonneg _)
  have dc := mul_le_mul_of_nonneg_left dc (mul_nonneg hs hy.le)
  have h2 := sum_adj_comm G fun u _ => gg G p M y u
  simp only [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul] at h2
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hneg
  have hRe : ∑ u, R u = ∑ u, (G.degree u : ℝ) * gg G p M y u + ∑ u, gg G p M y u - 14 / 19 * ∑ u, (G.degree u : ℝ)
      + ∑ u, (∑ w ∈ far G u, M u w ^ 2) / max (M u u) (N u u)
      - (1 - 7 * y) * y * ∑ u, (((G.degree u : ℝ) - 1) * ∑ v ∈ G.neighborFinset u, pen (p v)) := by
    simp only [R, Finset.sum_sub_distrib, Finset.sum_add_distrib, add_mul, one_mul, ← Finset.mul_sum]
  rw [hRe] at hR0
  linarith
end
end Edge3
