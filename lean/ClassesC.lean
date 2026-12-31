/- LE(G) ≥ (12/7) τ(G) for cographs, and the constant is best possible. -/
import CotreeIneq

open Matrix Finset

universe u

namespace LapEnergy
namespace CT

lemma phi_nat (l : List ℕ) (c : ℕ) : phi l c + c * l.length = (l.sum : ℝ) + ((l.map fun x => c - x).sum : ℕ) := by
  induction l with
  | nil => simp [phi]
  | cons x l ih =>
    rw [phi_cons]; simp only [List.length_cons, List.sum_cons, List.map_cons]; push_cast
    have : max ((x : ℝ) - c) 0 + c = x + ((c - x : ℕ) : ℝ) := by
      rcases le_total c x with h | h
      · have h' : (c : ℝ) ≤ x := by exact_mod_cast h
        rw [max_eq_left (by linarith), Nat.sub_eq_zero_of_le h]; push_cast; ring
      · have h' : (x : ℝ) ≤ c := by exact_mod_cast h
        rw [max_eq_right (by linarith), Nat.cast_sub h]; ring
    push_cast at ih; linarith

/-- `Σ (λ - c)^+` is linear between consecutive integers -/
lemma phi_interp (l : List ℕ) (j : ℕ) {c : ℝ} (h1 : (j : ℝ) ≤ c) (h2 : c ≤ j + 1) : phi l c = (j + 1 - c) * phi l j + (c - j) * phi l ((j + 1 : ℕ) : ℝ) := by
  induction l with
  | nil => simp [phi]
  | cons x l ih =>
    rw [phi_cons, phi_cons, phi_cons, ih]; push_cast
    rcases Nat.lt_or_ge j x with h | h
    · have h' : (j : ℝ) + 1 ≤ x := by exact_mod_cast h
      rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    · have h' : (x : ℝ) ≤ j := by exact_mod_cast h
      rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; ring

lemma phi_eq (t : CT) (c : ℕ) : phi t.sp c = t.z - c * (t.n - 1) + t.nu c := by
  have := phi_nat t.sp c
  rw [sum_sp] at this
  have l : (t.sp.length : ℝ) = t.n - 1 := by rw [← len t]; push_cast; ring
  rw [l] at this; show _ = _ + (((t.sp.map fun x => c - x).sum : ℕ) : ℝ); linarith

/-- the inequality for all real `c ≥ 0` -/
lemma phi_ge (t : CT) {c : ℝ} (c0 : 0 ≤ c) : ∃ b : ℝ, (∀ s : CT, 6 / 7 * ((s.n : ℝ) - s.α) + b * (s.z - c * s.n) ≤ phi s.sp c) := by
  obtain ⟨j, hj⟩ : ∃ j, j = ⌊c⌋₊ := ⟨_, rfl⟩
  have h1 : (j : ℝ) ≤ c := by rw [hj]; exact Nat.floor_le c0
  have h2 : c ≤ j + 1 := by rw [hj]; exact (Nat.lt_floor_add_one c).le
  have key : ∀ b : ℝ, (∀ s : CT, ∀ i, i = j ∨ i = j + 1 → 6 / 7 * ((s.n : ℝ) - s.α) + b * (s.z - i * s.n) ≤ phi s.sp i) →
      ∀ s : CT, 6 / 7 * ((s.n : ℝ) - s.α) + b * (s.z - c * s.n) ≤ phi s.sp c := by
    intro b h s
    have a1 := mul_le_mul_of_nonneg_left (h s j (Or.inl rfl)) (show 0 ≤ (j : ℝ) + 1 - c by linarith)
    have a2 := mul_le_mul_of_nonneg_left (h s (j + 1) (Or.inr rfl)) (show 0 ≤ c - j by linarith)
    rw [phi_interp s.sp j h1 h2]
    refine le_trans (le_of_eq ?_) (add_le_add a1 a2)
    push_cast; ring
  rcases Nat.lt_or_ge j 3 with hj3 | hj3
  · refine ⟨4 / 7, key _ fun s i hi => ?_⟩
    rw [phi_eq]
    have hi3 : i ≤ 3 := by omega
    have I := ine s; have B := bas s
    have : ((6 + 3 * i) * s.n : ℕ) ≤ 7 * (i + s.nu i) + 3 * s.z + 6 * s.α := by
      interval_cases i
      · have := B.t2; have := B.v0; omega
      · have := I.c21; omega
      · have := I.c22; omega
      · have := I.c23; omega
    have : ((6 + 3 * i) * s.n : ℝ) ≤ 7 * (i + s.nu i) + 3 * s.z + 6 * s.α := by exact_mod_cast this
    linarith
  · refine ⟨6 / 7, key _ fun s i hi => ?_⟩
    rw [phi_eq]
    have := (ine s).c13 i (by omega)
    have : ((i + 6) * s.n : ℝ) ≤ 7 * (i + s.nu i) + s.z + 6 * s.α := by exact_mod_cast this
    linarith
end CT

section
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma tau_le_of_no_edge (hE : ¬ ∃ u v, G.Adj u v) : (Fintype.card V : ℝ) ≤ G.indepNum := by
  push Not at hE
  have : G.IsIndepSet ((Finset.univ : Finset V) : Set V) := fun x _ y _ _ => hE x y
  exact_mod_cast this.card_le_indepNum

/-- **LE(G) ≥ (12/7) τ(G) for every cograph `G`** (a graph without induced path on four vertices, connected or not). -/
theorem lapEnergy_ge_of_cograph (h : IsCograph G) : 12 / 7 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have := tau_le_of_no_edge (G := G) (fun ⟨u, _⟩ => hV.elim u)
    have := tn_nonneg (lapS G (2 * (G.edgeFinset.card : ℝ) / Fintype.card V))
    rw [lapEnergy_eq_tn]; linarith
  obtain ⟨t, ht⟩ := P4free.rep (G := G) _ Finset.univ rfl Finset.univ_nonempty (fun a _ b _ c _ d _ h1 h2 h3 n1 n2 n3 n4 => h.no_P4 h1 h2 h3 n1 n2 n3 n4)
  obtain ⟨b, hb⟩ := CT.phi_ge t (show 0 ≤ 2 * (G.edgeFinset.card : ℝ) / Fintype.card V by positivity)
  have := lapEnergy_ge_of_Wset (G := G) (a := 6 / 7) (b := b) (by norm_num) (by
    obtain ⟨I, hI, iI, cI⟩ := ht.ind
    obtain ⟨Q, hQ, -, fQ⟩ := ht.spec (2 * (G.edgeFinset.card : ℝ) / Fintype.card V)
    refine ⟨I, hI, iI, Q, hQ, ?_⟩
    rw [fQ, ht.deg, ht.card, cI]; exact hb t)
  linarith
end

/-! ### The constant 12/7 is best possible -/

/-- `r K₂ ∨ r K₂`: the vertices are `(side, pair, end)`; two vertices are adjacent if they are on different sides, or form a pair -/
def twoSides (r : ℕ) : SimpleGraph (Bool × Fin r × Bool) where
  Adj p q := p.1 ≠ q.1 ∨ (p.2.1 = q.2.1 ∧ p.2.2 ≠ q.2.2 ∧ p.1 = q.1)
  symm := ⟨fun p q h => h.imp Ne.symm fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨fun p h => h.elim (fun h => h rfl) fun h => h.2.1 rfl⟩
instance (r : ℕ) : DecidableRel (twoSides r).Adj := fun p q => inferInstanceAs (Decidable (p.1 ≠ q.1 ∨ (p.2.1 = q.2.1 ∧ p.2.2 ≠ q.2.2 ∧ p.1 = q.1)))
lemma twoSides_adj {r : ℕ} (p q : Bool × Fin r × Bool) : (twoSides r).Adj p q ↔ p.1 ≠ q.1 ∨ (p.2.1 = q.2.1 ∧ p.2.2 ≠ q.2.2 ∧ p.1 = q.1) := Iff.rfl

/-- `r K₂ ∨ r K₂` and two copies of `K_{2r}` -/
abbrev cogEx (r : ℕ) : SimpleGraph ((Bool × Fin r × Bool) ⊕ (Fin 2 × Fin (2 * r))) := twoSides r ⊕g copies (Fin 2) ⊤

lemma cogEx_cograph (r : ℕ) : IsCograph (cogEx r) := by
  constructor
  intro e
  have a : ∀ i j : Fin 4, (SimpleGraph.pathGraph 4).Adj i j ↔ (cogEx r).Adj (e i) (e j) := fun i j => e.map_adj_iff.symm
  have h01 := (a 0 1).1 (by rw [SimpleGraph.pathGraph_adj]; decide)
  have h12 := (a 1 2).1 (by rw [SimpleGraph.pathGraph_adj]; decide)
  have h23 := (a 2 3).1 (by rw [SimpleGraph.pathGraph_adj]; decide)
  have h02 : ¬ (cogEx r).Adj (e 0) (e 2) := fun h => absurd ((a 0 2).2 h) (by rw [SimpleGraph.pathGraph_adj]; decide)
  have h13 : ¬ (cogEx r).Adj (e 1) (e 3) := fun h => absurd ((a 1 3).2 h) (by rw [SimpleGraph.pathGraph_adj]; decide)
  have h03 : ¬ (cogEx r).Adj (e 0) (e 3) := fun h => absurd ((a 0 3).2 h) (by rw [SimpleGraph.pathGraph_adj]; decide)
  have n02 : e 0 ≠ e 2 := fun h => absurd (e.injective h) (by decide)
  generalize e 0 = x at *; generalize e 1 = y at *; generalize e 2 = z at *; generalize e 3 = w at *
  rcases x with ⟨x1, x2, x3⟩ | ⟨x1, x2⟩ <;> rcases y with ⟨y1, y2, y3⟩ | ⟨y1, y2⟩ <;> rcases z with ⟨z1, z2, z3⟩ | ⟨z1, z2⟩ <;> rcases w with ⟨w1, w2, w3⟩ | ⟨w1, w2⟩ <;>
    first | (simp at h01; done) | (simp at h12; done) | (simp at h23; done) | skip
  · rw [SimpleGraph.sum_adj_inl, twoSides_adj] at h01 h12 h02 h13 h03
    dsimp only at h01 h12 h02 h13 h03
    have s1 : x1 = z1 := by by_contra h; exact h02 (Or.inl h)
    have s2 : y1 = w1 := by by_contra h; exact h13 (Or.inl h)
    have s3 : x1 = w1 := by by_contra h; exact h03 (Or.inl h)
    have t1 := h01.resolve_left (fun h => h (s3.trans s2.symm))
    have t2 := h12.resolve_left (fun h => h (s2.trans (s3.symm.trans s1)))
    have t3 : x3 = z3 := by
      have a1 := t1.2.1; have a2 := t2.2.1
      revert a1 a2; cases x3 <;> cases y3 <;> cases z3 <;> simp
    exact n02 (by rw [s1, t1.1, t2.1, t3])
  · rw [SimpleGraph.sum_adj_inr] at *
    have k1 : x1 = y1 ∧ _ := h01; have k2 : y1 = z1 ∧ _ := h12
    refine h02 ⟨k1.1.trans k2.1, fun h => n02 ?_⟩
    have h : x2 = z2 := h
    rw [k1.1, k2.1, h]

lemma sum_ts {r : ℕ} (f : Bool × Fin r × Bool → ℝ) : ∑ p, f p = ∑ i, (f (true, i, true) + f (true, i, false) + f (false, i, true) + f (false, i, false)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Fintype.sum_bool]; ring

lemma twoSides_deg (r : ℕ) (p : Bool × Fin r × Bool) : ((twoSides r).degree p : ℝ) = 2 * r + 1 := by
  rw [LS.deg_eq, sum_ts]
  obtain ⟨a, i, x⟩ := p
  have : ∀ j : Fin r, ((if (twoSides r).Adj (a, i, x) (true, j, true) then (1 : ℝ) else 0) + (if (twoSides r).Adj (a, i, x) (true, j, false) then 1 else 0)
      + (if (twoSides r).Adj (a, i, x) (false, j, true) then 1 else 0) + if (twoSides r).Adj (a, i, x) (false, j, false) then 1 else 0) = 2 + if i = j then 1 else 0 := by
    intro j; simp only [twoSides_adj]
    cases a <;> cases x <;> by_cases h : i = j <;> simp [h] <;> norm_num
  rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (mem_univ _)]; simp; ring

/-- `‖L - 2r I‖₁ ≤ 8r` for `r K₂ ∨ r K₂` -/
lemma twoSides_tn (r : ℕ) : tn (lapS (twoSides r) (2 * r)) ≤ 8 * r := by
  let sg : Bool → ℝ := fun b => if b then 1 else -1
  let B1 : Matrix (Bool × Fin r) (Bool × Fin r × Bool) ℝ := Matrix.of fun k u => if (u.1, u.2.1) = k then sg u.2.2 else 0
  let R1 : Matrix (Bool × Fin r × Bool) (Bool × Fin r × Bool) ℝ := B1ᴴ * B1
  let R2 : Matrix (Bool × Fin r × Bool) (Bool × Fin r × Bool) ℝ := Matrix.of fun u v => ∑ k : Fin 1, (fun _ => (1 / 2 : ℝ)) k * (fun (_ : Fin 1) u => sg u.1) k u * (fun (_ : Fin 1) u => sg u.1) k v
  let R3 : Matrix (Bool × Fin r × Bool) (Bool × Fin r × Bool) ℝ := Matrix.of fun u v => ∑ k : Fin 1, (fun _ => (1 / 2 : ℝ)) k * (fun (_ : Fin 1) _ => (1 : ℝ)) k u * (fun (_ : Fin 1) _ => (1 : ℝ)) k v
  have p1 : R1.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self B1
  have p2 : R2.PosSemidef := posSemidef_gram (V := Bool × Fin r × Bool) (fun _ : Fin 1 => (1 / 2 : ℝ)) (fun _ => by norm_num) _
  have p3 : R3.PosSemidef := posSemidef_gram (V := Bool × Fin r × Bool) (fun _ : Fin 1 => (1 / 2 : ℝ)) (fun _ => by norm_num) _
  have e1 : ∀ u v, R1 u v = if u.1 = v.1 ∧ u.2.1 = v.2.1 then sg u.2.2 * sg v.2.2 else 0 := by
    intro u v
    show (B1ᴴ * B1) u v = _
    rw [Matrix.mul_apply]
    simp only [B1, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    rw [Finset.sum_eq_single (u.1, u.2.1)]
    · by_cases h : u.1 = v.1 ∧ u.2.1 = v.2.1
      · rw [if_pos rfl, if_pos h, if_pos (by rw [h.1, h.2])]
      · have h2 : ¬ ((v.1, v.2.1) = (u.1, u.2.1)) := fun h' => h ⟨(congrArg Prod.fst h').symm, (congrArg Prod.snd h').symm⟩
        rw [if_neg h, if_neg h2, mul_zero]
    · intro k _ hk; rw [if_neg (Ne.symm hk)]; ring
    · intro h; exact absurd (mem_univ _) h
  have e2 : ∀ u v, R2 u v = 1 / 2 * sg u.1 * sg v.1 := fun u v => by simp [R2]
  have e3 : ∀ u v, R3 u v = 1 / 2 := fun u v => by simp [R3]
  have := tn_le (H := lapS (twoSides r) (2 * r)) (p1.add p2) p3 (by
    ext u v
    rw [Matrix.sub_apply, Matrix.add_apply, e1, e2, e3, lapS_apply, twoSides_deg]
    simp only [twoSides_adj]
    obtain ⟨a, i, x⟩ := u; obtain ⟨b, j, y⟩ := v
    by_cases h : i = j <;> cases a <;> cases b <;> cases x <;> cases y <;> simp [h, sg] <;> norm_num)
  refine this.trans (le_of_eq ?_)
  rw [Matrix.trace_add]
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [sum_ts, sum_ts, sum_ts]
  simp only [e1, e2, e3, sg]; simp; ring

lemma twoSides_indep (r : ℕ) : (twoSides r).indepNum ≤ r := by
  obtain ⟨I, hI⟩ := (twoSides r).exists_isNIndepSet_indepNum
  rw [← hI.card_eq]
  have := Finset.card_le_card_of_injOn (s := I) (t := (Finset.univ : Finset (Fin r))) (fun p => p.2.1) (fun _ _ => Finset.mem_coe.2 (mem_univ _)) (by
    intro p hp q hq h
    by_contra hne
    refine hI.isIndepSet hp hq hne ?_
    rw [twoSides_adj]
    by_cases h1 : p.1 = q.1
    · right; exact ⟨h, fun h2 => hne (Prod.ext h1 (Prod.ext h h2)), h1⟩
    · left; exact h1)
  simpa using this

/-- **12/7 is best possible for cographs.** -/
theorem cograph_best (ε : ℝ) (hε : 0 < ε) : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    IsCograph G ∧ 0 < (Fintype.card V : ℝ) - G.indepNum ∧ lapEnergy G < (12 / 7 + ε) * ((Fintype.card V : ℝ) - G.indepNum) := by
  obtain ⟨r, hr⟩ := exists_nat_gt (1 + 1 / ε)
  have r1 : (1 : ℝ) < r := lt_of_le_of_lt (by have := one_div_pos.2 hε; linarith) hr
  have rε : 1 < ε * r := by
    have : 1 / ε < r := by linarith
    rwa [div_lt_iff₀ hε, mul_comm] at this
  have r0 : 0 < r := by exact_mod_cast (show (0 : ℝ) < r by linarith)
  haveI : Nonempty (Fin (2 * r)) := ⟨⟨0, by omega⟩⟩
  have n : (Fintype.card ((Bool × Fin r × Bool) ⊕ (Fin 2 × Fin (2 * r))) : ℝ) = 8 * r := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; push_cast; ring
  have a : ((cogEx r).indepNum : ℝ) ≤ r + 2 := by
    have h1 := twoSides_indep r
    have : (cogEx r).indepNum ≤ r + 2 := by
      rw [indepNum_sum, indepNum_copies]
      rw [indepNum_top]; simp only [Fintype.card_fin]; omega
    exact_mod_cast this
  have m : 2 * ((cogEx r).edgeFinset.card : ℝ) / Fintype.card ((Bool × Fin r × Bool) ⊕ (Fin 2 × Fin (2 * r))) = 2 * r := by
    rw [n, two_card_edges_sum, two_card_edges_copies, two_card_edges_top, two_card_edges, Finset.sum_congr rfl fun p _ => twoSides_deg r p]
    have : (0 : ℝ) < r := by linarith
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    push_cast; field_simp; ring
  have LE : lapEnergy (cogEx r) ≤ 12 * r := by
    rw [lapEnergy_eq_tn, m, tn_lapS_sum, tn_lapS_copies, tn_lapS_top (by positivity) (by simp)]
    have := twoSides_tn r
    simp only [Fintype.card_fin]; push_cast; linarith
  refine ⟨_, inferInstance, inferInstance, cogEx r, inferInstance, cogEx_cograph r, by rw [n]; linarith, ?_⟩
  rw [n]
  have : (7 : ℝ) * r - 2 ≤ 8 * r - (cogEx r).indepNum := by linarith
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left this (by linarith))
  nlinarith
end LapEnergy
#print axioms LapEnergy.lapEnergy_ge_of_cograph
#print axioms LapEnergy.cograph_best
