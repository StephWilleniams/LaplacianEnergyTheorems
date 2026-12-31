/- A chordal graph with LE < 2 τ: 500 copies of a path of five cliques of sizes 900, 1140, 13, 1140, 900, and 48139 copies of `K₂₀₀₀`. -/
import Union
import ChordalCert
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

open Matrix Finset

set_option maxRecDepth 100000

namespace LapEnergy

/-- A graph is chordal if it has no induced cycle of length at least 4. (`C ↪g G` are the embeddings of `C` as an induced subgraph.) -/
def IsChordal {V : Type*} (G : SimpleGraph V) : Prop := ∀ n, 4 ≤ n → IsEmpty (SimpleGraph.cycleGraph n ↪g G)

/-- sizes of the five cliques -/
def sz : Fin 5 → ℕ := ![900, 1140, 13, 1140, 900]
/-- cliques of sizes `sz i` in the places of a path on five vertices; consecutive cliques are completely joined -/
def pathOfCliques : SimpleGraph (Σ i : Fin 5, Fin (sz i)) where
  Adj x y := x ≠ y ∧ x.1.val ≤ y.1.val + 1 ∧ y.1.val ≤ x.1.val + 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
instance : DecidableRel pathOfCliques.Adj := fun x y => inferInstanceAs (Decidable (x ≠ y ∧ _ ∧ _))

abbrev VC := (Fin 500 × Σ i : Fin 5, Fin (sz i)) ⊕ (Fin 48139 × Fin 2000)
/-- the graph of the example -/
abbrev graphChordal : SimpleGraph VC := copies (Fin 500) pathOfCliques ⊕g copies (Fin 48139) ⊤

/-! ### chordality -/
/-- If a vertex set has a height function such that two neighbours of `x` of height at least that of `x` are equal or adjacent, then the graph is chordal. -/
lemma chordal_of_height {V : Type*} (G : SimpleGraph V) (h : V → ℕ) (H : ∀ x y z, G.Adj x y → G.Adj x z → h x ≤ h y → h x ≤ h z → y ≠ z → G.Adj y z) :
    IsChordal G := by
  intro n hn
  refine ⟨fun f => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image (univ : Finset (Fin (m + 4))) (fun i => h (f i)) univ_nonempty
  have a1 : (SimpleGraph.cycleGraph (m + 4)).Adj i (i + 1) := by rw [SimpleGraph.cycleGraph_adj]; right; simp
  have a2 : (SimpleGraph.cycleGraph (m + 4)).Adj i (i - 1) := by rw [SimpleGraph.cycleGraph_adj]; left; simp
  have v1 : (1 : Fin (m + 4)).val = 1 := by simp
  have v2 : ((1 : Fin (m + 4)) + 1).val = 2 := by rw [Fin.val_add, v1]; exact Nat.mod_eq_of_lt (by omega)
  have v3 : ((1 : Fin (m + 4)) + 1 + 1).val = 3 := by rw [Fin.val_add, v2, v1]; exact Nat.mod_eq_of_lt (by omega)
  have two : (1 : Fin (m + 4)) + 1 ≠ 0 := by
    intro h; have := congrArg Fin.val h; rw [v2] at this; simp at this
  have ne : i + 1 ≠ i - 1 := by
    intro h; apply two
    have : (i + 1) - (i - 1) = 0 := by rw [h, sub_self]
    rw [← this]; abel
  have := H (f i) (f (i + 1)) (f (i - 1)) (f.map_adj_iff.2 a1) (f.map_adj_iff.2 a2) (hi _ (mem_univ _)) (hi _ (mem_univ _)) (fun h => ne (f.injective h))
  have := f.map_adj_iff.1 this
  rw [SimpleGraph.cycleGraph_adj] at this
  have e1 : (i + 1) - (i - 1) = 1 + 1 := by abel
  have e2 : (i - 1) - (i + 1) = -(1 + 1) := by abel
  rw [e1, e2] at this
  rcases this with h | h
  · have := congrArg Fin.val h; rw [v2, v1] at this; omega
  · have h3 : (1 : Fin (m + 4)) + 1 + 1 = 0 := by rw [← neg_eq_iff_add_eq_zero]; exact h
    have := congrArg Fin.val h3; rw [v3] at this; simp at this

theorem graphChordal_chordal : IsChordal graphChordal := by
  refine chordal_of_height _ (Sum.elim (fun p => p.2.1.val) (fun _ => 0)) ?_
  rintro (⟨i, x⟩ | ⟨i, x⟩) (⟨j, y⟩ | ⟨j, y⟩) (⟨k, z⟩ | ⟨k, z⟩) hxy hxz h1 h2 hyz
  · rw [SimpleGraph.sum_adj_inl] at hxy hxz ⊢
    obtain ⟨e1, -, a1, a2⟩ := hxy
    obtain ⟨e2, -, b1, b2⟩ := hxz
    simp only [Sum.elim_inl] at h1 h2 e1 e2 a1 a2 b1 b2
    subst e1; subst e2
    exact ⟨rfl, fun h => hyz (by simp only at h; rw [h]), by simp only; omega, by simp only; omega⟩
  · exact absurd hxz (by simp)
  · exact absurd hxy (by simp)
  · exact absurd hxy (by simp)
  · exact absurd hxy (by simp)
  · exact absurd hxy (by simp)
  · exact absurd hxz (by simp)
  · rw [SimpleGraph.sum_adj_inr] at hxy hxz ⊢
    obtain ⟨e1, -⟩ := hxy
    obtain ⟨e2, -⟩ := hxz
    simp only at e1 e2
    subst e1; subst e2
    exact ⟨rfl, fun h => hyz (by simp only at h; rw [h])⟩

/-! ### degrees -/
/-- `degree + 1` -/
def dg1 : Fin 5 → ℕ := ![2040, 2053, 2293, 2053, 2040]
def Tm (i j : Fin 5) : ℤ := if i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1 then 1 else 0

lemma path_degree (x : Σ i : Fin 5, Fin (sz i)) : (pathOfCliques.degree x : ℝ) = dg1 x.1 - 1 := by
  rw [LS.deg_eq]
  have h : ∀ y, (if pathOfCliques.Adj x y then (1 : ℝ) else 0) = (Tm x.1 y.1 : ℝ) - if y = x then 1 else 0 := by
    intro y
    have e : pathOfCliques.Adj x y ↔ x ≠ y ∧ x.1.val ≤ y.1.val + 1 ∧ y.1.val ≤ x.1.val + 1 := Iff.rfl
    simp only [e, Tm]
    by_cases h : y = x
    · subst h; simp
    · have h' : x ≠ y := Ne.symm h
      by_cases h2 : x.1.val ≤ y.1.val + 1 ∧ y.1.val ≤ x.1.val + 1 <;> simp [h, h', h2]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', mem_univ, if_true]
  congr 1
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : ∀ i : Fin 5, ∑ j, (sz j : ℤ) * Tm i j = dg1 i := by decide +kernel
  exact_mod_cast this x.1

/-! ### independence number -/
lemma path_alpha : pathOfCliques.indepNum = 3 := by
  apply le_antisymm
  · have := indepNum_le_of_cliqueCover pathOfCliques (fun x => (![0, 0, 1, 1, 2] : Fin 5 → Fin 3) x.1) (by
      intro x y hne h
      have key : ∀ i j : Fin 5, (![0, 0, 1, 1, 2] : Fin 5 → Fin 3) i = (![0, 0, 1, 1, 2] : Fin 5 → Fin 3) j → i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1 := by decide
      exact ⟨hne, key _ _ h⟩)
    exact this
  · have h : pathOfCliques.IsIndepSet (({⟨0, ⟨0, by decide⟩⟩, ⟨2, ⟨0, by decide⟩⟩, ⟨4, ⟨0, by decide⟩⟩} : Finset (Σ i : Fin 5, Fin (sz i))) : Set _) := by
      intro x hx y hy hne hadj
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      have h1 := hadj.2.1
      have h2 := hadj.2.2
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> first
        | exact hne rfl
        | (revert h1 h2; decide)
    have := h.card_le_indepNum
    rwa [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_singleton] at this

/-! ### the energy of one copy -/
open Certs in
lemma path_tn : tn (lapS pathOfCliques 2000) ≤ 2005415115 / 10000 := by
  have pB : ∀ (D : ℤ) (_ : 0 < D) (e : Fin 5 → ℤ) (_ : ∀ i, 0 ≤ e i) (c : Fin 5 → Fin 5 → ℤ),
      (Matrix.of fun u v => ∑ i, ((e i : ℝ) / D) * c i u * c i v : Matrix (Fin 5) (Fin 5) ℝ).PosSemidef := fun D hD e he c =>
    posSemidef_gram (V := Fin 5) (fun i => (e i : ℝ) / D) (fun i => div_nonneg (by exact_mod_cast he i) (by exact_mod_cast hD.le)) (fun i u => (c i u : ℝ))
  have q : ∀ (D : ℤ) (e : Fin 5 → ℤ) (c : Fin 5 → Fin 5 → ℤ) u v, ∑ i, ((e i : ℝ) / D) * c i u * c i v = ((∑ i, e i * c i u * c i v : ℤ) : ℝ) / D := by
    intro D e c u v
    push_cast; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  have s0 : ∀ i, (0 : ℝ) < sz i := fun i => by exact_mod_cast (by decide : ∀ i, 0 < sz i) i
  have e0 : ∀ i, (0 : ℝ) ≤ (dg1 i : ℝ) - 2000 := fun i => by
    have := (by decide : ∀ i, 2000 ≤ dg1 i) i
    have : (2000 : ℝ) ≤ dg1 i := by exact_mod_cast this
    linarith
  -- the part orthogonal to the functions that are constant on the cliques
  let C : Matrix (Σ i : Fin 5, Fin (sz i)) (Σ i : Fin 5, Fin (sz i)) ℝ := Matrix.of fun x y =>
    (if x = y then (dg1 x.1 : ℝ) - 2000 else 0) - if x.1 = y.1 then ((dg1 x.1 : ℝ) - 2000) / sz x.1 else 0
  have hC : C.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z => ?_
    · ext x y; simp only [C, conjTranspose_apply, Matrix.of_apply, star_trivial]
      by_cases h : x = y
      · subst h; rfl
      · by_cases h2 : x.1 = y.1
        · simp [h, Ne.symm h, h2]
        · simp [h, Ne.symm h, h2, Ne.symm h2]
    · have e : star z ⬝ᵥ (C *ᵥ z) = ∑ i, ((dg1 i : ℝ) - 2000) * (∑ a, z ⟨i, a⟩ ^ 2 - (∑ a, z ⟨i, a⟩) ^ 2 / sz i) := by
        simp only [star_trivial, dotProduct, mulVec]
        have : ∀ x, ∑ y, C x y * z y = ((dg1 x.1 : ℝ) - 2000) * z x - ((dg1 x.1 : ℝ) - 2000) / sz x.1 * ∑ a, z ⟨x.1, a⟩ := by
          intro x
          simp only [C, Matrix.of_apply, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, mem_univ, if_true]
          congr 1
          rw [Fintype.sum_sigma, Finset.sum_eq_single x.1]
          · simp [Finset.mul_sum]
          · intro j _ hj; exact Finset.sum_eq_zero fun a _ => by simp [Ne.symm hj]
          · intro h; exact absurd (mem_univ _) h
        simp only [this]
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [mul_sub, Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
        · have : ∀ a : Fin (sz i), z ⟨i, a⟩ * (((dg1 i : ℝ) - 2000) / sz i * ∑ b, z ⟨i, b⟩) = (((dg1 i : ℝ) - 2000) / sz i * ∑ b, z ⟨i, b⟩) * z ⟨i, a⟩ := fun a => mul_comm _ _
          simp only [this]
          rw [← Finset.mul_sum]; ring
      rw [e]
      refine Finset.sum_nonneg fun i _ => mul_nonneg (e0 i) ?_
      rw [sub_nonneg, div_le_iff₀ (s0 i), mul_comm]
      have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin (sz i)))) (f := fun a => z ⟨i, a⟩)
      simpa using this
  have hR := hC.add ((pB chD (by decide +kernel) chd (by decide +kernel) chb).submatrix (Sigma.fst : (Σ i : Fin 5, Fin (sz i)) → Fin 5))
  have hR' := (pB ch'D (by decide +kernel) ch'd (by decide +kernel) ch'b).submatrix (Sigma.fst : (Σ i : Fin 5, Fin (sz i)) → Fin 5)
  -- the 5 × 5 identity
  have key : ∀ i j : Fin 5, ((∑ k, chd k * chb k i * chb k j : ℤ) : ℝ) / chD - ((∑ k, ch'd k * ch'b k i * ch'b k j : ℤ) : ℝ) / ch'D
      = (if i = j then ((dg1 i : ℝ) - 2000) / sz i else 0) - Tm i j := by
    intro i j
    have h : ∀ i j : Fin 5, sz i * (ch'D * (∑ k, chd k * chb k i * chb k j) - chD * ∑ k, ch'd k * ch'b k i * ch'b k j)
        = chD * ch'D * ((if i = j then (dg1 i : ℤ) - 2000 else 0) - sz i * Tm i j) := by decide +kernel
    have h1 := congrArg (Int.cast (R := ℝ)) (h i j)
    rw [Int.cast_mul, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_sub, Int.cast_mul] at h1
    have D0 : (0 : ℝ) < chD := by exact_mod_cast (by decide +kernel : (0 : ℤ) < chD)
    have D0' : (0 : ℝ) < ch'D := by exact_mod_cast (by decide +kernel : (0 : ℤ) < ch'D)
    generalize ((∑ k, chd k * chb k i * chb k j : ℤ) : ℝ) = x at *
    generalize ((∑ k, ch'd k * ch'b k i * ch'b k j : ℤ) : ℝ) = y at *
    have si := s0 i
    have e1 : x / chD - y / ch'D = (sz i * (ch'D * x - chD * y)) / (sz i * (chD * ch'D)) := by field_simp
    rw [e1]
    push_cast at h1
    rw [h1, div_eq_iff (by positivity)]
    split_ifs <;> field_simp <;> ring
  refine (tn_le hR hR' ?_).trans ?_
  · ext x y
    rw [Matrix.sub_apply, Matrix.add_apply, Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.of_apply, Matrix.of_apply, q, q, add_sub_assoc, key, lapS_apply,
      path_degree]
    have e : pathOfCliques.Adj x y ↔ x ≠ y ∧ x.1.val ≤ y.1.val + 1 ∧ y.1.val ≤ x.1.val + 1 := Iff.rfl
    simp only [C, Matrix.of_apply, Tm, e]
    by_cases h : x = y
    · subst h; simp; ring
    · by_cases h2 : x.1.val ≤ y.1.val + 1 ∧ y.1.val ≤ x.1.val + 1 <;> simp [h, h2] <;> ring
  · rw [Matrix.trace_add]
    have t : ∀ (D : ℤ) (e : Fin 5 → ℤ) (c : Fin 5 → Fin 5 → ℤ),
        ((Matrix.of fun u v => ∑ i, ((e i : ℝ) / D) * c i u * c i v : Matrix (Fin 5) (Fin 5) ℝ).submatrix (Sigma.fst : (Σ i : Fin 5, Fin (sz i)) → Fin 5) Sigma.fst).trace
          = ((∑ j, sz j * ∑ i, e i * c i j * c i j : ℤ) : ℝ) / D := by
      intro D e c
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply, Matrix.of_apply, q]
      rw [Fintype.sum_sigma]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
    have tC : C.trace = 196170 := by
      simp only [Matrix.trace, Matrix.diag_apply, C, Matrix.of_apply, if_true]
      rw [Fintype.sum_sigma]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : ∀ i : Fin 5, (sz i : ℝ) * ((dg1 i : ℝ) - 2000 - ((dg1 i : ℝ) - 2000) / sz i) = ((sz i : ℤ) - 1) * ((dg1 i : ℤ) - 2000) := fun i => by
        have := (s0 i).ne'
        field_simp; push_cast; ring
      simp only [this]
      have h : ∑ i : Fin 5, ((sz i : ℤ) - 1) * ((dg1 i : ℤ) - 2000) = 196170 := by decide +kernel
      exact_mod_cast h
    rw [t, t, tC]
    have D0 : (0 : ℝ) < chD := by exact_mod_cast (by decide +kernel : (0 : ℤ) < chD)
    have D0' : (0 : ℝ) < ch'D := by exact_mod_cast (by decide +kernel : (0 : ℤ) < ch'D)
    have h : 10000 * (ch'D * (∑ j, sz j * ∑ i, chd i * chb i j * chb i j) + chD * ∑ j, sz j * ∑ i, ch'd i * ch'b i j * ch'b i j)
        ≤ (2005415115 - 10000 * (196170)) * (chD * ch'D) := by decide +kernel
    have h1 := (Int.cast_le (R := ℝ)).2 h
    rw [Int.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_mul] at h1
    generalize ((∑ j, sz j * ∑ i, chd i * chb i j * chb i j : ℤ) : ℝ) = x at *
    generalize ((∑ j, sz j * ∑ i, ch'd i * ch'b i j * ch'b i j : ℤ) : ℝ) = y at *
    have e : 196170 + x / chD + y / ch'D = 196170 + (ch'D * x + chD * y) / (chD * ch'D) := by field_simp; ring
    rw [e]
    have : (ch'D * x + chD * y) / (chD * ch'D : ℝ) ≤ (2005415115 - 10000 * (196170)) / 10000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      push_cast at h1; linarith
    linarith

/-- **The chordal example.** The graph is chordal, has average degree 2000 and `τ = 98274861`, and `LE < 2 τ - 966`. -/
theorem chordal_example : IsChordal graphChordal ∧ 2 * (graphChordal.edgeFinset.card : ℝ) / Fintype.card VC = 2000 ∧
    (Fintype.card VC : ℝ) - graphChordal.indepNum = 98274861 ∧ lapEnergy graphChordal < 2 * ((Fintype.card VC : ℝ) - graphChordal.indepNum) - 966 := by
  have cs : Fintype.card (Σ i : Fin 5, Fin (sz i)) = 4093 := by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; decide
  have n : (Fintype.card VC : ℝ) = 98324500 := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, cs]; simp only [Fintype.card_fin]; norm_num
  have a : graphChordal.indepNum = 49639 := by
    rw [indepNum_sum, indepNum_copies, indepNum_copies, path_alpha, indepNum_top]; simp only [Fintype.card_fin]
  have m : 2 * (graphChordal.edgeFinset.card : ℝ) = 2000 * 98324500 := by
    rw [two_card_edges_sum, two_card_edges_copies, two_card_edges_copies, two_card_edges_top, two_card_edges]
    simp only [path_degree]
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h : ∑ i : Fin 5, (sz i : ℤ) * ((dg1 i : ℤ) - 1) = 8378556 := by decide +kernel
    have h' : ∑ i : Fin 5, (sz i : ℝ) * ((dg1 i : ℝ) - 1) = 8378556 := by exact_mod_cast h
    rw [h']; norm_num
  have mean : 2 * (graphChordal.edgeFinset.card : ℝ) / Fintype.card VC = 2000 := by rw [m, n]; norm_num
  have t : (Fintype.card VC : ℝ) - graphChordal.indepNum = 98274861 := by rw [n, a]; norm_num
  refine ⟨graphChordal_chordal, mean, t, ?_⟩
  rw [t, lapEnergy_eq_tn, mean, tn_lapS_sum, tn_lapS_copies, tn_lapS_copies, tn_lapS_top (by norm_num) (by simp)]
  have := path_tn
  simp only [Fintype.card_fin]
  push_cast; linarith
end LapEnergy
#print axioms LapEnergy.chordal_example
