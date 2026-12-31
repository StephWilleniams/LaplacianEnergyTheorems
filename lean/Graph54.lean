/-
A graph with 54 vertices and `LE(G) = (8/5) τ(G)`: the collinearity graph of the generalised quadrangle
GQ(2,4) (the 27 lines on a smooth cubic surface, joined when they meet) together with three `K₉`.
-/
import EnergyTools

open Matrix Finset

namespace LapEnergy

/-- The 27 lines on a cubic surface: `a i`, `b i` (`i < 6`) and `c i j` (`i < j < 6`). -/
inductive Line where
  | a (i : Fin 6) | b (i : Fin 6) | c (i j : Fin 6) (h : i < j)
deriving DecidableEq, Fintype

/-- When two lines meet: `a i` meets `b j` for `i ≠ j`; `a i` and `b i` meet `c i j` and `c j i`;
`c i j` meets `c k l` when `{i,j}` and `{k,l}` are disjoint. -/
def Line.meets : Line → Line → Prop
  | .a i, .b j => i ≠ j
  | .a i, .c j k _ => i = j ∨ i = k
  | .b i, .c j k _ => i = j ∨ i = k
  | .c i j _, .c k l _ => i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l
  | _, _ => False

instance : DecidableRel Line.meets := fun x y => by
  cases x <;> cases y <;> unfold Line.meets <;> infer_instance

/-- The graph of the 27 lines (`fromRel` symmetrises the relation). It is the collinearity graph of GQ(2,4). -/
def gq24 : SimpleGraph Line := SimpleGraph.fromRel Line.meets

instance : DecidableRel gq24.Adj := fun u v => by
  unfold gq24; rw [SimpleGraph.fromRel_adj]; infer_instance

abbrev V54 := Line ⊕ (Fin 3 × Fin 9)

/-- `gq24` and three disjoint copies of `K₉`: `(i,x)` and `(j,y)` are adjacent if `i = j` and `x ≠ y`. -/
def graph54 : SimpleGraph V54 where
  Adj
    | .inl x, .inl y => gq24.Adj x y
    | .inr p, .inr q => p.1 = q.1 ∧ p.2 ≠ q.2
    | _, _ => False
  symm := ⟨by rintro (x | p) (y | q) h
              · exact gq24.adj_symm h
              · exact h
              · exact h
              · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by rintro (x | p) h
                  · exact gq24.irrefl h
                  · exact h.2 rfl⟩

instance : DecidableRel graph54.Adj := fun u v => by
  rcases u with x | p <;> rcases v with y | q <;> unfold graph54 <;> dsimp only <;> infer_instance

namespace G54

lemma card_line : Fintype.card Line = 27 := by decide +kernel

/-- `L - 9` as an integer matrix, and its square. -/
def X (u v : V54) : ℤ := (if u = v then (graph54.degree u : ℤ) - 9 else 0) - if graph54.Adj u v then 1 else 0
def Y : V54 → V54 → ℤ
  | .inl x, .inl y => if x = y then 11 else if gq24.Adj x y then -1 else 5
  | .inr p, .inr q => if p.1 = q.1 then 9 else 0
  | _, _ => 0
/-- `X` written out. -/
def X' : V54 → V54 → ℤ
  | .inl x, .inl y => if x = y then 1 else if gq24.Adj x y then -1 else 0
  | .inr p, .inr q => if p.1 = q.1 then -1 else 0
  | _, _ => 0
lemma X_eq : ∀ u v, X u v = X' u v := by decide +kernel
lemma sq1 : ∀ u v, ∑ w, X' u w * X' w v = Y u v := by decide +kernel
lemma cube1 : ∀ u v, ∑ w, Y u w * X' w v = 54 * X' u v - 3 * Y u v := by decide +kernel

lemma edges : graph54.edgeFinset.card = 243 := by
  have h := graph54.sum_degrees_eq_twice_card_edges
  have h2 : ∑ u, graph54.degree u = 486 := by decide +kernel
  omega

/-- All lines as an explicit list. -/
def lines : List Line :=
  (List.finRange 6).map .a ++ (List.finRange 6).map .b ++
    (List.finRange 6).flatMap fun i => (List.finRange 6).filterMap fun j => if h : i < j then some (.c i j h) else none

lemma alpha_gq (I : Finset Line) (hI : gq24.IsIndepSet (I : Set Line)) : I.card ≤ 6 :=
  noBig_sound gq24 (fun x y => decide (gq24.Adj x y)) (fun _ _ h => by simpa using h) 27 6 lines
    (by decide +kernel) I hI fun x _ => (by decide +kernel : ∀ x, x ∈ lines) x

lemma indep : graph54.indepNum = 9 := by
  apply le_antisymm
  · obtain ⟨I, hI⟩ := graph54.exists_isNIndepSet_indepNum
    rw [← hI.card_eq, ← Finset.card_toLeft_add_card_toRight]
    have h1 : I.toLeft.card ≤ 6 := alpha_gq _ fun a ha b hb hab h =>
      hI.isIndepSet (Finset.mem_toLeft.1 ha) (Finset.mem_toLeft.1 hb) (by simpa using hab) h
    have h2 : I.toRight.card ≤ 3 := by
      have := Finset.card_le_card_of_injOn (s := I.toRight) (t := (univ : Finset (Fin 3))) Prod.fst
        (by simp) (fun a ha b hb hab => by
          by_contra hne
          exact hI.isIndepSet (Finset.mem_toRight.1 ha) (Finset.mem_toRight.1 hb) (by simpa using hne)
            ⟨hab, fun h => hne (Prod.ext hab h)⟩)
      simpa using this
    omega
  · have h : graph54.IsIndepSet
        (((univ.image fun i : Fin 6 => (Sum.inl (Line.a i) : V54)) ∪
          univ.image fun i : Fin 3 => (Sum.inr (i, 0) : V54) : Finset V54) : Set V54) := by
      have : ∀ u ∈ ((univ.image fun i : Fin 6 => (Sum.inl (Line.a i) : V54)) ∪
          univ.image fun i : Fin 3 => (Sum.inr (i, 0) : V54)),
          ∀ v ∈ ((univ.image fun i : Fin 6 => (Sum.inl (Line.a i) : V54)) ∪
          univ.image fun i : Fin 3 => (Sum.inr (i, 0) : V54)), ¬ graph54.Adj u v := by decide +kernel
      exact fun u hu v hv _ => this u hu v hv
    refine le_trans (le_of_eq ?_) h.card_le_indepNum
    decide +kernel

end G54

open G54

/-- `LE(G) = 72` for `graph54`. -/
lemma graph54_energy : lapEnergy graph54 = 72 := by
  have hn : Fintype.card V54 = 54 := by simp [card_line]
  have hc : 2 * (graph54.edgeFinset.card : ℝ) / Fintype.card V54 = 9 := by
    rw [edges, hn]; norm_num
  rw [lapEnergy, hc]
  set H := graph54.lapMatrix ℝ with hHd
  have hH : H.IsHermitian := graph54.isHermitian_lapMatrix ℝ
  -- the shifted matrix and its polynomial identity
  set Z : Matrix V54 V54 ℝ := H - (9 : ℝ) • 1 with hZ
  have hZe : ∀ u v, Z u v = (X' u v : ℝ) := by
    intro u v
    rw [← X_eq]
    simp only [hZ, hHd, X, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  have hZ2 : ∀ u v, (Z * Z) u v = (Y u v : ℝ) := by
    intro u v
    rw [Matrix.mul_apply, ← sq1]; push_cast
    exact Finset.sum_congr rfl fun w _ => by rw [hZe, hZe]
  have hZ3 : Z * Z * Z = (54 : ℝ) • Z - (3 : ℝ) • (Z * Z) := by
    ext u v
    rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, hZ2, hZe]
    have := cube1 u v
    simp only [hZ2, hZe, smul_eq_mul]
    exact_mod_cast this
  -- hence every shifted eigenvalue is -9, 0 or 6
  have key : ∀ i, |hH.eigenvalues i - 9| = 2 / 15 * (hH.eigenvalues i - 9) ^ 2 + 1 / 5 * (hH.eigenvalues i - 9) := by
    intro i
    set v : V54 → ℝ := (hH.eigenvectorBasis i).ofLp with hv
    set x := hH.eigenvalues i - 9 with hx
    have hv0 : v ≠ 0 := by
      intro h
      exact hH.eigenvectorBasis.orthonormal.ne_zero i (by ext u; exact congrFun h u)
    have h1 : Z *ᵥ v = x • v := by
      rw [hZ, Matrix.sub_mulVec, hv, hH.mulVec_eigenvectorBasis, Matrix.smul_mulVec, Matrix.one_mulVec, hx, sub_smul]
    have h3 := congrArg (· *ᵥ v) hZ3
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul,
      smul_smul] at h3
    obtain ⟨u, hu⟩ := Function.ne_iff.1 hv0
    have h4 := congrFun h3 u
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h4 hu
    have h5 : x * (x + 9) * (x - 6) = 0 := by
      have : (x * (x + 9) * (x - 6)) * v u = 0 := by linear_combination h4
      exact (mul_eq_zero.1 this).resolve_right hu
    rcases mul_eq_zero.1 h5 with h | h
    · rcases mul_eq_zero.1 h with h | h
      · rw [h]; norm_num
      · rw [show x = -9 by linarith]; norm_num
    · rw [show x = 6 by linarith]; norm_num
  rw [Finset.sum_congr rfl fun i _ => key i]
  have s1 : ∑ i, hH.eigenvalues i = 486 := by
    rw [sum_eigenvalues hH]
    have : H.trace = ∑ u, (X' u u : ℝ) + 486 := by
      have e : ∀ u, H u u = (X' u u : ℝ) + 9 := fun u => by
        rw [← hZe]; simp [hZ]
      simp only [Matrix.trace, Matrix.diag_apply, e, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, hn]
      norm_num
    rw [this]
    have h0 : ∑ u, X' u u = 0 := by decide +kernel
    have : ∑ u, (X' u u : ℝ) = 0 := by exact_mod_cast h0
    rw [this]; norm_num
  have s2 : ∑ i, hH.eigenvalues i ^ 2 = 540 + 18 * 486 - 81 * 54 := by
    rw [sum_sq_eigenvalues hH]
    have e : H * H = Z * Z + (18 : ℝ) • H - (81 : ℝ) • 1 := by
      have : H = Z + (9 : ℝ) • 1 := by rw [hZ]; abel
      rw [this]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_add, smul_smul]
      ext u v; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have h0 : ∑ u, Y u u = 540 := by decide +kernel
    have h1 : ∑ u, (Y u u : ℝ) = 540 := by exact_mod_cast h0
    rw [e, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
      hn, ← sum_eigenvalues hH, s1]
    simp only [Matrix.trace, Matrix.diag_apply, hZ2, h1, smul_eq_mul]
    norm_num
  have e : ∀ i, 2 / 15 * (hH.eigenvalues i - 9) ^ 2 + 1 / 5 * (hH.eigenvalues i - 9)
      = 2 / 15 * hH.eigenvalues i ^ 2 - 11 / 5 * hH.eigenvalues i + 9 := fun i => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, s1, s2,
    Finset.sum_const, Finset.card_univ, hn]
  norm_num

/-- **The constant 8/5 is attained.** `graph54` (54 vertices: the graph of the 27 lines and three `K₉`) has
`LE(G) = (8/5) (n - α(G)) = (8/5) τ(G)`; here `n - α = 54 - 9 = 45` and `LE = 72`. So no constant larger than
`8/5` is possible in `LE(G) ≥ c τ(G)` for all graphs. -/
theorem graph54_eight_fifths :
    lapEnergy graph54 = 8 / 5 * ((Fintype.card V54 : ℝ) - graph54.indepNum) := by
  have hn : Fintype.card V54 = 54 := by simp [card_line]
  rw [graph54_energy, indep, hn]; norm_num

end LapEnergy

#print axioms LapEnergy.graph54_eight_fifths
