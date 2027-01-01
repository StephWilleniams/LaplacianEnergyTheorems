/-
Second audit round (Fable), 1 January 2027.

Independent restatements of the theorems in Equality, KumarPragada, FracCover, SparseGraphs, Regular, UnionsRegular, Examples1, Examples2,
VertexBonus, VertexCover, Chordal, Hermitian, Connected1064, MaxDegree, FewCycles, FewCyclesSharp, ClassesA, ClassesC, Multipartite,
SparseConn and TriangleFree.

Everything in the namespace `Audit2` is written with my own definitions (vertex cover number as a minimum over covers, graph classes by
forbidden configurations on named vertices, fractional covers without the bound `x ≤ 1`, and so on).  Lean derives my versions from the
project's theorems, so a project definition that said something else than mine would make this file fail.
The namespace `Sanity2` contains test cases for the project's definitions.

It can be added to `roots` and `globs` in the lakefile as it is. It can also be appended to `lean/StatementCheck.lean` (the two files share
no names; move the imports to the top), but only once `Sharp.lean` and `Union.lean` no longer both declare `LapEnergy.indepNum_top`: at commit
73a406e a file cannot import both.
-/
import Mathlib
import Equality
import KumarPragada
import FracCover
import SparseGraphs
import Regular
import UnionsRegular
import Examples1
import Examples2
import VertexBonus
import VertexCover
import Chordal
import Hermitian
import Connected1064
import MaxDegree
import FewCycles
import FewCyclesSharp
import ClassesA
import ClassesC
import Multipartite
import SparseConn
import TriangleFree

universe uA
open Matrix Finset

/-! ## 1. My definitions -/
namespace Audit2

section quantities
variable {V : Type uA} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]

/-- average degree `2m/n` -/
noncomputable def meanDeg : ℝ := 2 * ((G.edgeFinset.card : ℕ) : ℝ) / ((Fintype.card V : ℕ) : ℝ)

/-- `C` is a vertex cover: every edge has an end in `C` -/
def Covers (C : Finset V) : Prop := ∀ a b, G.Adj a b → a ∈ C ∨ b ∈ C

/-- **the vertex cover number**, as the least size of a vertex cover (a natural number) -/
noncomputable def tauN : ℕ := sInf {k : ℕ | ∃ C : Finset V, Covers G C ∧ C.card = k}

/-- trace norm of a real symmetric matrix: the sum of the absolute values of the eigenvalues -/
noncomputable def tn (X : _root_.Matrix V V ℝ) (h : X.IsHermitian) : ℝ := ∑ i, |h.eigenvalues i|
/-- trace norm of a complex Hermitian matrix -/
noncomputable def tnC (X : _root_.Matrix V V ℂ) (h : X.IsHermitian) : ℝ := ∑ i, |h.eigenvalues i|

omit [Fintype V] [DecidableEq V] in
theorem Aherm : (G.adjMatrix ℝ).IsHermitian := G.isHermitian_adjMatrix ℝ
theorem Qherm : (G.degMatrix ℝ + G.adjMatrix ℝ).IsHermitian := (G.isHermitian_degMatrix ℝ).add (G.isHermitian_adjMatrix ℝ)

/-- Laplacian energy, signless Laplacian energy, and the ordinary energy -/
noncomputable def lapE : ℝ := ∑ i, |(G.isHermitian_lapMatrix ℝ).eigenvalues i - meanDeg G|
noncomputable def sigE : ℝ := ∑ i, |(Qherm G).eigenvalues i - meanDeg G|
noncomputable def adjE : ℝ := ∑ i, |(Aherm G).eigenvalues i|

example : LapEnergy.lapEnergy G = lapE G := rfl
example : LapEnergy.signlessEnergy G = sigE G := rfl
example : G.lapMatrix ℝ = G.degMatrix ℝ - G.adjMatrix ℝ := rfl

omit [DecidableRel G.Adj] in
/-- the project's `|V| - α(G)` is my vertex cover number -/
theorem tau_eq : (Fintype.card V : ℝ) - (G.indepNum : ℝ) = (tauN G : ℝ) := by
  have h := LapEnergy.card_sub_indepNum_isLeast G
  have e : tauN G = Fintype.card V - G.indepNum := h.csInf_eq
  have le : G.indepNum ≤ Fintype.card V := by
    obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    rw [← hs.card_eq]; exact Finset.card_le_univ s
  rw [e, Nat.cast_sub le]

/-- `G` has an edge -/
def HasEdge : Prop := ∃ u v, G.Adj u v
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem ne_bot_of_hasEdge (h : HasEdge G) : G ≠ ⊥ := by
  rintro rfl; obtain ⟨u, v, huv⟩ := h; exact huv
end quantities

/-! ### Graph classes, by forbidden configurations -/
section classes
variable {W : Type*} (H : _root_.SimpleGraph W)

/-- split: a partition into a clique `K` and an independent set `I` -/
def Split : Prop := ∃ K I : Set W, (∀ v, v ∈ K ∨ v ∈ I) ∧ (∀ v, ¬ (v ∈ K ∧ v ∈ I)) ∧
  (∀ a ∈ K, ∀ b ∈ K, a ≠ b → H.Adj a b) ∧ (∀ a ∈ I, ∀ b ∈ I, ¬ H.Adj a b)

/-- an induced path `a - b - c - d` on four different vertices -/
def InducedP4 (a b c d : W) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ H.Adj a b ∧ H.Adj b c ∧ H.Adj c d ∧ ¬ H.Adj a c ∧ ¬ H.Adj b d ∧ ¬ H.Adj a d
/-- an induced cycle `a - b - c - d - a` on four different vertices -/
def InducedC4 (a b c d : W) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ H.Adj a b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d a ∧ ¬ H.Adj a c ∧ ¬ H.Adj b d

/-- cograph: no induced path on four vertices -/
def Cograph : Prop := ¬ ∃ a b c d, InducedP4 H a b c d
/-- trivially perfect: no induced path on four vertices and no induced 4-cycle -/
def TrivPerfect : Prop := (¬ ∃ a b c d, InducedP4 H a b c d) ∧ ¬ ∃ a b c d, InducedC4 H a b c d

/-- `f 0, f 1, …, f (n-1)` is an induced cycle: different vertices, adjacent exactly when consecutive, where `n - 1` and `0` are consecutive -/
def InducedCycle (n : ℕ) (f : Fin n → W) : Prop :=
  Function.Injective f ∧ ∀ i j : Fin n, H.Adj (f i) (f j) ↔
    (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i.val = 0 ∧ j.val + 1 = n) ∨ (j.val = 0 ∧ i.val + 1 = n))
/-- chordal: no induced cycle with four or more vertices -/
def Chordal : Prop := ¬ ∃ n, 4 ≤ n ∧ ∃ f : Fin n → W, InducedCycle H n f

/-- complete multipartite: "equal or not adjacent" is an equivalence relation (its classes are the parts) -/
def CompleteMultipartite : Prop := ∀ a b c, ¬ H.Adj a b → ¬ H.Adj b c → ¬ H.Adj a c

/-- triangle-free -/
def TriangleFree : Prop := ¬ ∃ a b c, H.Adj a b ∧ H.Adj b c ∧ H.Adj a c

/-- at most one cycle in each component: two cycles that can be reached from each other are the same subgraph -/
def AtMostOneCycle : Prop :=
  ∀ (a b : W) (p : H.Walk a a) (q : H.Walk b b), p.IsCycle → q.IsCycle → H.Reachable a b → p.toSubgraph = q.toSubgraph

/-- `f 0, …, f 4` is a component of `G` that is a 5-cycle: an induced 5-cycle whose vertices have no other neighbours -/
def C5Component (f : Fin 5 → W) : Prop := InducedCycle H 5 f ∧ ∀ i w, H.Adj (f i) w → ∃ j, w = f j
end classes

/-! ### The project's definitions agree with mine -/
section agree
variable {W : Type*} {H : _root_.SimpleGraph W}

theorem split_iff : LapEnergy.IsSplitGraph H ↔ Split H := by
  constructor
  · rintro ⟨K, hK, hI⟩
    refine ⟨K, Kᶜ, fun v => Classical.em _, fun v h => h.2 h.1, fun a ha b hb hab => hK ha hb hab, fun a ha b hb hadj => hI ha hb hadj.ne hadj⟩
  · rintro ⟨K, I, hcov, hdis, hK, hI⟩
    refine ⟨K, fun a ha b hb hab => hK a ha b hb hab, fun a ha b hb _ => hI a ((hcov a).resolve_left ha) b ((hcov b).resolve_left hb)⟩

theorem path4_adj (i j : Fin 4) : (SimpleGraph.pathGraph 4).Adj i j ↔ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := SimpleGraph.pathGraph_adj

theorem cograph_iff : LapEnergy.IsCograph H ↔ Cograph H := by
  constructor
  · rintro h ⟨a, b, c, d, -, nac, -, -, nbd, -, h1, h2, h3, hac, hbd, had⟩
    exact had (h.no_P4 h1 h2 h3 nac nbd hac hbd)
  · intro h
    refine ⟨fun f => h ⟨f 0, f 1, f 2, f 3, ?_⟩⟩
    have adj : ∀ i j : Fin 4, H.Adj (f i) (f j) ↔ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := fun i j => by rw [f.map_adj_iff, path4_adj]
    have ne : ∀ i j : Fin 4, i ≠ j → f i ≠ f j := fun i j hij hf => hij (f.injective hf)
    refine ⟨ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide),
      (adj _ _).2 (by decide), (adj _ _).2 (by decide), (adj _ _).2 (by decide), fun h => ?_, fun h => ?_, fun h => ?_⟩
    · exact absurd ((adj _ _).1 h) (by decide)
    · exact absurd ((adj _ _).1 h) (by decide)
    · exact absurd ((adj _ _).1 h) (by decide)

/-- adjacency in Mathlib's `cycleGraph n`, for `n ≥ 2`, in terms of the numbers of the vertices -/
theorem cycle_adj {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) : (SimpleGraph.cycleGraph n).Adj i j ↔
    (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i.val = 0 ∧ j.val + 1 = n) ∨ (j.val = 0 ∧ i.val + 1 = n)) := by
  rw [SimpleGraph.cycleGraph_adj']
  have key : ∀ a b : Fin n, (a - b).val = 1 ↔ (b.val + 1 = a.val ∨ (a.val = 0 ∧ b.val + 1 = n)) := by
    intro a b
    have ha := a.isLt; have hb := b.isLt
    rcases le_or_gt b a with h | h
    · have e : (a - b).val = a.val - b.val := Fin.sub_val_of_le h
      have h' : b.val ≤ a.val := h
      rw [e]; omega
    · have e : (a - b).val = n + a.val - b.val := Fin.coe_sub_iff_lt.2 h
      have h' : a.val < b.val := h
      rw [e]; omega
  rw [key, key]; tauto

theorem trivPerfect_iff : LapEnergy.IsTriviallyPerfect H ↔ TrivPerfect H := by
  constructor
  · rintro h
    refine ⟨cograph_iff.1 h.1, ?_⟩
    rintro ⟨a, b, c, d, -, nac, -, -, nbd, -, h1, h2, h3, -, hac, hbd⟩
    exact h.no_path h1 h2 h3 nac nbd hac hbd
  · rintro ⟨h1, h2⟩
    refine ⟨cograph_iff.2 h1, ⟨fun f => h2 ⟨f 0, f 1, f 2, f 3, ?_⟩⟩⟩
    have adj : ∀ i j : Fin 4, H.Adj (f i) (f j) ↔ _ := fun i j => by rw [f.map_adj_iff, cycle_adj (by norm_num)]
    have ne : ∀ i j : Fin 4, i ≠ j → f i ≠ f j := fun i j hij hf => hij (f.injective hf)
    refine ⟨ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide),
      (adj _ _).2 (by decide), (adj _ _).2 (by decide), (adj _ _).2 (by decide), (adj _ _).2 (by decide), fun h => ?_, fun h => ?_⟩
    · exact absurd ((adj _ _).1 h) (by decide)
    · exact absurd ((adj _ _).1 h) (by decide)

theorem chordal_iff : LapEnergy.IsChordal H ↔ Chordal H := by
  constructor
  · rintro h ⟨n, hn, f, hinj, hadj⟩
    exact (h n hn).false ⟨⟨f, hinj⟩, fun {i j} => by rw [cycle_adj (by omega)]; exact hadj i j⟩
  · intro h n hn
    exact ⟨fun f => h ⟨n, hn, f, f.injective, fun i j => by rw [f.map_adj_iff, cycle_adj (by omega)]⟩⟩

theorem completeMultipartite_iff : H.IsCompleteMultipartite ↔ CompleteMultipartite H :=
  ⟨fun h a b c => h.trans a b c, fun h => ⟨fun a b c => h a b c⟩⟩

theorem triangleFree_iff : H.CliqueFree 3 ↔ TriangleFree H := by
  classical
  constructor
  · rintro h ⟨a, b, c, h1, h2, h3⟩
    exact h {a, b, c} (by rw [SimpleGraph.is3Clique_iff]; exact ⟨a, b, c, h1, h3, h2, rfl⟩)
  · intro h s hs
    rw [SimpleGraph.is3Clique_iff] at hs
    obtain ⟨a, b, c, h1, h2, h3, -⟩ := hs
    exact h ⟨a, b, c, h1, h3, h2⟩

/-- the project's `OneCycle` (equal sets of edges) and mine (equal subgraphs) -/
theorem oneCycle_iff : LapEnergy.OneCycle H ↔ AtMostOneCycle H := by
  constructor
  · intro h a b p q hp hq hab
    have he := h a b p q hp hq hab
    have sup : ∀ {x : W} (r : H.Walk x x), r.IsCycle → ∀ v, v ∈ r.support ↔ ∃ e ∈ r.edges, v ∈ e := by
      intro x r hr v
      constructor
      · intro hv
        have := hr.ncard_neighborSet_toSubgraph_eq_two hv
        have hne : (r.toSubgraph.neighborSet v).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
        obtain ⟨w, hw⟩ := hne
        exact ⟨s(v, w), (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges).1 hw, Sym2.mem_mk_left v w⟩
      · rintro ⟨e, he, hv⟩
        induction e using Sym2.ind with
        | _ x y =>
          rcases Sym2.mem_iff.1 hv with rfl | rfl
          · exact r.fst_mem_support_of_mem_edges he
          · exact r.snd_mem_support_of_mem_edges he
    ext v w
    · rw [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.mem_verts_toSubgraph, sup p hp, sup q hq]
      exact ⟨fun ⟨e, h1, h2⟩ => ⟨e, (he e).1 h1, h2⟩, fun ⟨e, h1, h2⟩ => ⟨e, (he e).2 h1, h2⟩⟩
    · rw [SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges, SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges]; exact he _
  · intro h a b p q hp hq hab e
    have := h a b p q hp hq hab
    induction e using Sym2.ind with
    | _ x y => rw [← SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges, ← SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges, this]
end agree

end Audit2

/-! ## 2. Test cases for the project's definitions -/
namespace Sanity2
open LapEnergy Audit2

/-! ### chordal -/
/-- the 4-cycle and the 5-cycle are not chordal -/
theorem C4_not_chordal : ¬ IsChordal (SimpleGraph.cycleGraph 4) := fun h => (h 4 le_rfl).false SimpleGraph.Embedding.refl
theorem C5_not_chordal : ¬ IsChordal (SimpleGraph.cycleGraph 5) := fun h => (h 5 (by norm_num)).false SimpleGraph.Embedding.refl
theorem Cn_not_chordal (n : ℕ) (hn : 4 ≤ n) : ¬ IsChordal (SimpleGraph.cycleGraph n) := fun h => (h n hn).false SimpleGraph.Embedding.refl

/-- in an induced cycle with at least four vertices, the two neighbours of a vertex are different and not adjacent -/
theorem cycle_nbrs {W : Type*} {H : SimpleGraph W} {m : ℕ} (f : SimpleGraph.cycleGraph (m + 4) ↪g H) (i : Fin (m + 4)) :
    H.Adj (f i) (f (i + 1)) ∧ H.Adj (f i) (f (i - 1)) ∧ f (i + 1) ≠ f (i - 1) ∧ ¬ H.Adj (f (i + 1)) (f (i - 1)) := by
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
  refine ⟨f.map_adj_iff.2 a1, f.map_adj_iff.2 a2, fun h => ne (f.injective h), fun h => ?_⟩
  have := f.map_adj_iff.1 h
  rw [SimpleGraph.cycleGraph_adj] at this
  have e1 : (i + 1) - (i - 1) = 1 + 1 := by abel
  have e2 : (i - 1) - (i + 1) = -(1 + 1) := by abel
  rw [e1, e2] at this
  rcases this with h | h
  · have := congrArg Fin.val h; rw [v2, v1] at this; omega
  · have h3 : (1 : Fin (m + 4)) + 1 + 1 = 0 := by rw [← neg_eq_iff_add_eq_zero]; exact h
    have := congrArg Fin.val h3; rw [v3] at this; simp at this

/-- complete graphs are chordal -/
theorem complete_chordal (W : Type*) : IsChordal (⊤ : SimpleGraph W) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  refine ⟨fun f => ?_⟩
  obtain ⟨-, -, h3, h4⟩ := cycle_nbrs f 0
  exact h4 ((SimpleGraph.top_adj _ _).2 h3)

/-- **every split graph is chordal** (as the paper says) -/
theorem split_chordal {W : Type*} {H : SimpleGraph W} (h : IsSplitGraph H) : IsChordal H := by
  obtain ⟨K, hK, hI⟩ := h
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  refine ⟨fun f => ?_⟩
  -- a vertex of the cycle outside `K` has both neighbours in `K`, and they would be adjacent
  have inK : ∀ i, f i ∈ K := by
    intro i
    by_contra hi
    obtain ⟨h1, h2, h3, h4⟩ := cycle_nbrs f i
    have k1 : f (i + 1) ∈ K := by by_contra hc; exact hI hi hc h1.ne h1
    have k2 : f (i - 1) ∈ K := by by_contra hc; exact hI hi hc h2.ne h2
    exact h4 (hK k1 k2 h3)
  obtain ⟨-, -, h3, h4⟩ := cycle_nbrs f 0
  exact h4 (hK (inK _) (inK _) h3)

/-- **every trivially perfect graph is chordal** (as the paper says) -/
theorem trivPerfect_chordal {W : Type*} {H : SimpleGraph W} (h : IsTriviallyPerfect H) : IsChordal H := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  refine ⟨fun f => ?_⟩
  -- the vertices `i - 1, i, i + 1, i + 2` with `i = 1`
  obtain ⟨h1, h2, h3, h4⟩ := cycle_nbrs f 1
  obtain ⟨g1, g2, g3, g4⟩ := cycle_nbrs f (1 + 1)
  have e : (1 : Fin (m + 4)) + 1 - 1 = 1 := by abel
  rw [e] at g2 g3 g4
  -- path `f 0 - f 1 - f 2 - f 3`, with `f 0 ≁ f 2` and `f 1 ≁ f 3`
  exact h.no_path (a := f (1 - 1)) (b := f 1) (c := f (1 + 1)) (d := f (1 + 1 + 1)) h2.symm h1 g1 (fun h => h3 h.symm) (fun h => g3 h.symm)
    (fun h => h4 h.symm) (fun h => g4 h.symm)

/-! ### split, cograph, trivially perfect -/
theorem complete_split (W : Type*) : IsSplitGraph (⊤ : SimpleGraph W) :=
  ⟨Set.univ, fun _ _ _ _ hab => (SimpleGraph.top_adj _ _).2 hab, fun a ha => absurd (Set.mem_univ a) ha⟩
theorem empty_split (W : Type*) : IsSplitGraph (⊥ : SimpleGraph W) :=
  ⟨∅, fun a ha => absurd ha (Set.notMem_empty a), fun _ _ _ _ _ h => h⟩

/-- complete graphs are trivially perfect (and so cographs) -/
theorem complete_trivPerfect (W : Type*) : IsTriviallyPerfect (⊤ : SimpleGraph W) := by
  rw [trivPerfect_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, c, d, -, nac, -, -, -, -, -, -, -, hac, -⟩; exact hac ((SimpleGraph.top_adj _ _).2 nac)
  · rintro ⟨a, b, c, d, -, nac, -, -, -, -, -, -, -, -, hac, -⟩; exact hac ((SimpleGraph.top_adj _ _).2 nac)

/-- the path on four vertices is not a cograph, and it is a split graph -/
theorem P4_not_cograph : ¬ IsCograph (SimpleGraph.pathGraph 4) := fun h => h.false SimpleGraph.Embedding.refl
theorem P4_split : IsSplitGraph (SimpleGraph.pathGraph 4) := by
  rw [split_iff]
  refine ⟨{1, 2}, {0, 3}, ?_, ?_, ?_, ?_⟩
  · intro v; fin_cases v <;> simp
  · intro v; fin_cases v <;> simp
  · intro a ha b hb hab
    rw [path4_adj]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp at hab ⊢
  · intro a ha b hb
    rw [path4_adj]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

/-- the 5-cycle is not a cograph -/
theorem C5_not_cograph : ¬ IsCograph (SimpleGraph.cycleGraph 5) := by
  rw [cograph_iff]
  intro h
  refine h ⟨0, 1, 2, 3, ?_⟩
  unfold InducedP4
  simp only [cycle_adj (show 2 ≤ 5 by norm_num)]
  decide

/-- the 4-cycle is a cograph, is not trivially perfect, and is complete multipartite -/
theorem C4_cograph : IsCograph (SimpleGraph.cycleGraph 4) := by
  rw [cograph_iff]
  rintro ⟨a, b, c, d, h⟩
  unfold InducedP4 at h
  simp only [cycle_adj (show 2 ≤ 4 by norm_num)] at h
  omega
theorem C4_not_trivPerfect : ¬ IsTriviallyPerfect (SimpleGraph.cycleGraph 4) := fun h => h.2.false SimpleGraph.Embedding.refl
theorem C4_completeMultipartite : (SimpleGraph.cycleGraph 4).IsCompleteMultipartite := by
  rw [completeMultipartite_iff]
  intro a b c
  simp only [cycle_adj (show 2 ≤ 4 by norm_num)]
  omega

/-- the 5-cycle is not a split graph -/
theorem C5_not_split : ¬ IsSplitGraph (SimpleGraph.cycleGraph 5) := by
  rintro ⟨K, hK, hI⟩
  have adj : ∀ i j : Fin 5, (SimpleGraph.cycleGraph 5).Adj i j ↔ _ := cycle_adj (by norm_num)
  have c : ∀ i j : Fin 5, i ≠ j → ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i.val = 0 ∧ j.val + 1 = 5) ∨ (j.val = 0 ∧ i.val + 1 = 5)) → ¬ (i ∈ K ∧ j ∈ K) :=
    fun i j hij hn h => hn ((adj i j).1 (hK h.1 h.2 hij))
  have d : ∀ i j : Fin 5, i ≠ j → (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i.val = 0 ∧ j.val + 1 = 5) ∨ (j.val = 0 ∧ i.val + 1 = 5)) → ¬ (i ∉ K ∧ j ∉ K) :=
    fun i j hij ha h => hI h.1 h.2 hij ((adj i j).2 ha)
  have c02 := c 0 2 (by decide) (by decide); have c03 := c 0 3 (by decide) (by decide); have c13 := c 1 3 (by decide) (by decide)
  have c14 := c 1 4 (by decide) (by decide); have c24 := c 2 4 (by decide) (by decide)
  have d01 := d 0 1 (by decide) (by decide); have d12 := d 1 2 (by decide) (by decide); have d23 := d 2 3 (by decide) (by decide)
  have d34 := d 3 4 (by decide) (by decide); have d40 := d 4 0 (by decide) (by decide)
  tauto

/-- the path on three vertices is trivially perfect and split -/
theorem P3_trivPerfect : IsTriviallyPerfect (SimpleGraph.pathGraph 3) := by
  rw [trivPerfect_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, c, d, h⟩
    unfold InducedP4 at h
    simp only [SimpleGraph.pathGraph_adj] at h
    omega
  · rintro ⟨a, b, c, d, h⟩
    unfold InducedC4 at h
    simp only [SimpleGraph.pathGraph_adj] at h
    omega

/-! ### at most one cycle in each component -/
/-- forests have the property -/
theorem oneCycle_of_acyclic {W : Type*} {H : SimpleGraph W} (h : H.IsAcyclic) : OneCycle H := fun _ _ p _ hp _ _ _ => absurd hp (h p)
/-- paths -/
theorem path_oneCycle (n : ℕ) : OneCycle (SimpleGraph.pathGraph n) := oneCycle_of_acyclic (SimpleGraph.isAcyclic_pathGraph n)
/-- cycles -/
theorem cycle_oneCycle (n : ℕ) : OneCycle (SimpleGraph.cycleGraph (n + 3)) :=
  oneCycle_of_degree_le_two fun v => by rw [SimpleGraph.cycleGraph_degree_three_le]
/-- `K₄` does not have it (it has six edges and four vertices) -/
theorem K4_not_oneCycle : ¬ OneCycle (⊤ : SimpleGraph (Fin 4)) := by
  intro h
  have := h.card_edges_le
  have e : (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6 := by decide
  rw [e] at this; simp at this

/-! ### fractional vertex covers -/
/-- the triangle has `τ_f = 3/2` (and `τ = 2`) -/
theorem fracCover_K3 : fracCoverNum (⊤ : SimpleGraph (Fin 3)) = 3 / 2 := by
  have h := fracCoverNum_isLeast (⊤ : SimpleGraph (Fin 3))
  apply le_antisymm
  · refine h.2 ⟨fun _ => 1 / 2, ⟨fun v => by norm_num, fun u v _ => by norm_num⟩, ?_⟩
    norm_num [Fin.sum_univ_three]
  · obtain ⟨x, ⟨-, hx⟩, hs⟩ := h.1
    rw [← hs, Fin.sum_univ_three]
    have a := hx 0 1 (by decide); have b := hx 1 2 (by decide); have c := hx 0 2 (by decide)
    linarith
/-- a single edge has `τ_f = 1` -/
theorem fracCover_K2 : fracCoverNum (⊤ : SimpleGraph (Fin 2)) = 1 := by
  have h := fracCoverNum_isLeast (⊤ : SimpleGraph (Fin 2))
  apply le_antisymm
  · refine h.2 ⟨fun _ => 1 / 2, ⟨fun v => by norm_num, fun u v _ => by norm_num⟩, ?_⟩
    norm_num [Fin.sum_univ_two]
  · obtain ⟨x, ⟨-, hx⟩, hs⟩ := h.1
    rw [← hs, Fin.sum_univ_two]
    exact hx 0 1 (by decide)

/-! ### the constant `λ₂` -/
theorem lam2_value : 1.97929 < lam2 ∧ lam2 < 1.9793 := by
  have l : (2.2360679 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have u : √5 < (2.236068 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold lam2
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith
end Sanity2


/-! ## 3. The theorems, restated with my definitions and derived from the project's -/
namespace Audit2
open LapEnergy

section helpers
variable {V : Type uA} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem deg_le_one_iff (u : V) : G.degree u ≤ 1 ↔ ∀ v v', G.Adj u v → G.Adj u v' → v = v' := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_le_one]
  simp only [SimpleGraph.mem_neighborFinset]
  exact ⟨fun h v v' a b => h v a v' b, fun h v a v' b => h v v' a b⟩

theorem lapE_eq : lapEnergy G = lapE G := rfl
theorem sigE_eq : signlessEnergy G = sigE G := rfl

/-- the same matrix has the same trace norm -/
theorem tnC_congr {X Y : _root_.Matrix V V ℂ} (e : X = Y) (hX : X.IsHermitian) (hY : Y.IsHermitian) : tnC X hX = tnC Y hY := by
  subst e; rfl
end helpers

section general
variable {V : Type uA} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]

/-! ### Equality (Proposition `prop:equality`, Corollary `cor:energies`) -/

/-- equality in the main theorem exactly when every vertex has at most one neighbour, `W = 1` on the vertices that have one and `W = 0` on the others -/
theorem equality_iff (w : V → ℝ) (h : (G.adjMatrix ℝ - diagonal w).IsHermitian) :
    tn _ h = 4 / 3 * (tauN G : ℝ) + 1 / 3 * (diagonal w).trace ↔
      (∀ u v v', G.Adj u v → G.Adj u v' → v = v') ∧ (∀ u, (∃ v, G.Adj u v) → w u = 1) ∧ (∀ u, (¬ ∃ v, G.Adj u v) → w u = 0) := by
  have key := traceNorm_eq_iff G w h
  rw [tau_eq] at key
  have e : (diagonal w).trace = ∑ u, w u := by simp [Matrix.trace]
  unfold tn; rw [e, key]
  constructor
  · intro H
    refine ⟨fun u => (deg_le_one_iff G u).1 (H u).1, fun u hu => ?_, fun u hu => ?_⟩
    · have p := (G.degree_pos_iff_exists_adj u).2 hu
      have : G.degree u = 1 := le_antisymm (H u).1 p
      rw [(H u).2, this]; norm_num
    · have : G.degree u = 0 := by
        by_contra hc
        exact hu ((G.degree_pos_iff_exists_adj u).1 (Nat.pos_of_ne_zero hc))
      rw [(H u).2, this]; norm_num
  · rintro ⟨h1, h2, h3⟩ u
    have d1 := (deg_le_one_iff G u).2 (h1 u)
    refine ⟨d1, ?_⟩
    by_cases hu : ∃ v, G.Adj u v
    · have p := (G.degree_pos_iff_exists_adj u).2 hu
      have : G.degree u = 1 := le_antisymm d1 p
      rw [h2 u hu, this]; norm_num
    · have : G.degree u = 0 := by
        by_contra hc
        exact hu ((G.degree_pos_iff_exists_adj u).1 (Nat.pos_of_ne_zero hc))
      rw [h3 u hu, this]; norm_num

theorem lapE_strict (h : HasEdge G) : 4 / 3 * (tauN G : ℝ) < lapE G := by
  rw [← tau_eq]; exact lapEnergy_gt G (ne_bot_of_hasEdge G h)
theorem sigE_strict (h : HasEdge G) : 4 / 3 * (tauN G : ℝ) < sigE G := by
  rw [← tau_eq]; exact signlessEnergy_gt G (ne_bot_of_hasEdge G h)

/-! ### Kumar and Pragada; Proposition `prop:sum` -/
theorem KP : 2 * (tauN G : ℝ) ≤ adjE G := by rw [← tau_eq]; exact energy_ge_two_tau G
theorem sum_ge : 2 * adjE G ≤ lapE G + sigE G := lap_add_signless_ge G
theorem sum_ge_four_tau : 4 * (tauN G : ℝ) ≤ lapE G + sigE G := by rw [← tau_eq]; exact lap_add_signless_ge_four_tau G

/-! ### Fractional vertex covers (Proposition `prop:fractional`) -/
/-- a fractional vertex cover in the usual sense: non-negative weights, at least 1 in total on every edge (no upper bound) -/
def FracCover (x : V → ℝ) : Prop := (∀ v, 0 ≤ x v) ∧ ∀ u v, G.Adj u v → 1 ≤ x u + x v
/-- the fractional vertex cover number -/
noncomputable def tauF : ℝ := sInf {s | ∃ x, FracCover G x ∧ ∑ v, x v = s}

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem tauF_isLeast [DecidableEq V] [DecidableRel G.Adj] : IsLeast {s | ∃ x, FracCover G x ∧ ∑ v, x v = s} (fracCoverNum G) := by
  obtain ⟨⟨x, hx, hs⟩, hle⟩ := fracCoverNum_isLeast G
  refine ⟨⟨x, ⟨fun v => (hx.1 v).1, hx.2⟩, hs⟩, ?_⟩
  rintro s ⟨y, hy, rfl⟩
  -- cut the weights at 1
  have hy' : IsFracCover G (fun v => min (y v) 1) := by
    refine ⟨fun v => ⟨le_min (hy.1 v) zero_le_one, min_le_right _ _⟩, fun u v huv => ?_⟩
    have := hy.2 u v huv
    have a := hy.1 u; have b := hy.1 v
    show 1 ≤ min (y u) 1 + min (y v) 1
    rcases le_total (y u) 1 with h1 | h1 <;> rcases le_total (y v) 1 with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]; exact this
    · rw [min_eq_left h1, min_eq_right h2]; linarith
    · rw [min_eq_right h1, min_eq_left h2]; linarith
    · rw [min_eq_right h1, min_eq_right h2]; norm_num
  exact (hle ⟨_, hy', rfl⟩).trans (Finset.sum_le_sum fun v _ => min_le_left _ _)
theorem tauF_eq : fracCoverNum G = tauF G := (tauF_isLeast G).csInf_eq.symm

theorem frac_one (w : V → ℝ) (h : (G.adjMatrix ℝ - diagonal w).IsHermitian) : 2 * tauF G ≤ tn _ h := by
  rw [← tauF_eq]; exact traceNorm_ge_two_fracCover G w h
theorem frac_two (hE : HasEdge G) : (tauN G : ℝ) + 1 ≤ 2 * tauF G := by
  rw [← tauF_eq, ← tau_eq]; exact two_fracCover_ge G (ne_bot_of_hasEdge G hE)
theorem frac_three (hE : HasEdge G) (w : V → ℝ) (h : (G.adjMatrix ℝ - diagonal w).IsHermitian) : (tauN G : ℝ) + 1 ≤ tn _ h :=
  (frac_two G hE).trans (frac_one G w h)

/-- a matching, given by a set `S` of vertices and the map `σ` that sends every vertex of `S` to its partner -/
def IsMatchingOn (S : Finset V) (σ : V → V) : Prop := ∀ u ∈ S, G.Adj u (σ u) ∧ σ u ∈ S ∧ σ (σ u) = u

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem matching_subgraph {S : Finset V} {σ : V → V} (hS : IsMatchingOn G S σ) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts = (S : Set V) := by
  refine ⟨{ verts := S, Adj := fun u v => u ∈ S ∧ v = σ u, adj_sub := ?_, edge_vert := ?_, symm := ⟨?_⟩ }, ?_, rfl⟩
  · rintro u v ⟨hu, rfl⟩; exact (hS u hu).1
  · rintro u v ⟨hu, -⟩; exact hu
  · rintro u v ⟨hu, rfl⟩; exact ⟨(hS u hu).2.1, (hS u hu).2.2.symm⟩
  · intro v hv
    exact ⟨σ v, ⟨hv, rfl⟩, fun y hy => hy.2⟩

/-- if some matching has `τ` edges (`2 τ` vertices), then `‖A - W‖_* ≥ 2 τ` and `LE ≥ 2 τ` -/
theorem matching_tn {S : Finset V} {σ : V → V} (hS : IsMatchingOn G S σ) (hτ : 2 * tauN G ≤ S.card)
    (w : V → ℝ) (h : (G.adjMatrix ℝ - diagonal w).IsHermitian) : 2 * (tauN G : ℝ) ≤ tn _ h := by
  obtain ⟨M, hM, hv⟩ := matching_subgraph G hS
  rw [← tau_eq]
  refine traceNorm_ge_two_tau_of_matching G M hM ?_ w h
  rw [hv, Set.ncard_coe_finset, tau_eq]; exact_mod_cast hτ
theorem matching_lapE {S : Finset V} {σ : V → V} (hS : IsMatchingOn G S σ) (hτ : 2 * tauN G ≤ S.card) : 2 * (tauN G : ℝ) ≤ lapE G := by
  obtain ⟨M, hM, hv⟩ := matching_subgraph G hS
  rw [← tau_eq]
  refine lapEnergy_ge_two_tau_of_matching G M hM ?_
  rw [hv, Set.ncard_coe_finset, tau_eq]; exact_mod_cast hτ

/-- bipartite: the vertices have two colours and no edge joins two vertices of the same colour -/
def Bipartite : Prop := ∃ side : V → Bool, ∀ u v, G.Adj u v → side u ≠ side v
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem bipartite_of (h : Bipartite G) : G.IsBipartite := by
  obtain ⟨side, hs⟩ := h
  exact ⟨SimpleGraph.Coloring.mk (fun v => if side v then (1 : Fin 2) else 0) fun {u v} huv => by
    have := hs u v huv
    cases hu : side u <;> cases hv : side v <;> simp_all⟩
theorem bipartite_tn (hG : Bipartite G) (w : V → ℝ) (h : (G.adjMatrix ℝ - diagonal w).IsHermitian) : 2 * (tauN G : ℝ) ≤ tn _ h := by
  rw [← tau_eq]; exact traceNorm_ge_two_tau_of_bipartite G (bipartite_of G hG) w h
theorem bipartite_lapE (hG : Bipartite G) : 2 * (tauN G : ℝ) ≤ lapE G := by
  rw [← tau_eq]; exact lapEnergy_ge_two_tau_of_bipartite G (bipartite_of G hG)

/-! ### Graphs with few edges (Corollary `cor:classes`, without Euler's formula) -/
theorem edges_two (h : G.edgeFinset.card ≤ 2 * Fintype.card V) : 8 / 5 * (tauN G : ℝ) ≤ lapE G := by
  rw [← tau_eq]; exact lapEnergy_ge_of_card_edges_le_two_mul G h
theorem edges_three (h : G.edgeFinset.card ≤ 3 * Fintype.card V) : 3 / 2 * (tauN G : ℝ) ≤ lapE G := by
  rw [← tau_eq]; exact lapEnergy_ge_of_card_edges_le_three_mul G h

/-! ### Regular graphs (Proposition `prop:cubic`, Appendix `app:regular`) -/
theorem cubic [Nonempty V] (k : ℕ) (hreg : ∀ v, G.degree v = k) (δ : ℝ) (hδ : 0 ≤ δ) :
    let s : ℝ := (1 / (Fintype.card V : ℝ)) * ∑ i, max ((Aherm G).eigenvalues i - δ) 0
    s ≤ 1 / 2 → (k : ℝ) * (1 - s) * (1 - 2 * s) ≤ δ * (δ + s) * (δ + 2 * s) := by
  intro s hs
  exact regular_cubic (G := G) hreg hδ rfl hs

theorem regular_two_tau (k : ℕ) (hreg : ∀ v, G.degree v = k) : 2 * (tauN G : ℝ) ≤ lapE G := by
  rw [← tau_eq]; exact lapEnergy_ge_two_tau_of_regular G hreg

/-- the vertices of the component of `v` -/
noncomputable def comp (v : V) : Finset V := by classical exact univ.filter fun w => G.Reachable v w
theorem mem_comp (v w : V) : w ∈ comp G v ↔ G.Reachable v w := by
  classical
  unfold comp; simp

/-- every independent set inside the component of `v` has fewer than `ρ` times as many vertices as the component -/
def SmallAlpha (v : V) (ρ : ℝ) : Prop :=
  ∀ I : Finset V, I ⊆ comp G v → (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → (I.card : ℝ) < ρ * ((comp G v).card : ℝ)

/-- **unions of regular graphs** -/
theorem unions (hreg : ∀ u v, G.Reachable u v → G.degree u = G.degree v) (c : ℕ) (hc : meanDeg G = c) (hLE : lapE G < 8 / 5 * (tauN G : ℝ)) :
    ∃ v : V, ((∀ w, G.Reachable v w → G.degree w = c + 1) ∧ SmallAlpha G v 0.2226) ∨
             ((∀ w, G.Reachable v w → G.degree w = c + 2) ∧ SmallAlpha G v 0.15 ∧ 9 ≤ c ∧ c ≤ 76) := by
  classical
  rw [← tau_eq] at hLE
  have hreg' : ∀ K : G.ConnectedComponent, ∃ k : ℕ, ∀ v ∈ K.supp, G.degree v = k := by
    intro K
    obtain ⟨v, rfl⟩ := K.exists_rep
    exact ⟨G.degree v, fun w hw => hreg w v (SimpleGraph.ConnectedComponent.exact hw)⟩
  obtain ⟨K, hK⟩ := unions_of_regular (G := G) hreg' hc hLE
  obtain ⟨v, rfl⟩ := K.exists_rep
  set K := G.connectedComponentMk v with hKdef
  have memK : ∀ w, w ∈ K.supp ↔ G.Reachable v w := fun w => by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, hKdef, SimpleGraph.ConnectedComponent.eq]; exact SimpleGraph.reachable_comm
  -- the size of the component
  have cardK : (Nat.card K : ℝ) = ((comp G v).card : ℝ) := by
    have : Nat.card K = (comp G v).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_comp]
      exact memK w
    rw [this]
  -- independent sets of `G` inside the component are independent sets of the component
  have small : ∀ ρ : ℝ, (K.toSimpleGraph.indepNum : ℝ) < ρ * Nat.card K → SmallAlpha G v ρ := by
    intro ρ h I hI hind
    have hI' : ∀ w ∈ I, w ∈ K.supp := fun w hw => (memK w).2 ((mem_comp G v w).1 (hI hw))
    let J : Finset K := I.attach.map ⟨fun x => ⟨x.1, hI' x.1 x.2⟩, fun x y hxy => Subtype.ext (by simpa using congrArg Subtype.val hxy)⟩
    have cJ : J.card = I.card := by rw [Finset.card_map, Finset.card_attach]
    have iJ : K.toSimpleGraph.IsIndepSet (J : Set K) := by
      intro x hx y hy _ hadj
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hx)
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hy)
      exact hind a.1 a.2 b.1 b.2 hadj
    have := iJ.card_le_indepNum
    rw [cJ] at this
    have : (I.card : ℝ) ≤ K.toSimpleGraph.indepNum := by exact_mod_cast this
    rw [← cardK]; linarith
  refine ⟨v, ?_⟩
  rcases hK with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨fun w hw => h1 w ((memK w).2 hw), small _ h2⟩
  · exact Or.inr ⟨fun w hw => h1 w ((memK w).2 hw), small _ h2, h3, h4⟩

/-! ### `tr (I - A)^+` (open questions) -/
theorem bonus : 3 / 2 * (Fintype.card V : ℝ) - ((Fintype.card V : ℝ) - (tauN G : ℝ)) ≤ ∑ i, max (1 - (Aherm G).eigenvalues i) 0 := by
  rw [← tau_eq]; have := sum_one_sub_ge G; simpa using this
theorem bonus' : (Fintype.card V : ℝ) / 2 - ((Fintype.card V : ℝ) - (tauN G : ℝ)) ≤ ∑ i, max ((Aherm G).eigenvalues i - 1) 0 := by
  rw [← tau_eq]; have := sum_sub_one_ge G; simpa using this

/-! ### Adding an edge (open questions) -/
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- `G ⊔ edge s t` is `G` with the edge `st` added -/
theorem add_edge_adj {s t : V} (hst : s ≠ t) (u v : V) :
    (G ⊔ SimpleGraph.edge s t).Adj u v ↔ G.Adj u v ∨ (u = s ∧ v = t) ∨ (u = t ∧ v = s) := by
  rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hst
      · exact hst.symm
theorem add_edge {s t : V} (hst : s ≠ t) (hG : ¬ G.Adj s t) [DecidableRel (G ⊔ SimpleGraph.edge s t).Adj] :
    lapE (G ⊔ SimpleGraph.edge s t) ≤ lapE G + 4 := lapEnergy_add_edge_le G hst hG

/-! ### Hermitian matrices and oriented graphs -/
theorem hermitian (H : _root_.Matrix V V ℂ) (herm : Hᴴ = H) (off : ∀ u v, ¬ G.Adj u v → H u v = 0) (one : ∀ u v, G.Adj u v → ‖H u v‖ = 1)
    (tri : ∀ u v w, G.Adj u v → G.Adj v w → G.Adj w u → 0 ≤ (H u v * H v w * H w u).re)
    (w : V → ℝ) (h : (H - diagonal fun u => (w u : ℂ)).IsHermitian) :
    4 / 3 * (tauN G : ℝ) + 1 / 3 * ∑ u, w u ≤ tnC _ h := by
  rw [← tau_eq]; exact traceNorm_ge_hermitian G H off one tri w herm h

/-- an orientation: `r u v` says that the edge `uv` is directed from `u` to `v` -/
def IsOrientation (r : V → V → Prop) : Prop :=
  (∀ u v, r u v → G.Adj u v) ∧ (∀ u v, G.Adj u v → r u v ∨ r v u) ∧ ∀ u v, r u v → ¬ r v u

/-- the matrix `i S` of an oriented graph: `i` from tail to head, `-i` from head to tail -/
noncomputable def iS (r : V → V → Prop) [DecidableRel r] : _root_.Matrix V V ℂ :=
  Matrix.of fun u v => if r u v then Complex.I else if r v u then -Complex.I else 0

theorem oriented (r : V → V → Prop) [DecidableRel r] (hr : IsOrientation G r)
    (w : V → ℝ) (h : (iS r - diagonal fun u => (w u : ℂ)).IsHermitian) :
    4 / 3 * (tauN G : ℝ) + 1 / 3 * ∑ u, w u ≤ tnC _ h := by
  obtain ⟨h1, h2, h3⟩ := hr
  let S : _root_.Matrix V V ℝ := Matrix.of fun u v => if r u v then 1 else if r v u then -1 else 0
  have e : (Matrix.of fun u v => Complex.I * (S u v : ℂ) : _root_.Matrix V V ℂ) = iS r := by
    ext u v
    simp only [S, iS, Matrix.of_apply]
    split_ifs <;> simp
  have hH : ((Matrix.of fun u v => Complex.I * (S u v : ℂ) : _root_.Matrix V V ℂ) - diagonal fun u => (w u : ℂ)).IsHermitian := by rw [e]; exact h
  have key := traceNorm_ge_oriented G S (fun u v => ?_) (fun u v huv => ?_) (fun u v huv => ?_) w hH
  · rw [← tau_eq, tnC_congr (by rw [e]) h hH]; exact key
  · simp only [S, Matrix.of_apply]
    by_cases a : r u v <;> by_cases b : r v u
    · exact absurd b (h3 u v a)
    · simp [a, b]
    · simp [a, b]
    · simp [a, b]
  · simp only [S, Matrix.of_apply]
    have a : ¬ r u v := fun a => huv (h1 u v a)
    have b : ¬ r v u := fun a => huv (h1 v u a).symm
    simp [a, b]
  · simp only [S, Matrix.of_apply]
    rcases h2 u v huv with a | a
    · left; simp [a]
    · right; simp [a, h3 v u a]

/-! ### Maximum degree (Theorem `thm:maxdeg`) -/
/-- my `λ₂` -/
noncomputable def lam : ℝ := (43 * Real.sqrt 5 - 15) / 41
example : lam2 = lam := rfl

theorem maxdeg_two (hΔ : ∀ v, G.degree v ≤ 2) (hE : HasEdge G) : lam * (tauN G : ℝ) < lapE G := by
  rw [← tau_eq]; exact lapEnergy_gt_maxDegree_two hΔ hE
theorem maxdeg_three (hΔ : ∀ v, G.degree v ≤ 3) : 11 / 6 * (tauN G : ℝ) ≤ lapE G := by
  rw [← tau_eq]; exact lapEnergy_ge_maxDegree_three G hΔ
theorem maxdeg_four (hΔ : ∀ v, G.degree v ≤ 4) : 12 / 7 * (tauN G : ℝ) ≤ lapE G := by
  rw [← tau_eq]; exact lapEnergy_ge_maxDegree_four' G hΔ
/-- `7/4` unless the average degree is strictly between 2.93 and 3.05 -/
theorem maxdeg_four' (hΔ : ∀ v, G.degree v ≤ 4) (hc : ¬ (293 / 100 < meanDeg G ∧ meanDeg G < 305 / 100)) : 7 / 4 * (tauN G : ℝ) ≤ lapE G := by
  rw [← tau_eq]
  refine lapEnergy_ge_maxDegree_four G hΔ ?_
  by_cases h : meanDeg G ≤ 293 / 100
  · left; exact h.trans (by norm_num)
  · right
    have : 305 / 100 ≤ meanDeg G := by
      by_contra h'
      exact hc ⟨lt_of_not_ge h, lt_of_not_ge h'⟩
    exact le_trans (by norm_num) this

/-! ### Particular classes (Theorem `thm:classes`) -/
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem supp_eq (v : V) : (G.connectedComponentMk v).supp = {w | G.Reachable v w} := by
  ext w
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]; exact SimpleGraph.reachable_comm

/-- (a): the induced subgraph on the component of every vertex is split, trivially perfect or complete multipartite -/
theorem classes_a (h : ∀ v, Split (G.induce {w | G.Reachable v w}) ∨ TrivPerfect (G.induce {w | G.Reachable v w}) ∨
    CompleteMultipartite (G.induce {w | G.Reachable v w})) : 2 * (tauN G : ℝ) ≤ lapE G := by
  rw [← tau_eq]
  refine lapEnergy_ge_two_tau_of_components fun K => ?_
  obtain ⟨v, rfl⟩ := K.exists_rep
  have key : ∀ S : Set V, S = {w | G.Reachable v w} →
      IsSplitGraph (G.induce S) ∨ IsTriviallyPerfect (G.induce S) ∨ (G.induce S).IsCompleteMultipartite := by
    rintro S rfl
    rcases h v with a | a | a
    · exact Or.inl (split_iff.2 a)
    · exact Or.inr (Or.inl (trivPerfect_iff.2 a))
    · exact Or.inr (Or.inr (completeMultipartite_iff.2 a))
  exact key _ (supp_eq G v)

/-- (b), first part -/
theorem classes_b (hG : AtMostOneCycle G) (hE : HasEdge G) : lam * (tauN G : ℝ) < lapE G := by
  rw [← tau_eq]; exact lapEnergy_gt_lam2_of_oneCycle (oneCycle_iff.2 hG) hE

/-- (b), second part: no component is a 5-cycle -/
theorem classes_b' (hG : AtMostOneCycle G) (h5 : ¬ ∃ f : Fin 5 → V, C5Component G f) : 2 * (tauN G : ℝ) ≤ lapE G := by
  rw [← tau_eq]
  refine lapEnergy_ge_two_tau_of_oneCycle (oneCycle_iff.2 hG) fun K => ⟨fun e => h5 ?_⟩
  refine ⟨fun i => (e.symm i).1, ⟨fun i j hij => e.symm.injective (Subtype.ext hij), fun i j => ?_⟩, fun i w hw => ?_⟩
  · rw [← cycle_adj (by norm_num), ← e.symm.map_adj_iff]; rfl
  · have hw' : w ∈ K.supp := (K.mem_supp_congr_adj hw).1 (e.symm i).2
    exact ⟨e ⟨w, hw'⟩, by show w = (e.symm (e ⟨w, hw'⟩)).1; rw [e.symm_apply_apply]⟩

/-- (c) -/
theorem classes_c (h : Cograph G) : 12 / 7 * (tauN G : ℝ) ≤ lapE G := by
  rw [← tau_eq]; exact lapEnergy_ge_of_cograph (cograph_iff.2 h)

/-- (d) -/
theorem classes_d (h : TriangleFree G) : 8 / 5 * (tauN G : ℝ) ≤ lapE G ∧ 8 / 5 * (tauN G : ℝ) ≤ sigE G := by
  rw [← tau_eq]
  exact ⟨lapEnergy_ge_of_triangleFree (triangleFree_iff.2 h), signlessEnergy_ge_of_triangleFree (triangleFree_iff.2 h)⟩
theorem classes_d' (h : TriangleFree G) (hc : meanDeg G ≤ 4) : 12 / 7 * (tauN G : ℝ) ≤ lapE G := by
  rw [← tau_eq]; exact lapEnergy_ge_of_triangleFree_meanDegree_le_four (triangleFree_iff.2 h) hc
theorem classes_d'' (h : TriangleFree G) (hm : G.edgeFinset.card ≤ 2 * Fintype.card V) : 12 / 7 * (tauN G : ℝ) ≤ lapE G := by
  rw [← tau_eq]; exact lapEnergy_ge_of_triangleFree_edges_le (triangleFree_iff.2 h) hm

/-- (e): connected, `n - 1 + g` edges, `g ≥ 1`, `n ≥ 255 g` -/
theorem classes_e [Nonempty V] (hconn : ∀ u v, G.Reachable u v) (g : ℕ) (hg : 1 ≤ g) (he : G.edgeFinset.card = Fintype.card V - 1 + g)
    (hn : 255 * g ≤ Fintype.card V) : 2 * (tauN G : ℝ) < lapE G := by
  rw [← tau_eq]
  have : 0 < Fintype.card V := Fintype.card_pos
  exact lapEnergy_gt_two_tau_of_sparse ⟨hconn⟩ hg (by omega) hn
end general

/-! ### Best possible constants -/
theorem lam_best (ε : ℝ) (hε : 0 < ε) : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : _root_.SimpleGraph V) (_ : DecidableRel G.Adj),
    (∀ v, G.degree v ≤ 2) ∧ HasEdge G ∧ 0 < tauN G ∧ lapE G < (lam + ε) * (tauN G : ℝ) := by
  obtain ⟨V, i1, i2, G, i3, h1, h2, h3⟩ := lam2_best ε hε
  refine ⟨V, i1, i2, G, i3, h1, h2, ?_, by rw [← tau_eq]; exact h3⟩
  obtain ⟨u, v, huv⟩ := h2
  have := indepNum_lt_card huv
  have e := tau_eq G
  have : (0 : ℝ) < (tauN G : ℝ) := by rw [← e]; exact sub_pos.2 (by exact_mod_cast this)
  exact_mod_cast this

theorem cograph_best' (ε : ℝ) (hε : 0 < ε) : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : _root_.SimpleGraph V) (_ : DecidableRel G.Adj),
    Cograph G ∧ 0 < tauN G ∧ lapE G < (12 / 7 + ε) * (tauN G : ℝ) := by
  obtain ⟨V, i1, i2, G, i3, h1, h2, h3⟩ := cograph_best ε hε
  refine ⟨V, i1, i2, G, i3, cograph_iff.1 h1, ?_, by rw [← tau_eq]; exact h3⟩
  rw [tau_eq] at h2; exact_mod_cast h2

/-- the original conjecture fails for some cograph (Question 8 of the paper) -/
theorem cograph_fails : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : _root_.SimpleGraph V) (_ : DecidableRel G.Adj),
    Cograph G ∧ lapE G < 2 * (tauN G : ℝ) := by
  obtain ⟨V, i1, i2, G, i3, h1, h2, h3⟩ := cograph_best' (1 / 7) (by norm_num)
  refine ⟨V, i1, i2, G, i3, h1, h3.trans_le ?_⟩
  have : (0 : ℝ) < (tauN G : ℝ) := by exact_mod_cast h2
  nlinarith

/-! ### The condition in Question 2 -/
theorem nine (h : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj], 8 / 5 * (tauN G : ℝ) ≤ lapE G)
    (W : Type) [Fintype W] [DecidableEq W] (H : _root_.SimpleGraph W) [DecidableRel H.Adj] :
    8 / 5 * (tauN H : ℝ) + 19 / 45 * (2 * (H.edgeFinset.card : ℝ) - 9 * (Fintype.card W : ℝ))
      ≤ ∑ i, |(H.isHermitian_lapMatrix ℝ).eigenvalues i - 9| := by
  rw [← tau_eq]
  exact condition_nine (fun V _ _ G _ => by rw [tau_eq]; exact h V G) W H

/-! ### The explicit graphs -/
theorem ex18 : (tauN graph18 : ℝ) = 12 := by
  rw [← tau_eq, graph18_indepNum_eq]; norm_num
theorem ex54 : Fintype.card V54 = 54 ∧ (tauN graph54 : ℝ) = 45 ∧ lapE graph54 = 72 ∧ lapE graph54 = 8 / 5 * (tauN graph54 : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := graph54_values
  have t : (tauN graph54 : ℝ) = 45 := by rw [← tau_eq, h1, h2]; norm_num
  exact ⟨h1, t, h3, by rw [t]; exact h3.trans (by norm_num)⟩
theorem exQ : sigE graphQ = 936 ∧ (tauN graphQ : ℝ) = 597 ∧ sigE graphQ = 312 / 199 * (tauN graphQ : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := graphQ_signlessEnergy
  rw [tau_eq] at h2 h3
  exact ⟨h1, h2, h3⟩
theorem exClebsch : meanDeg graphClebsch4K4 = 4 ∧ lapE graphClebsch4K4 = 40 ∧ (tauN graphClebsch4K4 : ℝ) = 23 := by
  obtain ⟨h1, h2, h3⟩ := clebsch_example
  rw [tau_eq] at h3
  exact ⟨h1, h2, h3⟩
/-- the Clebsch graph of the project is strongly regular with parameters (16, 5, 0, 2) -/
theorem clebsch_srg : (∀ u, clebsch.degree u = 5) ∧ ∀ u v, u ≠ v →
    ((univ.filter fun w => clebsch.Adj u w ∧ clebsch.Adj w v).card = if clebsch.Adj u v then 0 else 2) := by
  refine ⟨Cl.deg, ?_⟩
  decide +kernel
theorem exC5K2 : lapE graphC5K2 = 82 / 11 + 2 * Real.sqrt 5 ∧ (tauN graphC5K2 : ℝ) = 6 ∧ lapE graphC5K2 < 2 * (tauN graphC5K2 : ℝ) ∧
    11.92 < lapE graphC5K2 ∧ lapE graphC5K2 < 11.93 := by
  obtain ⟨h1, h2, h3⟩ := C5K2_example
  rw [tau_eq] at h2
  have l : (2.236 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have u : √5 < (2.2361 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  refine ⟨h1, h2, by rw [h2]; exact h3.trans_le (by norm_num), ?_, ?_⟩
  · show (11.92 : ℝ) < lapEnergy graphC5K2
    rw [h1]; norm_num; linarith
  · show lapEnergy graphC5K2 < (11.93 : ℝ)
    rw [h1]; norm_num; linarith
theorem exK3K2 : sigE graphK3K2 = 28 / 5 ∧ (tauN graphK3K2 : ℝ) = 3 := by
  obtain ⟨h1, h2⟩ := K3K2_example
  rw [tau_eq] at h2; exact ⟨h1, h2⟩
theorem exK4K2 : sigE graphK4K2 = 8 ∧ (tauN graphK4K2 : ℝ) = 5 ∧ sigE graphK4K2 = 8 / 5 * (tauN graphK4K2 : ℝ) := by
  obtain ⟨h1, h2⟩ := K4K2_example
  rw [tau_eq] at h2; exact ⟨h1, h2, by show signlessEnergy graphK4K2 = _; rw [h1, h2]; norm_num⟩
theorem ex20 : (∀ u v, graph20.Reachable u v) ∧ (tauN graph20 : ℝ) = 16 ∧ lapE graph20 < 317 / 10 ∧ lapE graph20 < 2 * (tauN graph20 : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := graph20_counterexample
  rw [tau_eq] at h2
  exact ⟨h1.preconnected, h2, h3, by rw [h2]; exact h3.trans (by norm_num)⟩
theorem ex13 : (∀ u v, graph13.Reachable u v) ∧ graph13.edgeFinset.card = 21 ∧ (tauN graph13 : ℝ) = 9 ∧ sigE graph13 < 179 / 10 ∧
    sigE graph13 < 2 * (tauN graph13 : ℝ) := by
  obtain ⟨h1, h2, h3, h4⟩ := graph13_counterexample
  rw [tau_eq] at h3
  exact ⟨h1.preconnected, h2, h3, h4, by rw [h3]; exact h4.trans (by norm_num)⟩
set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 100000 in
theorem exChordal : Chordal graphChordal ∧ (Fintype.card VC : ℝ) = 98324500 ∧ meanDeg graphChordal = 2000 ∧ (tauN graphChordal : ℝ) = 98274861 ∧
    lapE graphChordal < 2 * (tauN graphChordal : ℝ) - 966 := by
  obtain ⟨h1, h2, h3, h4⟩ := chordal_example
  rw [tau_eq] at h3 h4
  rw [lapE_eq] at h4
  have cs : Fintype.card (Σ i : Fin 5, Fin (sz i)) = 4093 := by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; decide
  have n : (Fintype.card VC : ℝ) = 98324500 := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, cs]; simp only [Fintype.card_fin]; norm_num
  -- The energy is first replaced by a variable `x`. Without this, `exact` and `assumption` make Lean unfold the inequality
  -- between real numbers, and with it a sum over 98324500 eigenvalues, and the recursion limit is reached.
  generalize lapE graphChordal = x at h4 ⊢
  exact ⟨chordal_iff.1 h1, n, h2, h3, h4⟩
set_option maxRecDepth 100000 in
theorem ex1064 : (∀ u v, graph1064.Reachable u v) ∧ Fintype.card V1064 = 1064 ∧ lapE graph1064 < 1.641 * (tauN graph1064 : ℝ) := by
  obtain ⟨h1, h2, -, -, h5⟩ := connected_example
  rw [tau_eq] at h5
  exact ⟨h1.preconnected, h2, h5⟩
/-- the signed `K₄`: `‖-A - I‖_* = 4 < 16/3 = (4/3) τ + (1/3) tr I` -/
theorem exSignedK4 (h : (-(⊤ : _root_.SimpleGraph (Fin 4)).adjMatrix ℝ - diagonal fun _ => (1 : ℝ)).IsHermitian) :
    tn _ h = 4 ∧ 4 / 3 * (tauN (⊤ : _root_.SimpleGraph (Fin 4)) : ℝ) + 1 / 3 * (diagonal fun _ : Fin 4 => (1 : ℝ)).trace = 16 / 3 := by
  obtain ⟨h1, h2⟩ := signed_K4 h
  rw [tau_eq] at h2
  refine ⟨h1, ?_⟩
  have e : (diagonal fun _ : Fin 4 => (1 : ℝ)).trace = ∑ _u : Fin 4, (1 : ℝ) := by simp [Matrix.trace]
  rw [e]; exact h2
end Audit2


/-! ### `K₂` -/
namespace Sanity2
open LapEnergy
/-- `K₂` is a split graph with `LE = 2 = 2 τ`, so the constant 2 cannot be improved for split graphs (README: "the best constant is 2 for split graphs") -/
theorem K2_tight : IsSplitGraph (⊤ : SimpleGraph (Fin 2)) ∧
    lapEnergy (⊤ : SimpleGraph (Fin 2)) = 2 * ((Fintype.card (Fin 2) : ℝ) - ((⊤ : SimpleGraph (Fin 2)).indepNum : ℝ)) := by
  refine ⟨complete_split _, ?_⟩
  have m := two_card_edges_top (V := Fin 2)
  have c : 2 * (((⊤ : SimpleGraph (Fin 2)).edgeFinset.card : ℕ) : ℝ) / ((Fintype.card (Fin 2) : ℕ) : ℝ) = 1 := by
    rw [m]; simp; norm_num
  rw [lapEnergy_eq_tn, indepNum_top, c, tn_lapS_top (by norm_num) (by simp)]
  simp; norm_num
end Sanity2

/-! ### Mathlib's vertex cover number -/
namespace Audit2
/-- Mathlib's `vertexCoverNum` (with values in `ℕ∞`) is my `tauN` -/
theorem vertexCoverNum_eq_tauN {V : Type uA} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) : G.vertexCoverNum = (tauN G : ℕ∞) := by
  rw [LapEnergy.vertexCoverNum_eq, (LapEnergy.card_sub_indepNum_isLeast G).csInf_eq.symm]; rfl
end Audit2

#print axioms Audit2.tau_eq
#print axioms Audit2.equality_iff
#print axioms Audit2.lapE_strict
#print axioms Audit2.sigE_strict
#print axioms Audit2.KP
#print axioms Audit2.sum_ge_four_tau
#print axioms Audit2.frac_one
#print axioms Audit2.frac_two
#print axioms Audit2.matching_tn
#print axioms Audit2.matching_lapE
#print axioms Audit2.bipartite_tn
#print axioms Audit2.bipartite_lapE
#print axioms Audit2.edges_two
#print axioms Audit2.edges_three
#print axioms Audit2.cubic
#print axioms Audit2.regular_two_tau
#print axioms Audit2.unions
#print axioms Audit2.bonus
#print axioms Audit2.add_edge
#print axioms Audit2.hermitian
#print axioms Audit2.oriented
#print axioms Audit2.maxdeg_two
#print axioms Audit2.maxdeg_three
#print axioms Audit2.maxdeg_four
#print axioms Audit2.maxdeg_four'
#print axioms Audit2.classes_a
#print axioms Audit2.classes_b
#print axioms Audit2.classes_b'
#print axioms Audit2.classes_c
#print axioms Audit2.classes_d
#print axioms Audit2.classes_d'
#print axioms Audit2.classes_e
#print axioms Audit2.lam_best
#print axioms Audit2.cograph_best'
#print axioms Audit2.cograph_fails
#print axioms Audit2.nine
#print axioms Audit2.ex18
#print axioms Audit2.ex54
#print axioms Audit2.exQ
#print axioms Audit2.exClebsch
#print axioms Audit2.clebsch_srg
#print axioms Audit2.exC5K2
#print axioms Audit2.exK3K2
#print axioms Audit2.exK4K2
#print axioms Audit2.ex20
#print axioms Audit2.ex13
#print axioms Audit2.exChordal
#print axioms Audit2.ex1064
#print axioms Audit2.exSignedK4
#print axioms Sanity2.split_chordal
#print axioms Sanity2.trivPerfect_chordal
#print axioms Sanity2.C5_not_split
#print axioms Sanity2.K4_not_oneCycle
#print axioms Sanity2.fracCover_K3
#print axioms Sanity2.K2_tight
#print axioms Audit2.vertexCoverNum_eq_tauN
#print axioms Audit2.sum_ge
#print axioms Audit2.bonus'
#print axioms Audit2.classes_d''
#print axioms Audit2.frac_three
#print axioms LapEnergy.traceNorm_ge_tau_add_one
#print axioms LapEnergy.lapEnergy_ge_two_tau_of_split_or_trivPerf
#print axioms LapEnergy.vertexCoverNum_eq
