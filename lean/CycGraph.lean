/- Graphs in which every component has at most one cycle: at most as many edges as vertices, and cycles as components when all degrees are at least 2. -/
import CycBound
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Matching

open Finset

namespace LapEnergy
variable {V W : Type*}

/-- **Every component of `G` contains at most one cycle:** two cycles in the same component have the same edges. -/
def OneCycle (G : SimpleGraph V) : Prop :=
  ∀ (a b : V) (p : G.Walk a a) (q : G.Walk b b), p.IsCycle → q.IsCycle → G.Reachable a b → ∀ e, e ∈ p.edges ↔ e ∈ q.edges

lemma OneCycle.comap {G : SimpleGraph V} (h : OneCycle G) (f : W → V) (hf : Function.Injective f) : OneCycle (G.comap f) := by
  intro a b p q hp hq hab e
  let φ : G.comap f →g G := ⟨f, fun h => h⟩
  have := h _ _ (p.map φ) (q.map φ) ((SimpleGraph.Walk.map_isCycle_iff_of_injective hf).2 hp) ((SimpleGraph.Walk.map_isCycle_iff_of_injective hf).2 hq) (hab.map φ) (e.map f)
  rw [SimpleGraph.Walk.edges_map, SimpleGraph.Walk.edges_map] at this
  have inj : Function.Injective (Sym2.map f) := Sym2.map.injective hf
  have k : ∀ l : List (Sym2 W), Sym2.map f e ∈ l.map (Sym2.map φ) ↔ e ∈ l := fun l => List.mem_map_of_injective inj
  rwa [k, k] at this

/-- an edge outside a spanning forest closes a cycle -/
lemma cycle_of_edge {G F : SimpleGraph V} (hF : F ≤ G) (hr : F.Reachable = G.Reachable) {u v : V} (h : G.Adj u v) (hn : ¬ F.Adj u v) :
    ∃ p : G.Walk u u, p.IsCycle ∧ s(u, v) ∈ p.edges ∧ ∀ e ∈ p.edges, e = s(u, v) ∨ e ∈ F.edgeSet := by
  classical
  obtain ⟨w⟩ : F.Reachable v u := by rw [hr]; exact h.symm.reachable
  let q := w.toPath
  have hq : ∀ e ∈ (q.1.mapLe hF).edges, e ∈ F.edgeSet := fun e he => by
    rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at he; exact q.1.edges_subset_edgeSet he
  refine ⟨SimpleGraph.Walk.cons h (q.1.mapLe hF), ?_, by simp, fun e he => ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff]
    exact ⟨(SimpleGraph.Walk.mapLe_isPath hF).2 q.2, fun he => hn (hq _ he)⟩
  · rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    exact he.imp id (hq e)

/-- at most as many edges as vertices -/
theorem OneCycle.card_edges_le [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (h : OneCycle G) : G.edgeFinset.card ≤ Fintype.card V := by
  classical
  obtain ⟨F, hF, hac, hr⟩ := SimpleGraph.exists_isAcyclic_reachable_eq_le (G := G)
  have h1 := hac.ncard_edgeSet_add_card_connectedComponent
  have h2 : (G.edgeSet \ F.edgeSet).ncard ≤ Nat.card F.ConnectedComponent := by
    rw [← Set.ncard_univ]
    refine Set.ncard_le_ncard_of_injOn (fun e => F.connectedComponentMk (Quot.out e).1) (fun _ _ => Set.mem_univ _) ?_ (Set.toFinite _)
    intro e he e' he' hee
    have o : ∀ e : Sym2 V, e = s((Quot.out e).1, (Quot.out e).2) := fun e => (Quot.out_eq e).symm
    rw [o e] at he; rw [o e'] at he'
    obtain ⟨p, hp, hp1, hp2⟩ := cycle_of_edge hF hr (u := (Quot.out e).1) (v := (Quot.out e).2) he.1 he.2
    obtain ⟨q, hq, hq1, hq2⟩ := cycle_of_edge hF hr (u := (Quot.out e').1) (v := (Quot.out e').2) he'.1 he'.2
    have hR : G.Reachable (Quot.out e).1 (Quot.out e').1 := by rw [← hr]; exact SimpleGraph.ConnectedComponent.exact hee
    have := hq2 _ ((h _ _ p q hp hq hR _).1 hp1)
    rcases this with h | h
    · rw [o e, o e', h]
    · exact absurd h he.2
  have h3 : (G.edgeSet \ F.edgeSet).ncard + F.edgeSet.ncard = G.edgeSet.ncard :=
    Set.ncard_diff_add_ncard_of_subset (SimpleGraph.edgeSet_mono hF) (Set.toFinite _)
  have h4 : G.edgeSet.ncard = G.edgeFinset.card := by rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [Nat.card_eq_fintype_card (α := V)] at h1
  omega

/-- **If all degrees are at least 2, some component is a cycle.** -/
theorem OneCycle.exists_cycle [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] (h : OneCycle G) (hd : ∀ v, 2 ≤ G.degree v) :
    ∃ m, 3 ≤ m ∧ ∃ f : Fin m → V, Function.Injective f ∧ (∀ i j : Fin m, G.Adj (f i) (f j) ↔ Cyc.con m true i j = true) ∧ ∀ i v, G.Adj (f i) v → ∃ j, v = f j := by
  have hd2 : ∀ v, G.degree v = 2 := by
    have h1 := h.card_edges_le
    have h2 := G.sum_degrees_eq_twice_card_edges
    have h3 : ∑ v : V, G.degree v ≤ ∑ _v : V, 2 := by rw [h2]; simp; omega
    exact fun v => ((Finset.sum_eq_sum_iff_of_le fun v _ => hd v).1 (le_antisymm (Finset.sum_le_sum fun v _ => hd v) h3) v (mem_univ v)).symm
  have hc : G.IsCycles := by
    intro v _
    rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset]; exact hd2 v
  obtain ⟨v⟩ := ‹Nonempty V›
  have hne : (G.neighborSet v).Nonempty := by
    obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).1 (by rw [hd2]; norm_num)
    exact ⟨w, hw⟩
  obtain ⟨p, hp, -⟩ := hc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp (c := G.connectedComponentMk v) rfl hne
  have m3 := hp.three_le_length
  have inj := hp.getVert_injOn'
  have close : p.getVert p.length = p.getVert 0 := by simp
  refine ⟨p.length, m3, fun i => p.getVert i, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext (inj (by show i.val ≤ _; have := i.2; omega) (by show j.val ≤ _; have := j.2; omega) hij)
  have nb : ∀ i < p.length, ∀ w, G.Adj (p.getVert i) w ↔ w = p.getVert (if i + 1 = p.length then 0 else i + 1) ∨ w = p.getVert (if i = 0 then p.length - 1 else i - 1) := by
    intro i hi
    set a := if i + 1 = p.length then 0 else i + 1 with ha
    set b := if i = 0 then p.length - 1 else i - 1 with hb
    have a1 : a ≤ p.length - 1 := by rw [ha]; split_ifs <;> omega
    have b1 : b ≤ p.length - 1 := by rw [hb]; split_ifs <;> omega
    have ab : a ≠ b := by rw [ha, hb]; split_ifs <;> omega
    have Ha : G.Adj (p.getVert i) (p.getVert a) := by
      have := p.adj_getVert_succ hi
      rw [ha]; split_ifs with h
      · rw [h, close] at this; exact this
      · exact this
    have Hb : G.Adj (p.getVert i) (p.getVert b) := by
      rw [hb]; split_ifs with h
      · have := p.adj_getVert_succ (i := p.length - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega), close] at this
        rw [h]; exact this.symm
      · have := p.adj_getVert_succ (i := i - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at this; exact this.symm
    have hne : p.getVert a ≠ p.getVert b := fun h => ab (inj a1 b1 h)
    have e : G.neighborFinset (p.getVert i) = {p.getVert a, p.getVert b} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simpa
      · rw [SimpleGraph.card_neighborFinset_eq_degree, hd2, Finset.card_pair hne]
    intro w
    rw [← SimpleGraph.mem_neighborFinset, e]; simp
  constructor
  · intro i j
    have hi := i.2; have hj := j.2
    rw [nb i hi, Cyc.con_iff]
    have g : ∀ x ≤ p.length - 1, p.getVert j = p.getVert x ↔ j.val = x := fun x hx => ⟨fun h => inj (by show j.val ≤ _; omega) hx h, fun h => by rw [h]⟩
    rw [g _ (by split_ifs <;> omega), g _ (by split_ifs <;> omega)]
    simp only [true_and]
    split_ifs <;> omega
  · intro i w hw
    have hi := i.2
    have l1 : (if i.val + 1 = p.length then 0 else i.val + 1) < p.length := by split_ifs <;> omega
    have l2 : (if i.val = 0 then p.length - 1 else i.val - 1) < p.length := by split_ifs <;> omega
    rcases (nb i hi w).1 hw with h | h
    · exact ⟨⟨_, l1⟩, h⟩
    · exact ⟨⟨_, l2⟩, h⟩
end LapEnergy
#print axioms LapEnergy.OneCycle.exists_cycle
