/- LE ≥ (28/19) τ: accounting of lost edges and the induction (Theorem S). -/
import Univ3

open Finset Matrix
open LapEnergy

universe u

namespace Edge3

/-- `B(p_u) eps_u`, `eps_u = 1 + p_u y - d_u y` -/
noncomputable def pn {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ) (y : ℝ) (u : V) : ℝ :=
  pen (p u) * (1 + p u * y - G.degree u * y)

/-- The statement (S) for one graph, with `y = 1/c`: there is an independent set `I` with
`a (|V| - |I|) + a (1-y) tr p - (1 - 7y) ∑ B(p_u) eps_u ≤ tr M`. -/
def Claim3 (y : ℝ) {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ) (M : Matrix V V ℝ) : Prop :=
  ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧
    14 / 19 * ((Fintype.card V : ℝ) - I.card) + 14 / 19 * (1 - y) * ∑ u, p u - (1 - 7 * y) * ∑ u, pn G p y u ≤ M.trace

lemma degree_comap {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (x : {u // u ∈ S}) : (G.comap (Subtype.val : {u // u ∈ S} → V)).degree x + (G.neighborFinset x \ S).card = G.degree x := by
  have h1 : ((G.comap (Subtype.val : {u // u ∈ S} → V)).neighborFinset x).map (Function.Embedding.subtype _)
      = G.neighborFinset x ∩ S := by
    ext w
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj, Function.Embedding.subtype_apply, mem_inter]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨ha, a.2⟩
    · rintro ⟨a, b⟩; exact ⟨⟨w, b⟩, a, rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map (Function.Embedding.subtype _), h1]
  exact Finset.card_inter_add_card_sdiff _ _

/-- the step from the graph induced on `S` to `G`; the edges between `S` and the rest are lost -/
lemma Claim3.step {y : ℝ} {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {p : V → ℝ}
    {M : Matrix V V ℝ} (S J : Finset V) {M' : Matrix {u // u ∈ S} {u // u ∈ S} ℝ}
    (hc : Claim3 y (G.comap (Subtype.val : {u // u ∈ S} → V)) (fun u => p u) M')
    (hJ : G.IsIndepSet (J : Set V)) (hd : Disjoint J S) (hJS : ∀ x ∈ J, ∀ y ∈ S, ¬ G.Adj x y)
    (h : M'.trace + 14 / 19 * ((Fintype.card V : ℝ) - S.card - J.card) + 14 / 19 * (1 - y) * (∑ u, p u - ∑ u ∈ S, p u)
      - (1 - 7 * y) * (∑ u, pn G p y u - ∑ u ∈ S, pn G p y u)
      + (1 - 7 * y) * y * ∑ u ∈ S, pen (p u) * ((G.neighborFinset u \ S).card : ℝ) ≤ M.trace) :
    Claim3 y G p M := by
  obtain ⟨I, hI, hb⟩ := hc
  obtain ⟨I', h1, h2⟩ := lift_indep S J hJ hd hJS hI
  refine ⟨I', h1, ?_⟩
  rw [h2]; push_cast
  have e : ∑ u : {u // u ∈ S}, p u = ∑ u ∈ S, p u := Finset.sum_coe_sort S p
  have e2 : ∑ u : {u // u ∈ S}, pn (G.comap (Subtype.val : {u // u ∈ S} → V)) (fun u => p u) y u
      = ∑ u ∈ S, pn G p y u + y * ∑ u ∈ S, pen (p u) * ((G.neighborFinset u \ S).card : ℝ) := by
    rw [← Finset.sum_coe_sort S, ← Finset.sum_coe_sort S, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hdg := degree_comap G S u
    have : (G.degree (u : V) : ℝ) = (G.comap (Subtype.val : {u // u ∈ S} → V)).degree u + ((G.neighborFinset u \ S).card : ℝ) := by
      exact_mod_cast hdg.symm
    unfold pn; rw [this]; ring
  rw [e, e2, Fintype.card_coe] at hb
  linarith

set_option maxHeartbeats 1000000 in
/-- **Theorem S** (given the settled pairs of cells), `y = 1/c`, `c ≥ 7`. -/
theorem univS (hR : AllOk) {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1 / 7) (k : ℕ) : ∀ (V : Type u) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ), Fintype.card V = k → (∀ v, (G.degree v : ℝ) * y ≤ 1 + p v * y) →
    ∀ M N : Matrix V V ℝ, Pair G p M N → Claim3 y G p M := by
  have hs : 0 ≤ 1 - 7 * y := by linarith
  have hsy : 0 ≤ (1 - 7 * y) * y := mul_nonneg hs hy.le
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro V _ _ G _ p hk hp M N h
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨∅, by simp, by simp [Matrix.trace]⟩
  have pn0 : ∀ u, 0 ≤ pn G p y u := fun u => mul_nonneg (pen_nonneg _) (by linarith [hp u])
  -- the induction hypothesis for an induced subgraph
  have IH : ∀ (S : Finset V), S.card < Fintype.card V → ∀ (M' N' : Matrix {u // u ∈ S} {u // u ∈ S} ℝ),
      Pair (G.comap (Subtype.val : {u // u ∈ S} → V)) (fun u => p u) M' N' →
      Claim3 y (G.comap (Subtype.val : {u // u ∈ S} → V)) (fun u => p u) M' := by
    intro S hS M' N' h'
    refine ih _ (by rw [← hk]; exact hS) _ _ _ (Fintype.card_coe S) (fun v => ?_) M' N' h'
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hy.le) (hp v)
    have := degree_comap G S v
    exact_mod_cast (by omega : (G.comap (Subtype.val : {u // u ∈ S} → V)).degree v ≤ G.degree v)
  have er : ∀ (x : V) (f : V → ℝ), ∑ u, f u = f x + ∑ u ∈ univ.erase x, f u := fun x f =>
    (Finset.add_sum_erase _ f (mem_univ x)).symm
  have ce : ∀ x : V, ((univ.erase x).card : ℝ) = Fintype.card V - 1 := fun x => by
    rw [Finset.card_erase_of_mem (mem_univ x), Finset.card_univ, Nat.cast_sub Fintype.card_pos]; simp
  have cl : ∀ x : V, (univ.erase x).card < Fintype.card V := fun x => by
    rw [Finset.card_erase_of_mem (mem_univ x), Finset.card_univ]
    exact Nat.sub_lt Fintype.card_pos one_pos
  -- the edges lost by deleting one vertex
  have lost1 : ∀ x : V, ∑ u ∈ univ.erase x, pen (p u) * ((G.neighborFinset u \ univ.erase x).card : ℝ) ≤ 7 / 50 * G.degree x := by
    intro x
    have s1 : ∀ u ∈ univ.erase x, pen (p u) * ((G.neighborFinset u \ univ.erase x).card : ℝ) ≤ if u ∈ G.neighborFinset x then 7 / 50 else 0 := by
      intro u _
      by_cases hux : G.Adj x u
      · have : G.neighborFinset u \ univ.erase x = {x} := by
          ext w; simp only [mem_sdiff, SimpleGraph.mem_neighborFinset, mem_erase, mem_univ, and_true, not_not, mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hux.symm, h⟩⟩
        rw [this, if_pos (by simpa using hux)]; simp; linarith [pen_le (p u)]
      · have : G.neighborFinset u \ univ.erase x = ∅ := by
          ext w; simp only [mem_sdiff, SimpleGraph.mem_neighborFinset, mem_erase, mem_univ, and_true, not_not, Finset.notMem_empty, iff_false]
          rintro ⟨h1, rfl⟩; exact hux h1.symm
        rw [this]; simp; split_ifs <;> norm_num
    refine (Finset.sum_le_sum s1).trans ((Finset.sum_le_univ_sum_of_nonneg fun w => by split_ifs <;> norm_num).trans (le_of_eq ?_))
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]; ring
  -- (i) an isolated vertex
  by_cases h1 : ∃ x, G.degree x = 0
  · obtain ⟨x, hx⟩ := h1
    obtain ⟨M', N', h', ht⟩ := h.del (univ.erase x)
    refine (IH _ (cl x) M' N' h').step _ {x} (by simp) (by simp) ?_ ?_
    · intro a ha w _ hadj
      rw [Finset.mem_singleton.1 ha] at hadj
      have : 0 < G.degree x := (G.degree_pos_iff_exists_adj x).2 ⟨w, hadj⟩
      omega
    · have m0 := h.M0 x
      have n0 := h.N0 x
      have hd := h.diag x
      have l1 := lost1 x
      rw [hx] at l1; push_cast at l1; rw [mul_zero] at l1
      have l1 := mul_le_mul_of_nonneg_left l1 hsy
      have e1 : M.trace = M x x + ∑ u ∈ univ.erase x, M u u := er x fun u => M u u
      rw [e1, er x p, er x (pn G p y), ce x, Finset.card_singleton]; push_cast
      have : 14 / 19 * (1 - y) * p x ≤ M x x := by
        rcases le_total 0 (p x) with h0 | h0
        · nlinarith [mul_nonneg h0 hy.le]
        · nlinarith [mul_nonneg (show 0 ≤ -p x by linarith) (show 0 ≤ 1 - y by linarith)]
      have := mul_nonneg hs (pn0 x)
      linarith
  push Not at h1
  -- (ii) peeling
  by_cases h2 : ∃ x, 14 / 19 + (1 - 7 * y) * (G.degree x * y) * (7 / 50) < gg G p M y x
  · obtain ⟨x, hx⟩ := h2
    obtain ⟨M', N', h', ht⟩ := h.del (univ.erase x)
    refine (IH _ (cl x) M' N' h').step _ ∅ (by simp) (by simp) (by simp) ?_
    have l1 := mul_le_mul_of_nonneg_left (lost1 x) hsy
    have e1 : M.trace = M x x + ∑ u ∈ univ.erase x, M u u := er x fun u => M u u
    rw [e1, er x p, er x (pn G p y), ce x, Finset.card_empty]; push_cast
    unfold gg at hx
    have : (1 - 7 * y) * (1 + p x * y - G.degree x * y) * pen (p x) = (1 - 7 * y) * pn G p y x := by unfold pn; ring
    linarith
  push Not at h2
  have rg := fun u => ranges (θ := G.degree u * y) (h.M0 u) (h.N0 u) (h.diag u) hy.le hy' (hp u) (h2 u)
  -- (iii) a component K_2
  by_cases h3 : ∃ x w, G.Adj x w ∧ G.degree x = 1 ∧ G.degree w = 1
  · obtain ⟨x, w, hxw, dx, dw⟩ := h3
    have only : ∀ {a b : V}, G.Adj a b → G.degree a = 1 → ∀ c, G.Adj a c → c = b := by
      intro a b hab da c hac
      obtain ⟨z, hz, hu⟩ := G.degree_eq_one_iff_existsUnique_adj.1 da
      rw [hu c hac, hu b hab]
    set S := (univ.erase x).erase w with hS
    have hwx : w ∈ univ.erase x := by simp [hxw.ne']
    obtain ⟨M', N', h', ht⟩ := h.del S
    have e2 : ∀ f : V → ℝ, ∑ u, f u = f x + f w + ∑ u ∈ S, f u := fun f => by
      rw [er x f, ← Finset.add_sum_erase _ f hwx]; ring
    have cS : (S.card : ℝ) = Fintype.card V - 2 := by
      have := e2 fun _ => 1
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at this; linarith
    have cS' : S.card < Fintype.card V := by
      have : (S.card : ℝ) < Fintype.card V := by linarith
      exact_mod_cast this
    refine (IH _ cS' M' N' h').step _ {x} (by simp) (by simp [hS]) ?_ ?_
    · intro a ha z hz hadj
      rw [Finset.mem_singleton.1 ha] at hadj
      have := only hxw dx z hadj
      simp [hS, this] at hz
    · have l0 : ∑ u ∈ S, pen (p u) * ((G.neighborFinset u \ S).card : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        have hu : u ≠ w ∧ u ≠ x := by simpa [hS] using hu
        have : G.neighborFinset u \ S = ∅ := by
          ext c; simp only [mem_sdiff, SimpleGraph.mem_neighborFinset, hS, mem_erase, mem_univ, and_true, Finset.notMem_empty, iff_false]
          rintro ⟨a1, a2⟩
          by_cases c1 : c = w
          · subst c1; exact hu.2 (only hxw.symm dw u a1.symm)
          · by_cases c2 : c = x
            · subst c2; exact hu.1 (only hxw dx u a1.symm)
            · exact a2 ⟨c1, c2⟩
        rw [this]; simp
      have e1 : M.trace = M x x + M w w + ∑ u ∈ S, M u u := e2 fun u => M u u
      rw [e1, e2 p, e2 (pn G p y), cS, l0, Finset.card_singleton]; push_cast
      have K := lemmaK2 (p := p x) (q := p w) (y := y) (Φ := M x x + M w w) (by linarith [(rg x).1]) (by linarith [(rg w).1])
        (rg x).2.1 (rg w).2.1 hy.le hy' (by linarith [h.diag x, h.diag w, h.N0 x, h.N0 w])
        (by have := h.edge_trace hxw (c := 0) (s := 1) (by norm_num); linarith)
        (by have := h.edge_trace hxw (c := 8 / 17) (s := 15 / 17) (by norm_num); linarith)
        (by have := h.edge_trace hxw (c := -8 / 17) (s := 15 / 17) (by norm_num); linarith)
      have px : pn G p y x = pen (p x) * (1 + p x * y - y) := by unfold pn; rw [dx]; push_cast; ring
      have pw : pn G p y w = pen (p w) * (1 + p w * y - y) := by unfold pn; rw [dw]; push_cast; ring
      rw [px, pw]
      linarith
  push Not at h3
  -- (iv) some T_v is nonnegative
  have dpos : ∀ u, 0 < G.degree u := fun u => Nat.pos_of_ne_zero (h1 u)
  obtain ⟨v, hv⟩ := exists_T3 hR hy hy' h dpos hp (fun a b hab hc => h3 a b hab hc.1 hc.2) h2
  obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).1 (dpos v)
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
  · have l0 : ∑ u ∈ far G v, pen (p u) * ((G.neighborFinset u \ far G v).card : ℝ)
        = ∑ u ∈ far G v, pen (p u) * ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu : u ≠ v ∧ ¬ G.Adj v u := by simpa [far] using hu
      congr 3
      ext c; simp only [far, mem_sdiff, mem_inter, SimpleGraph.mem_neighborFinset, mem_filter, mem_univ, true_and, not_and, not_not]
      constructor
      · rintro ⟨a1, a2⟩
        refine ⟨a1, a2 ?_⟩
        rintro rfl; exact hu.2 a1.symm
      · rintro ⟨a1, a2⟩; exact ⟨a1, fun _ => a2⟩
    have e1 : M.trace = M v v + ∑ u ∈ G.neighborFinset v, M u u + ∑ u ∈ far G v, M u u := split_sum G v fun u => M u u
    rw [e1, split_sum G v p, split_sum G v (pn G p y), hcard, Finset.card_singleton, l0]; push_cast
    have g1 : ∀ u, gg G p M y u = M u u - 14 / 19 * (1 - y) * p u + (1 - 7 * y) * pn G p y u := fun u => by
      unfold gg pn; ring
    simp only [g1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hv
    linarith
end Edge3
#print axioms Edge3.univS
