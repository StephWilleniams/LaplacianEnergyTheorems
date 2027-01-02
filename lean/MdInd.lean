/- Bounded maximum degree: the induction, and the theorem for one cell of a certificate. -/
import MdReal

open Finset Matrix
open Kron LapEnergy

universe u

namespace Md
open Edge2 (InI Claim Claim.step)
open Bdg (apR muR nuR GR kaR laR qR rR eR comap_deg_le)
open Bds (CK)

lemma dot_eq : ∀ (n : ℕ) (l m : List ℤ), l.length ≤ n → dot l m = ∑ i ∈ range n, l.getD i 0 * m.getD i 0
  | n, [], m, _ => by simp [dot]
  | n, a :: l, [], _ => by simp [dot]
  | 0, a :: l, b :: m, h => by simp at h
  | n + 1, a :: l, b :: m, h => by
    rw [Finset.sum_range_succ']
    show a * b + dot l m = _
    rw [dot_eq n l m (by simpa using h)]
    simp [add_comm]

/-- If all degrees are at least 2 and all `G_v < a`, then some `T_v ≥ 0`. -/
lemma exists_T {S : Cell} {Δ : ℕ} (hs : Good S Δ) {c : ℝ} (sc : SC S Δ c) (c1 : (S.c0 / S.Cd : ℝ) ≤ c) (c2 : c ≤ S.c1 / S.Cd) {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : V → ℕ} {M N : Matrix V V ℝ} (h : Pair G (fun u => (k u : ℝ) - c) M N)
    (hd : ∀ u, 2 ≤ G.degree u) (hk : ∀ u, G.degree u ≤ k u ∧ k u ≤ Δ) (hG : ∀ u, M u u - S.br c * ((k u : ℝ) - c) < S.ar) :
    ∃ v, 0 ≤ (M v v - S.br c * ((k v : ℝ) - c)) + ∑ u ∈ G.neighborFinset v, (M u u - S.br c * ((k u : ℝ) - c))
      + (∑ w ∈ far G v, M v w ^ 2) / max (M v v) (N v v) - S.ar * G.degree v := by
  have a0 := sc.a0
  have b0 := sc.b0
  have b1 := sc.b1
  have q : (0 : ℝ) < S.Q := by exact_mod_cast sc.Q0
  have u0 : (0 : ℝ) < S.U := by exact_mod_cast sc.U0
  choose τ hτ hτk hτd using fun u => sc.ex (k u) (hk u).2 (G.degree u) (hk u).1 (hd u)
  have hp : ∀ u, (τ u).p c = (k u : ℝ) - c := fun u => by unfold Ty.p; rw [hτk]
  have hdg : ∀ u, ((τ u).d : ℝ) = G.degree u := fun u => by rw [hτd]
  set m : V → ℝ := fun u => min (M u u) (N u u) with hm
  have m0 : ∀ u, 0 ≤ m u := fun u => le_min (h.M0 u) (h.N0 u)
  have sg : ∀ u, if (S.cell (τ u)).pos then 0 ≤ (τ u).p c else (τ u).p c ≤ 0 := fun u => (sc.ty _ (hτ u)).1
  have st : ∀ u, M u u = muR (S.cell (τ u)) ((τ u).p c) (m u) ∧ N u u = nuR (S.cell (τ u)) ((τ u).p c) (m u) ∧ max (M u u) (N u u) = m u + apR (S.cell (τ u)) ((τ u).p c) ∧
      M u u - S.br c * (τ u).p c = GR (S.br c) (S.cell (τ u)) ((τ u).p c) (m u) := by
    intro u
    have h1 : M u u - N u u = (τ u).p c := by rw [hp]; exact h.diag u
    have sg := sg u
    unfold muR nuR apR GR
    split_ifs at sg ⊢
    · have e : m u = N u u := min_eq_right (by linarith)
      rw [e, max_eq_left (by linarith)]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · have e : m u = M u u := min_eq_left (by linarith)
      rw [e, max_eq_right (by linarith)]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hG' : ∀ u, GR (S.br c) (S.cell (τ u)) ((τ u).p c) (m u) < S.ar := fun u => by rw [← (st u).2.2.2, hp]; exact hG u
  have mc : ∀ u, m u < (τ u).cap / S.U := fun u => by
    have h1 := (sc.ty _ (hτ u)).2.2.2.2.2.1
    have h2 := hG' u
    unfold GR at h1 h2; linarith
  have cap0 : ∀ u, 0 < (τ u).cap := fun u => by
    have : (0 : ℝ) < (τ u).cap / S.U := (m0 u).trans_lt (mc u)
    have : (0 : ℝ) < (τ u).cap := by rwa [lt_div_iff₀ u0, zero_mul] at this
    exact_mod_cast this
  have Mb : ∀ u, M u u ≤ 2 := fun u => by
    have g := hG' u
    rw [← (st u).2.2.2] at g
    rcases ((sc.ty _ (hτ u)).2.2.2.2.2.2 (cap0 u)).2 with h1 | ⟨h0, h1⟩
    · linarith
    · have n0 := h.N0 u
      have e : M u u - N u u = (τ u).p c := by rw [hp]; exact h.diag u
      have := mul_nonneg b0 n0
      have : (1 - S.br c) * M u u ≤ (1 - S.br c) * 2 := by rw [← e] at g; linarith
      exact le_of_mul_le_mul_left this (by linarith)
  have Nb : ∀ u, N u u ≤ 3 / 2 := fun u => by
    have g := hG' u
    rw [← (st u).2.2.2] at g
    have e : M u u - N u u = (τ u).p c := by rw [hp]; exact h.diag u
    have := ((sc.ty _ (hτ u)).2.2.2.2.2.2 (cap0 u)).1
    linarith
  -- the kernel
  let L := ∑ u, (τ u).om.length
  have hL : ∀ u, (τ u).om.length ≤ L := fun u => Finset.single_le_sum (f := fun u => (τ u).om.length) (fun _ _ => Nat.zero_le _) (mem_univ u)
  have kq : (0 : ℝ) < S.kq := by exact_mod_cast sc.kq
  let K : Matrix V V ℝ := Matrix.of fun u v => ∑ i : Fin L, (fun _ => (S.kq : ℝ) / S.Q) i * (fun (i : Fin L) u => (((τ u).om.getD i 0 : ℤ) : ℝ)) i u * (fun (i : Fin L) u => (((τ u).om.getD i 0 : ℤ) : ℝ)) i v
  have hK : K.PosSemidef := posSemidef_gram (V := V) (fun _ : Fin L => (S.kq : ℝ) / S.Q) (fun _ => by positivity) (fun (i : Fin L) u => (((τ u).om.getD i 0 : ℤ) : ℝ))
  have hKe : ∀ u v, K u v = S.Kr (τ u) (τ v) := fun u v => by
    show ∑ i : Fin L, (S.kq : ℝ) / S.Q * (((τ u).om.getD i 0 : ℤ) : ℝ) * (((τ v).om.getD i 0 : ℤ) : ℝ) = ((S.kq * dot (τ u).om (τ v).om : ℤ) : ℝ) / S.Q
    rw [dot_eq L _ _ (hL u), Fin.sum_univ_eq_sum_range (fun i => (S.kq : ℝ) / S.Q * (((τ u).om.getD i 0 : ℤ) : ℝ) * (((τ v).om.getD i 0 : ℤ) : ℝ)) L]
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hS := h.schur (fun u => by have := hd u; omega) hK
  have Dp : ∀ u, 0 < m u + apR (S.cell (τ u)) ((τ u).p c) := fun u => by
    obtain ⟨w', hw'⟩ := (G.degree_pos_iff_exists_adj u).1 (by have := hd u; omega)
    rw [← (st u).2.2.1]; exact h.D_pos hw'
  let E : V → V → ℝ := fun u v => eR S.ar (S.br c) S.Q (S.cell (τ u)) ((τ u).p c) (m u) (G.degree u) (G.degree v) (M v v) (N v v) ((τ v).p c) (-M u v)
  -- the edge inequality
  let Sc : V → V → ℝ := fun u v => K u u * M u u * ((k u : ℝ) - c) * (M u u + N u u) / G.degree u + K u u * N u u * ((-M u v) * (1 + M u v)) - K u v * (-M u v) ^ 3
  have hE : ∀ u, ∀ v ∈ G.neighborFinset u, 0 ≤ (E u v - Sc u v) + (E v u - Sc v u) := by
    intro u v huv
    have huv : G.Adj u v := by simpa using huv
    have mM := minor h.hM u v
    have mN := minor h.hN u v
    rw [h.adj huv] at mN
    have t1 : (-M u v) ^ 2 ≤ 2 ^ 2 := by
      have := mul_le_mul (Mb u) (Mb v) (h.M0 v) (by norm_num)
      linarith
    have t2 : (1 + M u v) ^ 2 ≤ (3 / 2) ^ 2 := by
      have := mul_le_mul (Nb u) (Nb v) (h.N0 v) (by norm_num)
      linarith
    have t2' := (abs_le.1 (abs_le_of_sq_le_sq t2 (by norm_num))).2
    have := EI hs sc c1 c2 (hτ u) (hτ v) (cap0 u) (cap0 v) (m := m u) (m' := m v) (t := -M u v)
      ⟨Dp u, Dp v, m0 u, m0 v, (mc u).le, (mc v).le, by linarith, (abs_le.1 (abs_le_of_sq_le_sq t1 (by norm_num))).2,
        by rw [← (st u).1, ← (st v).1]; linarith, by rw [← (st u).2.1, ← (st v).2.1]; linarith, (hG' u).le, (hG' v).le⟩
    rw [← (st u).1, ← (st v).1, ← (st u).2.1, ← (st v).2.1, hdg, hdg] at this
    have e : E v u = eR S.ar (S.br c) S.Q (S.cell (τ v)) ((τ v).p c) (m v) (G.degree v) (G.degree u) (M u u) (N u u) ((τ u).p c) (-M u v) := by
      show eR S.ar (S.br c) S.Q (S.cell (τ v)) ((τ v).p c) (m v) (G.degree v) (G.degree u) (M u u) (N u u) ((τ u).p c) (-M v u) = _
      rw [h.Mc v u]
    have kk : K v u = K u v := by simp only [K, Matrix.of_apply]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    simp only [Sc]
    rw [h.Mc v u, kk, hKe u v, hKe u u, hKe v v, ← hp u, ← hp v]
    unfold CK at this
    refine this.trans (le_of_eq ?_)
    simp only [E]
    ring
  have hEsum : 0 ≤ ∑ u, ∑ v ∈ G.neighborFinset u, E u v := by
    have h1 := Finset.sum_nonneg fun u (_ : u ∈ (univ : Finset V)) => Finset.sum_nonneg (hE u)
    have h2 := sum_adj_comm G E
    have h3 := sum_adj_comm G Sc
    have h4 : 0 ≤ ∑ u, ∑ v ∈ G.neighborFinset u, Sc u v := hS
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1
    linarith
  -- sum at each vertex
  have hV : ∀ u, ∑ v ∈ G.neighborFinset u, E u v
      ≤ (G.degree u + 1) * (M u u - S.br c * ((k u : ℝ) - c)) - S.ar * G.degree u + (∑ w ∈ far G u, M u w ^ 2) / max (M u u) (N u u) := by
    intro u
    obtain ⟨-, -, t3, t4, t5, -⟩ := sc.ty _ (hτ u)
    have ka1 : kaR S.Q (S.cell (τ u)) ((k u : ℝ) - c) ≤ 1 := by unfold kaR Cell.cell; simp only; push_cast; rw [zero_mul, add_zero, div_le_one q]; exact t3
    have la0 : 0 ≤ laR S.Q (S.cell (τ u)) ((k u : ℝ) - c) (m u) := by
      unfold laR Cell.cell; simp only; push_cast; refine div_nonneg ?_ q.le
      rw [zero_mul, add_zero]
      have hc : (0 : ℝ) < (τ u).cap / S.U := (m0 u).trans_lt (mc u)
      refine nonneg_of_mul_nonneg_right (a := ((τ u).cap / S.U : ℝ)) ?_ hc
      have := mul_nonneg t4 (sub_nonneg.2 (mc u).le)
      have := mul_nonneg t5 (m0 u)
      linarith
    have z : qR S.Q (S.cell (τ u)) ((k u : ℝ) - c) (m u) = 0 ∧ rR S.Q (S.cell (τ u)) ((k u : ℝ) - c) = 0 := by unfold qR rR Cell.cell; simp
    have := Bdg.vertex_sum h u (by have := hd u; omega) S.ar (S.br c) S.Q (S.cell (τ u)) (m u) (m0 u) (by rw [← hp]; exact (st u).1) (by rw [← hp]; exact (st u).2.1)
      (by rw [← hp]; exact sg u) (by rw [← hp]; exact Dp u) ka1 la0 z.1.ge z.2.ge (fun _ => z.2)
    rw [← hp, (st u).2.2.1, (st u).2.2.2]
    simp only [← hp] at this
    exact this
  have hsum := Finset.sum_le_sum fun u (_ : u ∈ (univ : Finset V)) => hV u
  by_contra hcon
  push Not at hcon
  have hneg := Finset.sum_lt_sum_of_nonempty (univ_nonempty (α := V)) fun v _ => hcon v
  have e : ∑ v, ((M v v - S.br c * ((k v : ℝ) - c)) + ∑ u ∈ G.neighborFinset v, (M u u - S.br c * ((k u : ℝ) - c))
      + (∑ w ∈ far G v, M v w ^ 2) / max (M v v) (N v v) - S.ar * G.degree v)
      = ∑ u, ((G.degree u + 1) * (M u u - S.br c * ((k u : ℝ) - c)) - S.ar * G.degree u + (∑ w ∈ far G u, M u w ^ 2) / max (M u u) (N u u)) := by
    have h2 := sum_adj_comm G fun u _ => M u u - S.br c * ((k u : ℝ) - c)
    simp only [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul] at h2
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, add_mul, one_mul] at h2 ⊢
    linarith
  rw [e] at hneg
  simp only [Finset.sum_const_zero] at hneg
  linarith

/-- **The inequality (N)**: for labels `k` with `deg v ≤ k v ≤ Δ` and `p = k - c`, `tr (diagonal p - A)^+ ≥ a τ + b tr p`. -/
theorem ind {S₀ : Cell} {Δ : ℕ} (hs : Good S₀ Δ) {c : ℝ} (c1 : (S₀.c0 / S₀.Cd : ℝ) ≤ c) (c2 : c ≤ S₀.c1 / S₀.Cd) (n : ℕ) : ∀ (V : Type u) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ), Fintype.card V = n → (∀ u, G.degree u ≤ k u ∧ k u ≤ Δ) →
    ∀ M N : Matrix V V ℝ, Pair G (fun u => (k u : ℝ) - c) M N → Claim S₀.ar (S₀.br c) G (fun u => (k u : ℝ) - c) M := by
  have sc := sc_of_good hs c1 c2
  have b0 := sc.b0
  have b1 := sc.b1
  have a0 := sc.a0
  obtain ⟨a, ha⟩ : ∃ a, a = S₀.ar := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = S₀.br c := ⟨_, rfl⟩
  rw [← ha, ← hb]
  rw [← hb] at b0 b1
  rw [← ha] at a0
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ G _ k hk hkd M N h
  obtain ⟨p, hp⟩ : ∃ p : V → ℝ, p = fun u => (k u : ℝ) - c := ⟨_, rfl⟩
  rw [← hp] at h ⊢
  have hp' : ∀ u, p u = (k u : ℝ) - c := fun u => by rw [hp]
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨∅, by simp, by simp [Matrix.trace]⟩
  have IH : ∀ (S : Finset V), S.card < Fintype.card V → ∀ (M' N' : Matrix {u // u ∈ S} {u // u ∈ S} ℝ),
      Pair (G.comap (Subtype.val : {u // u ∈ S} → V)) (fun u => p u) M' N' →
      Claim a b (G.comap (Subtype.val : {u // u ∈ S} → V)) (fun u => p u) M' := by
    intro S hS M' N' h'
    have e : (fun u : {u // u ∈ S} => p u) = fun u : {u // u ∈ S} => ((k u : ℕ) : ℝ) - c := by rw [hp]
    rw [e] at h' ⊢
    exact ih _ (by rw [← hk]; exact hS) _ _ (fun u : {u // u ∈ S} => k u) (Fintype.card_coe S) (fun v => ⟨(comap_deg_le G S v).trans (hkd v).1, (hkd v).2⟩) M' N' h'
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
    · intro y hy z _ hadj
      rw [Finset.mem_singleton.1 hy] at hadj
      have : 0 < G.degree x := (G.degree_pos_iff_exists_adj x).2 ⟨z, hadj⟩
      omega
    · have m0 := h.M0 x
      have n0 := h.N0 x
      have hd := h.diag x
      have e1 : M.trace = M x x + ∑ u ∈ univ.erase x, M u u := er x fun u => M u u
      rw [e1, er x p, ce x, Finset.card_singleton]; push_cast
      have : b * p x ≤ M x x := by
        rcases le_total 0 (p x) with h0 | h0 <;> nlinarith
      linarith
  push Not at h1
  -- (ii) a vertex with large G_x
  by_cases h2 : ∃ x, a ≤ M x x - b * p x
  · obtain ⟨x, hx⟩ := h2
    obtain ⟨M', N', h', ht⟩ := h.del (univ.erase x)
    refine (IH _ (cl x) M' N' h').step _ ∅ (by simp) (by simp) (by simp) ?_
    have e1 : M.trace = M x x + ∑ u ∈ univ.erase x, M u u := er x fun u => M u u
    rw [e1, er x p, ce x, Finset.card_empty]; push_cast
    linarith
  push Not at h2
  -- (iii) a vertex of degree 1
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
    · intro w hw z hz hadj
      rw [Finset.mem_singleton.1 hw] at hadj
      have := huniq z hadj
      simp [hS, this] at hz
    · have e1 : M.trace = M x x + M y y + ∑ u ∈ S, M u u := e2 fun u => M u u
      rw [e1, e2 p, cS, Finset.card_singleton]; push_cast
      suffices a + b * (p x + p y) ≤ M x x + M y y by linarith
      have mx := h.M0 x; have my := h.M0 y; have nx := h.N0 x; have ny := h.N0 y
      have d1 := h.diag x; have d2 := h.diag y
      have kx : 0 < k x := by have := (hkd x).1; omega
      have ky : 0 < k y := by
        have := (hkd y).1
        have : 0 < G.degree y := (G.degree_pos_iff_exists_adj y).2 ⟨x, hy.symm⟩
        omega
      have key : ∀ x y : V, G.Adj x y → 0 < k x → k x ≤ k y → a + b * (p x + p y) ≤ M x x + M y y := by
        intro x y hxy kx kxy
        have mx := h.M0 x; have my := h.M0 y; have nx := h.N0 x; have ny := h.N0 y
        have d1 := h.diag x; have d2 := h.diag y
        have K := sc.k2 (k x) (k y - k x) kx (by have := (hkd y).2; omega)
        rw [← ha, ← hb] at K
        have e : ((k y - k x : ℕ) : ℝ) = k y - k x := by push_cast [Nat.cast_sub kxy]; ring
        have e2 : p x + p y = k x + (k x + ((k y - k x : ℕ) : ℝ)) - 2 * c := by rw [e, hp', hp']; ring
        rw [← e2] at K
        rcases K with K | K | K
        · linarith
        · linarith
        · set R := √(4 + ((k y - k x : ℕ) : ℝ) ^ 2) with hR
          have R2 : R ^ 2 = 4 + ((k y - k x : ℕ) : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
          have R0 : 0 < R := Real.sqrt_pos.2 (by positivity)
          have hxy' : p x - p y = -((k y - k x : ℕ) : ℝ) := by rw [e, hp', hp']; ring
          have := h.edge_trace hxy (c := (p x - p y) / R) (s := 2 / R) (by rw [hxy', div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity), R2]; ring)
          have e3 : (p x - p y) / R * (p x - p y) + 2 * (2 / R) = R := by
            rw [hxy']; field_simp; rw [R2]; ring
          have e4 : p x + p y + (p x - p y) / R * (p x - p y) + 2 * (2 / R) = p x + p y + R := by linarith
          rw [e4] at this
          have e5 : (k x + (k x + ((k y - k x : ℕ) : ℝ))) / 2 - c + R / 2 = (p x + p y + R) / 2 := by rw [e2]; ring
          rw [e5] at K; linarith
      rcases le_total (k x) (k y) with h0 | h0
      · exact key x y hy kx h0
      · have := key y x hy.symm ky h0; linarith
  push Not at h3
  -- (iv) all degrees are at least 2
  obtain ⟨v, hv⟩ := exists_T hs sc c1 c2 (by rw [← hp]; exact h) (fun u => by have := h1 u; have := h3 u; omega) hkd (fun u => by rw [← ha, ← hb, ← hp']; exact h2 u)
  simp only [← ha, ← hb, ← hp'] at hv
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
  · intro x hx z hz hadj
    rw [Finset.mem_singleton.1 hx] at hadj
    simp only [far, mem_filter, mem_univ, true_and] at hz
    exact hz.2 hadj
  · have e1 : M.trace = M v v + ∑ u ∈ G.neighborFinset v, M u u + ∑ u ∈ far G v, M u u := split_sum G v fun u => M u u
    rw [e1, split_sum G v p, hcard, Finset.card_singleton]; push_cast
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hv
    linarith

/-- A cell of a certificate proves `LE(G) ≥ 2a τ(G)` for all graphs of maximum degree at most `Δ` whose mean degree lies in the cell. -/
theorem lapEnergy_of_good {S : Cell} {Δ : ℕ} (hs : Good S Δ) {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : ∀ v, G.degree v ≤ Δ)
    (c1 : (S.c0 / S.Cd : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (c2 : 2 * (G.edgeFinset.card : ℝ) / Fintype.card V ≤ S.c1 / S.Cd) :
    2 * (S.a / S.Q) * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  obtain ⟨M, N, hM, hN, hMN, hX, tM, tN, -⟩ := parts (G.isHermitian_lapMatrix ℝ) (2 * (G.edgeFinset.card : ℝ) / Fintype.card V)
  have hX2 : M - N = diagonal (fun u => (G.degree u : ℝ) - 2 * (G.edgeFinset.card : ℝ) / Fintype.card V) - G.adjMatrix ℝ := by
    rw [hX]; ext a b
    by_cases h : a = b <;> simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, h]
  obtain ⟨I, hI, h⟩ := ind hs c1 c2 _ V G (fun u => G.degree u) rfl (fun u => ⟨le_refl _, hΔ u⟩) M N ⟨hM, hN, hMN, hX2⟩
  have hα : (I.card : ℝ) ≤ G.indepNum := by exact_mod_cast hI.card_le_indepNum
  have htr : M.trace - N.trace = 0 := by
    rw [← Matrix.trace_sub, hX2, Matrix.trace_sub, Matrix.trace_diagonal, sum_shift G]; simp
  rw [sum_shift G] at h
  have : lapEnergy G = M.trace + N.trace := by
    rw [tM, tN, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => abs_split _ _
  rw [this]
  have := mul_le_mul_of_nonneg_left hα (sc_of_good hs c1 c2).a0.le
  show 2 * S.ar * _ ≤ _
  linarith
end Md
#print axioms Md.lapEnergy_of_good
