/- Lower bounds for the trace norm: pinching, reflections, and labelled cycles. -/
import Union
import Examples1
import CycCertData

open Matrix Finset

namespace LapEnergy
variable {V A B : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **Pinching:** two disjoint diagonal blocks. -/
lemma tn_pinch {H : Matrix V V ℝ} (hH : H.IsHermitian) (a : A → V) (b : B → V) (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a i ≠ b j) :
    tn (H.submatrix a a) + tn (H.submatrix b b) ≤ tn H := by
  obtain ⟨R, R', hR, hR', h, e⟩ := tn_exists hH
  have key : ∀ {P : Matrix V V ℝ}, P.PosSemidef → (P.submatrix a a).trace + (P.submatrix b b).trace ≤ P.trace := by
    intro P hP
    have inj : Function.Injective (Sum.elim a b) := ha.sumElim hb hab
    have := Finset.sum_le_univ_sum_of_nonneg (s := univ.map ⟨Sum.elim a b, inj⟩) (f := fun u => P u u) fun u => diag_nn hP u
    rw [Finset.sum_map, Fintype.sum_sum_type] at this
    exact this
  have h1 := tn_le (hR.submatrix a) (hR'.submatrix a) (H := H.submatrix a a) (by rw [← h]; rfl)
  have h2 := tn_le (hR.submatrix b) (hR'.submatrix b) (H := H.submatrix b b) (by rw [← h]; rfl)
  rw [e]; linarith [key hR, key hR']

lemma tn_ge_block {H : Matrix V V ℝ} (hH : H.IsHermitian) (a : A → V) (ha : Function.Injective a) : tn (H.submatrix a a) ≤ tn H := by
  have := tn_pinch hH a (fun x : Fin 0 => x.elim0) ha (fun x => x.elim0) (fun _ x => x.elim0)
  linarith [tn_nonneg (H.submatrix (fun x : Fin 0 => (x.elim0 : V)) (fun x : Fin 0 => (x.elim0 : V)))]

lemma trace_mul_sq {P T : Matrix V V ℝ} (hP : P.PosSemidef) (hT : T.IsHermitian) : 0 ≤ (P * (T * T)).trace := by
  have := hP.conjTranspose_mul_mul_same T
  rw [hT.eq] at this
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact Finset.sum_nonneg fun u _ => diag_nn this u

/-- **Reflections:** if `S` is symmetric and `S² = d² I`, then `tr (H S) ≤ d ‖H‖₁`. -/
lemma tn_refl {H S : Matrix V V ℝ} (hH : H.IsHermitian) (hS : S.IsHermitian) {d : ℝ} (hd : 0 < d) (h2 : S * S = (d ^ 2) • 1) : (H * S).trace ≤ d * tn H := by
  obtain ⟨R, R', hR, hR', h, e⟩ := tn_exists hH
  have key : ∀ (s : ℝ) {P : Matrix V V ℝ}, s ^ 2 = 1 → P.PosSemidef → 0 ≤ (P * (d • (1 : Matrix V V ℝ) + s • S)).trace := by
    intro s P hs hP
    have hh : (d • (1 : Matrix V V ℝ) + s • S).IsHermitian := (smul_one_herm d).add (by
      show (s • S)ᴴ = s • S; rw [Matrix.conjTranspose_smul, hS.eq]; simp)
    have := trace_mul_sq hP hh
    have e2 : (d • (1 : Matrix V V ℝ) + s • S) * (d • (1 : Matrix V V ℝ) + s • S) = (2 * d) • (d • (1 : Matrix V V ℝ) + s • S) := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, h2, smul_smul, smul_add]
      rw [show s * (s * d ^ 2) = d * d by linear_combination d ^ 2 * hs, mul_comm s d]
      module
    rw [e2, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at this
    exact nonneg_of_mul_nonneg_right this (by positivity)
  have p1 := key (-1) (by norm_num) hR
  have p2 := key 1 (by norm_num) hR'
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at p1 p2
  rw [e, ← h, Matrix.sub_mul, Matrix.trace_sub]
  linarith

/-- **Matchings:** an involution whose moved points are joined to their images by entries `-1`. -/
lemma tn_match {H : Matrix V V ℝ} (hH : H.IsHermitian) (σ : V → V) (hσ : ∀ v, σ (σ v) = v) (h1 : ∀ v, σ v ≠ v → H v (σ v) = -1) :
    ∑ v, (if σ v = v then H v v else 1) ≤ tn H := by
  let S : Matrix V V ℝ := Matrix.of fun u v => if σ u = v then (if σ u = u then 1 else -1) else 0
  have hS : S.IsHermitian := by
    ext u v
    simp only [S, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    by_cases h : σ u = v
    · have h' : σ v = u := by rw [← h, hσ]
      by_cases e : u = v
      · subst e; rfl
      · rw [if_pos h', if_pos h, if_neg (by rw [h']; exact e), if_neg (by rw [h]; exact Ne.symm e)]
    · rw [if_neg (fun h' => h (by rw [← h', hσ])), if_neg h]
  have h2 : S * S = ((1 : ℝ) ^ 2) • 1 := by
    ext u v
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ u)]
    · simp only [S, Matrix.of_apply, if_true, hσ, one_pow, one_smul, Matrix.one_apply]
      by_cases e : u = v
      · subst e; by_cases f : σ u = u
        · simp [f]
        · rw [if_neg f, if_pos rfl, if_pos rfl, if_neg (Ne.symm f)]; norm_num
      · simp [e]
    · intro w _ hw; simp only [S, Matrix.of_apply]; rw [if_neg (Ne.symm hw), zero_mul]
    · intro h; exact absurd (mem_univ _) h
  have := tn_refl hH hS one_pos h2
  rw [one_mul] at this
  refine le_trans (le_of_eq ?_) this
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ v)]
  · simp only [S, Matrix.of_apply, hσ, if_true]
    split_ifs with h h' h'
    · rw [h]; ring
    · exact absurd h.symm h'
    · exact absurd h'.symm h
    · rw [h1 v h]; ring
  · intro w _ hw; simp only [S, Matrix.of_apply]
    rw [if_neg (fun h => hw (by rw [← h, hσ])), mul_zero]
  · intro h; exact absurd (mem_univ _) h
end LapEnergy

namespace Cyc
open LapEnergy

/-- `diag p - A` for the path (`cyc = false`) or the cycle on `0, ..., n-1` -/
noncomputable def X (n : ℕ) (cyc : Bool) (p : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (if i = j then p i else 0) - if con n cyc i j then 1 else 0

lemma con_iff {n : ℕ} {cyc : Bool} {i j : ℕ} : con n cyc i j = true ↔ i + 1 = j ∨ j + 1 = i ∨ cyc = true ∧ (i = 0 ∧ j + 1 = n ∨ j = 0 ∧ i + 1 = n) := by
  simp [con]
lemma con_comm (n : ℕ) (cyc : Bool) (i j : ℕ) : con n cyc i j = con n cyc j i := by
  rw [Bool.eq_iff_iff, con_iff, con_iff]; tauto
lemma X_herm (n : ℕ) (cyc : Bool) (p : ℕ → ℝ) : (X n cyc p).IsHermitian := by
  ext i j; simp only [X, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
  rw [con_comm n cyc j i]
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

lemma dot_eq : ∀ (n : ℕ) (l m : List ℤ), l.length ≤ n → dot l m = ∑ i ∈ range n, l.getD i 0 * m.getD i 0
  | n, [], m, _ => by simp [dot]
  | n, a :: l, [], _ => by simp [dot]
  | 0, a :: l, b :: m, h => by simp at h
  | n + 1, a :: l, b :: m, h => by
    rw [Finset.sum_range_succ']
    show a * b + dot l m = _
    rw [dot_eq n l m (by simpa using h)]
    simp [add_comm]
lemma sm_eq (f : ℕ → ℤ) : ∀ n, sm f n = ∑ i ∈ range n, f i
  | 0 => rfl
  | n + 1 => by rw [Finset.sum_range_succ, ← sm_eq f n]; rfl
lemma al_iff (f : ℕ → Bool) : ∀ n, al f n = true ↔ ∀ i < n, f i = true
  | 0 => by simp [al]
  | n + 1 => by
    rw [al, Bool.and_eq_true, al_iff f n]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact h2 i h
      · exact h1
    · intro h; exact ⟨h n (by omega), fun i hi => h i (by omega)⟩

/-- bit pattern as a function -/
def zb (q i : ℕ) : ℝ := if q.testBit i then 1 else 0

lemma okCert_sound {n : ℕ} {cyc : Bool} {t0 t1 : ℤ} {q lo : ℕ} {C : Cert} (h : okCert n cyc t0 t1 q lo C = true) {δ : ℝ} (h1 : (lo : ℝ) ≤ 64 * δ) (h2 : 64 * δ ≤ C.hi) :
    (t0 + t1 * δ : ℝ) ≤ tn (X n cyc fun i => δ + zb q i) := by
  simp only [okCert, Bool.and_eq_true, decide_eq_true_eq, al_iff, sm_eq] at h
  obtain ⟨hd, hS, l1, l2⟩ := h
  have hd : (0 : ℝ) < C.d := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_of_ble_eq_true hd)
  let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (ent C.S i j : ℝ)
  have sym : S.IsHermitian := by
    ext i j; simp only [S, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    exact_mod_cast ((hS j j.2).2 i i.2).1
  have sq : S * S = ((C.d : ℝ) ^ 2) • 1 := by
    ext i j
    have e := ((hS i i.2).2 j j.2).2
    rw [dot_eq n _ _ (Nat.le_of_ble_eq_true (hS i i.2).1)] at e
    have e2 : (S * S) i j = ((∑ k ∈ range n, ent C.S i k * ent C.S j k : ℤ) : ℝ) := by
      rw [Matrix.mul_apply]; push_cast
      rw [← Fin.sum_univ_eq_sum_range (fun k => (ent C.S i k : ℝ) * (ent C.S j k : ℝ)) n]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [S, Matrix.of_apply]
      rw [show ent C.S k j = ent C.S j k from ((hS k k.2).2 j j.2).1]
    rw [e2]
    unfold ent; rw [e]
    by_cases hij : i = j
    · subst hij; simp; ring
    · have : Nat.beq i j = false := by simpa [Nat.beq_eq_true_eq, ← Bool.not_eq_true, Fin.val_inj] using hij
      rw [this]; simp [hij]
  have T := tn_refl (X_herm n cyc fun i => δ + zb q i) sym hd sq
  have tr : (X n cyc (fun i => δ + zb q i) * S).trace = (((∑ i ∈ range n, bif Nat.testBit q i then ent C.S i i else 0) - ∑ i ∈ range n, ∑ j ∈ range n, bif con n cyc i j then ent C.S i j else 0 : ℤ) : ℝ)
      + ((∑ i ∈ range n, ent C.S i i : ℤ) : ℝ) * δ := by
    push_cast
    rw [← Fin.sum_univ_eq_sum_range (fun i => (((bif Nat.testBit q i then ent C.S i i else 0 : ℤ)) : ℝ)) n,
      ← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, (((bif con n cyc i j then ent C.S i j else 0 : ℤ)) : ℝ)) n,
      ← Fin.sum_univ_eq_sum_range (fun i => (ent C.S i i : ℝ)) n, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun j => (((bif con n cyc i j then ent C.S i j else 0 : ℤ)) : ℝ)) n, Matrix.mul_apply]
    have : ∀ k : Fin n, X n cyc (fun i => δ + zb q i) i k * S k i = (if i = k then (δ + zb q i) * ent C.S i i else 0) - (((bif con n cyc i k then ent C.S i k else 0 : ℤ)) : ℝ) := by
      intro k
      simp only [X, S, Matrix.of_apply]
      rw [show ent C.S k i = ent C.S i k from ((hS k k.2).2 i i.2).1]
      by_cases hik : i = k
      · subst hik; cases con n cyc i i <;> simp <;> ring
      · cases con n cyc i k <;> simp [hik]
    rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos (mem_univ _)]
    unfold zb
    cases Nat.testBit q i <;> simp <;> ring
  rw [tr] at T
  have l1 : ((C.d * (64 * t0 + t1 * lo) : ℤ) : ℝ) ≤ ((64 * ((∑ i ∈ range n, bif Nat.testBit q i then ent C.S i i else 0) - ∑ i ∈ range n, ∑ j ∈ range n, bif con n cyc i j then ent C.S i j else 0)
      + (∑ i ∈ range n, ent C.S i i) * lo : ℤ) : ℝ) := by exact_mod_cast l1
  have l2 : ((C.d * (64 * t0 + t1 * C.hi) : ℤ) : ℝ) ≤ ((64 * ((∑ i ∈ range n, bif Nat.testBit q i then ent C.S i i else 0) - ∑ i ∈ range n, ∑ j ∈ range n, bif con n cyc i j then ent C.S i j else 0)
      + (∑ i ∈ range n, ent C.S i i) * C.hi : ℤ) : ℝ) := by exact_mod_cast l2
  rw [Int.cast_mul, Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_mul] at l1 l2
  generalize ((((∑ i ∈ range n, bif Nat.testBit q i then ent C.S i i else 0) - ∑ i ∈ range n, ∑ j ∈ range n, bif con n cyc i j then ent C.S i j else 0 : ℤ)) : ℝ) = a at *
  generalize (((∑ i ∈ range n, ent C.S i i : ℤ)) : ℝ) = b at *
  push_cast at l1 l2
  refine le_of_mul_le_mul_left ?_ hd
  refine le_trans ?_ T
  -- linear in δ
  rcases le_total 0 (b - C.d * t1) with hs | hs
  · nlinarith [mul_nonneg hs (sub_nonneg.2 h1)]
  · nlinarith [mul_nonneg (neg_nonneg.2 hs) (sub_nonneg.2 h2)]

lemma okList_sound {n : ℕ} {cyc : Bool} {t0 t1 : ℤ} {q : ℕ} : ∀ {l : List Cert} {lo : ℕ}, okList n cyc t0 t1 q lo l = true → ∀ {δ : ℝ}, (lo : ℝ) ≤ 64 * δ → δ < 1 →
    (t0 + t1 * δ : ℝ) ≤ tn (X n cyc fun i => δ + zb q i)
  | [], lo, h, δ, h1, h2 => by
    have : 64 ≤ lo := Nat.le_of_ble_eq_true h
    have : (64 : ℝ) ≤ lo := by exact_mod_cast this
    linarith
  | C :: l, lo, h, δ, h1, h2 => by
    simp only [okList, Bool.and_eq_true] at h
    rcases le_total (64 * δ) C.hi with hc | hc
    · exact okCert_sound h.1 h1 hc
    · exact okList_sound h.2 hc h2

lemma okRange_sound {n : ℕ} {cyc : Bool} {t0 t1 : ℤ} : ∀ {l : List (List Cert)} {q0 : ℕ}, okRange n cyc t0 t1 q0 l = true → ∀ q, q0 ≤ q → q < q0 + l.length →
    ∀ {δ : ℝ}, 0 ≤ δ → δ < 1 → (t0 + t1 * δ : ℝ) ≤ tn (X n cyc fun i => δ + zb q i)
  | [], q0, _, q, h1, h2, _, _, _ => by simp at h2; omega
  | l :: r, q0, h, q, h1, h2, δ, d0, d1 => by
    simp only [okRange, Bool.and_eq_true] at h
    rcases h1.eq_or_lt with rfl | h1
    · exact okList_sound h.1 (by simpa using d0) d1
    · exact okRange_sound h.2 q h1 (by simp at h2; omega) d0 d1
end Cyc
#print axioms Cyc.okRange_sound
