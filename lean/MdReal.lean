/- Bounded maximum degree: the edge inequality (EI) in mathematical form, and what the static conditions of a certificate say. -/
import BdsInd
import MdSound

open Finset
open Kron

namespace Md
open Edge2 (InI)
open Bdg (apR muR nuR GR kaR laR qR rR eR alR Tree)
open Bds (CK CK_symm)

/-- the multipliers of a type in the form used for bounded mean degree (`eR` of BdReal.lean, with `q = r = 0`) -/
def Cell.cell (S : Cell) (x : Ty) : Bdg.Cell := ⟨false, S.pos x, 0, 0, 0, 0, 0, 0, x.ka, 0, x.l0, 0, x.l1, 0, 0, 0, 0, 0, 0⟩
noncomputable def Cell.ar (S : Cell) : ℝ := S.a / S.Q
noncomputable def Cell.br (S : Cell) (c : ℝ) : ℝ := (S.B0 + S.B1 * c) / S.Q
noncomputable def Cell.Kr (S : Cell) (x y : Ty) : ℝ := S.K x y / S.Q
/-- diagonal entry -/
def Ty.p (x : Ty) (c : ℝ) : ℝ := x.k - c

lemma side_eq (S : Cell) (x : Ty) (c m : ℝ) (hQ : (S.Q : ℝ) ≠ 0) :
    let s := side rops (S.pos x) (Int.ofNat x.k) (Int.ofNat S.Q) S.B0 S.B1 x.l0 x.l1 c 1 m 1
    s.mu = muR (S.cell x) (x.p c) m ∧ s.nu = nuR (S.cell x) (x.p c) m ∧ s.th = m + apR (S.cell x) (x.p c) ∧ s.G = S.Q * GR (S.br c) (S.cell x) (x.p c) m ∧
      s.P = x.p c ∧ s.V = muR (S.cell x) (x.p c) m * x.p c * (muR (S.cell x) (x.p c) m + nuR (S.cell x) (x.p c) m) ∧ s.la = S.Q * laR S.Q (S.cell x) (x.p c) m ∧ s.m = m := by
  have hb : S.Q * S.br c = S.B0 + S.B1 * c := by unfold Cell.br; field_simp
  have hl : S.Q * laR S.Q (S.cell x) (x.p c) m = x.l0 + x.l1 * m := by unfold laR Cell.cell; simp only; push_cast; field_simp; ring
  rw [hl]
  generalize S.br c = b at hb
  unfold side Cell.cell apR muR nuR GR Ty.p
  cases S.pos x <;> simp only [Bool.cond_true, Bool.cond_false, rops, if_true, if_false, Bool.false_eq_true, Int.ofNat_eq_natCast, Int.cast_natCast] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | trivial
      | ring1
      | linear_combination ((x.k : ℝ) - c) * hb

set_option maxHeartbeats 2000000 in
lemma FT_eq (S : Cell) (x y : Ty) (c m m' t y1 y2 y3 y4 y5 y6 : ℝ) (hQ : (S.Q : ℝ) ≠ 0) (hu : m + apR (S.cell x) (x.p c) ≠ 0) (hv : m' + apR (S.cell y) (y.p c) ≠ 0)
    (hd : (x.d : ℝ) ≠ 0) (hd' : (y.d : ℝ) ≠ 0) :
    FT S x y c m m' t y1 y2 y3 y4 y5 y6 = (x.d * y.d * S.Q : ℝ) * (4096 * ((m + apR (S.cell x) (x.p c)) * (m' + apR (S.cell y) (y.p c)) *
      (eR S.ar (S.br c) S.Q (S.cell x) (x.p c) m x.d y.d (muR (S.cell y) (y.p c) m') (nuR (S.cell y) (y.p c) m') (y.p c) t
        + eR S.ar (S.br c) S.Q (S.cell y) (y.p c) m' y.d x.d (muR (S.cell x) (x.p c) m) (nuR (S.cell x) (x.p c) m) (x.p c) t
        - CK (S.Kr x x) (S.Kr y y) (S.Kr x y) (muR (S.cell x) (x.p c) m) (nuR (S.cell x) (x.p c) m) (x.p c) (muR (S.cell y) (y.p c) m') (nuR (S.cell y) (y.p c) m') (y.p c) x.d y.d t))
      - (y1 + y5 * ((m + apR (S.cell x) (x.p c)) * (m' + apR (S.cell y) (y.p c)))) * (muR (S.cell x) (x.p c) m * muR (S.cell y) (y.p c) m' - t ^ 2)
      - (y2 + y6 * ((m + apR (S.cell x) (x.p c)) * (m' + apR (S.cell y) (y.p c)))) * (nuR (S.cell x) (x.p c) m * nuR (S.cell y) (y.p c) m' - (1 - t) ^ 2)
      - y3 * (S.ar - GR (S.br c) (S.cell x) (x.p c) m) - y4 * (S.ar - GR (S.br c) (S.cell y) (y.p c) m')) := by
  have e1 := Bdg.eR_mul S.ar (S.br c) S.Q (S.cell x) (x.p c) m x.d y.d (muR (S.cell y) (y.p c) m') (nuR (S.cell y) (y.p c) m') (y.p c) t hu hd
  have e2 := Bdg.eR_mul S.ar (S.br c) S.Q (S.cell y) (y.p c) m' y.d x.d (muR (S.cell x) (x.p c) m) (nuR (S.cell x) (x.p c) m) (x.p c) t hv hd'
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := side_eq S x c m hQ
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := side_eq S y c m' hQ
  have k1 : (x.ka : ℝ) = S.Q * kaR S.Q (S.cell x) (x.p c) := by unfold kaR Cell.cell; simp only; push_cast; field_simp; ring
  have k2 : (y.ka : ℝ) = S.Q * kaR S.Q (S.cell y) (y.p c) := by unfold kaR Cell.cell; simp only; push_cast; field_simp; ring
  have ha : (S.a : ℝ) = S.Q * S.ar := by unfold Cell.ar; field_simp
  have c1 : (S.K x x : ℝ) = S.Q * S.Kr x x := by unfold Cell.Kr; field_simp
  have c2 : (S.K y y : ℝ) = S.Q * S.Kr y y := by unfold Cell.Kr; field_simp
  have c3 : (S.K x y : ℝ) = S.Q * S.Kr x y := by unfold Cell.Kr; field_simp
  have z : ∀ (x : Ty) (p m : ℝ), qR S.Q (S.cell x) p m = 0 ∧ rR S.Q (S.cell x) p = 0 := fun x p m => by unfold qR rR Cell.cell; simp
  unfold alR at e1 e2
  rw [(z x _ m).1, (z x _ m).2] at e1
  rw [(z y _ m').1, (z y _ m').2] at e2
  simp only [zero_mul, mul_zero, add_zero, sub_zero] at e1 e2
  unfold FT F1 Fall F
  simp only [a1, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5, b6, b7, b8]
  simp only [rops, Int.ofNat_eq_natCast]
  push_cast
  rw [k1, k2, ha, c1, c2, c3]
  unfold CK
  generalize eR S.ar (S.br c) S.Q (S.cell x) (x.p c) m x.d y.d (muR (S.cell y) (y.p c) m') (nuR (S.cell y) (y.p c) m') (y.p c) t = E1 at *
  generalize eR S.ar (S.br c) S.Q (S.cell y) (y.p c) m' y.d x.d (muR (S.cell x) (x.p c) m) (nuR (S.cell x) (x.p c) m) (x.p c) t = E2 at *
  generalize S.ar = a at *
  generalize GR (S.br c) (S.cell x) (x.p c) m = G at *
  generalize GR (S.br c) (S.cell y) (y.p c) m' = G' at *
  generalize laR S.Q (S.cell x) (x.p c) m = la at *
  generalize laR S.Q (S.cell y) (y.p c) m' = la' at *
  generalize kaR S.Q (S.cell x) (x.p c) = ka at *
  generalize kaR S.Q (S.cell y) (y.p c) = ka' at *
  generalize muR (S.cell x) (x.p c) m = mu at *
  generalize muR (S.cell y) (y.p c) m' = mu' at *
  generalize nuR (S.cell x) (x.p c) m = nu at *
  generalize nuR (S.cell y) (y.p c) m' = nu' at *
  generalize m + apR (S.cell x) (x.p c) = T at *
  generalize m' + apR (S.cell y) (y.p c) = T' at *
  generalize S.Kr x x = K1 at *
  generalize S.Kr y y = K2 at *
  generalize S.Kr x y = K3 at *
  generalize x.p c = p at *
  generalize y.p c = p' at *
  generalize (x.d : ℝ) = d at *
  generalize (y.d : ℝ) = d' at *
  generalize (S.Q : ℝ) = Q at *
  field_simp
  linear_combination (-(4096 * d' * T')) * e1 + (-(4096 * d * T)) * e2

/-! ### The static conditions -/

lemma qn_sound {f0 f1 f2 l h : ℚ} (H : qn f0 f1 f2 l h = true) {c : ℝ} (h1 : (l : ℝ) ≤ c) (h2 : c ≤ h) (hlh : l < h) : 0 ≤ (f0 + f1 * c + f2 * c ^ 2 : ℝ) := by
  simp only [qn, Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨a1, a2, a3⟩ := H
  have a1 : (0 : ℝ) ≤ f0 + f1 * l + f2 * l * l := by exact_mod_cast a1
  have a2 : (0 : ℝ) ≤ 2 * f0 + f1 * (l + h) + 2 * f2 * l * h := by exact_mod_cast a2
  have a3 : (0 : ℝ) ≤ f0 + f1 * h + f2 * h * h := by exact_mod_cast a3
  have hl : (0 : ℝ) < h - l := by have : (l : ℝ) < h := by exact_mod_cast hlh
                                  linarith
  have x1 := mul_nonneg a1 (sq_nonneg ((h : ℝ) - c))
  have x2 := mul_nonneg a2 (mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h1))
  have x3 := mul_nonneg a3 (sq_nonneg (c - (l : ℝ)))
  refine nonneg_of_mul_nonneg_right (a := ((h : ℝ) - l) ^ 2) ?_ (by positivity)
  linarith

lemma root_le (j : ℕ) : ((root j : ℚ) : ℝ) ≤ if j ≤ 3 then √(4 + (j : ℝ) ^ 2) / 2 else ((root j : ℚ) : ℝ) := by
  split_ifs with h
  · rw [le_div_iff₀ (by norm_num)]
    refine Real.le_sqrt_of_sq_le ?_
    rcases j with _ | _ | _ | _ | j
    · norm_num [root]
    · norm_num [root]
    · norm_num [root]
    · norm_num [root]
    · omega
  · exact le_refl _

lemma k2_sound {a β0 β1 : ℚ} {s j : ℕ} : ∀ (n : ℕ) {l h : ℚ}, l < h → k2 a β0 β1 s j n l h = true → ∀ {c : ℝ}, (l : ℝ) ≤ c → c ≤ h →
    (a + (β0 + β1 * c) * (s - 2 * c) ≤ (0 : ℝ) ∨ a + (β0 + β1 * c) * (s - 2 * c) ≤ (s - 2 * c : ℝ) ∨ a + (β0 + β1 * c) * (s - 2 * c) ≤ (s / 2 - c + root j : ℝ))
  | 0, _, _, _, H, _, _, _ => by simp [k2] at H
  | n + 1, l, h, hlh, H, c, h1, h2 => by
    simp only [k2, Bool.or_eq_true, Bool.and_eq_true] at H
    rcases H with H | H | H | ⟨H, H'⟩
    · left; have := qn_sound H h1 h2 hlh; push_cast at this; linarith
    · right; left; have := qn_sound H h1 h2 hlh; push_cast at this; linarith
    · right; right; have := qn_sound H h1 h2 hlh; push_cast at this; linarith
    · rcases le_total c (((l + h) / 2 : ℚ) : ℝ) with hc | hc
      · exact k2_sound n (by linarith) H h1 hc
      · exact k2_sound n (by linarith) H' hc h2

/-- what the static conditions say at a point `c` of the cell -/
structure SC (S : Cell) (Δ : ℕ) (c : ℝ) : Prop where
  Cd0 : 0 < S.Cd
  Q0 : 0 < S.Q
  U0 : 0 < S.U
  W0 : 0 < S.W
  kq : 0 < S.kq
  c01 : S.c0 < S.c1
  a0 : 0 < S.ar
  b0 : 0 ≤ S.br c
  b1 : S.br c ≤ 1
  ex : ∀ k ≤ Δ, ∀ d ≤ k, 2 ≤ d → ∃ t ∈ S.ty, t.k = k ∧ t.d = d
  ty : ∀ t ∈ S.ty, (if S.pos t then 0 ≤ t.p c else t.p c ≤ 0) ∧ 0 < t.d ∧ (t.ka : ℝ) ≤ S.Q ∧ (0 : ℝ) ≤ t.l0 ∧ (0 : ℝ) ≤ t.l0 + t.l1 * (t.cap / S.U) ∧
    S.ar ≤ GR (S.br c) (S.cell t) (t.p c) (t.cap / S.U) ∧ (0 < t.cap → S.ar - (1 - S.br c) * t.p c ≤ 3 / 2 ∧ (S.ar + S.br c * t.p c ≤ 2 ∨ (S.pos t = true ∧ S.ar ≤ 2 * (1 - S.br c))))
  k2 : ∀ k j, 0 < k → k + j ≤ Δ → (S.ar + S.br c * (k + (k + j) - 2 * c) ≤ (0 : ℝ) ∨ S.ar + S.br c * (k + (k + j) - 2 * c) ≤ (k + (k + j) - 2 * c : ℝ) ∨
    S.ar + S.br c * (k + (k + j) - 2 * c) ≤ ((k + (k + j)) / 2 - c + √(4 + (j : ℝ) ^ 2) / 2 : ℝ))

lemma sc_of_good {S : Cell} {Δ : ℕ} (hs : Good S Δ) {c : ℝ} (h1 : (S.c0 / S.Cd : ℝ) ≤ c) (h2 : c ≤ S.c1 / S.Cd) : SC S Δ c := by
  have H := hs.st
  simp only [static, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.mem_range, List.any_eq_true] at H
  obtain ⟨⟨p1, p2, p3, p4, p5, p6, p7, p8⟩, b0, b1, ty, ex, kk⟩ := H
  have cd : (0 : ℝ) < S.Cd := by exact_mod_cast p1
  have q : (0 : ℝ) < S.Q := by exact_mod_cast p2
  have u : (0 : ℝ) < S.U := by exact_mod_cast p3
  have l : ((S.l : ℚ) : ℝ) ≤ c := by unfold Cell.l; push_cast; exact h1
  have h : c ≤ ((S.h : ℚ) : ℝ) := by unfold Cell.h; push_cast; exact h2
  have lh : S.l < S.h := by
    unfold Cell.l Cell.h
    have : (0 : ℚ) < S.Cd := by exact_mod_cast p1
    exact div_lt_div_of_pos_right (by exact_mod_cast p7) this
  have ea : ((S.a' : ℚ) : ℝ) = S.ar := by unfold Cell.a' Cell.ar; push_cast; rfl
  have eb : ((S.β0 : ℚ) : ℝ) + ((S.β1 : ℚ) : ℝ) * c = S.br c := by unfold Cell.β0 Cell.β1 Cell.br; push_cast; field_simp
  refine ⟨p1, p2, p3, p4, p5, p7, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Cell.ar; have : (0 : ℝ) < S.a := by exact_mod_cast p8
    positivity
  · have := qn_sound b0 l h lh; push_cast at this; linarith
  · have := qn_sound b1 l h lh; push_cast at this; linarith
  · intro k hk d hd h2
    rcases ex k (by omega) d (by omega) with h | h
    · omega
    · exact h
  · intro t ht
    have H := ty t ht
    simp only [tyOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at H
    obtain ⟨sg, cap, d2, ka, l0, l1, G, T⟩ := H
    have hp : S.pos t = true → 0 ≤ t.p c := fun hp => by
      have : S.c1 ≤ t.k * S.Cd := by simpa [Cell.pos] using hp
      have : (S.c1 : ℝ) ≤ t.k * S.Cd := by exact_mod_cast this
      unfold Ty.p; rw [sub_nonneg]; refine h2.trans ?_; rwa [div_le_iff₀ cd]
    refine ⟨?_, by omega, by exact_mod_cast ka, by exact_mod_cast l0, ?_, ?_, ?_⟩
    · split_ifs with h0
      · exact hp h0
      · have : (t.k * S.Cd : ℤ) ≤ S.c0 := sg.resolve_left h0
        have : (t.k * S.Cd : ℝ) ≤ S.c0 := by exact_mod_cast this
        unfold Ty.p; rw [sub_nonpos]; refine le_trans ?_ h1; rwa [le_div_iff₀ cd]
    · have : (0 : ℝ) ≤ t.l0 * S.U + t.l1 * t.cap := by exact_mod_cast l1
      have e : (t.l0 + t.l1 * (t.cap / S.U) : ℝ) = (t.l0 * S.U + t.l1 * t.cap) / S.U := by field_simp
      rw [e]; positivity
    · unfold GR Cell.cell Ty.p
      simp only
      split_ifs with h0
      · simp only [h0, Bool.cond_true] at G
        have := qn_sound G l h lh; push_cast at this; rw [ea] at this; rw [← eb]; linarith
      · simp only [h0, Bool.cond_false] at G
        have := qn_sound G l h lh; push_cast at this; rw [ea] at this; rw [← eb]; linarith
    · intro hc
      have T := T.resolve_left (by omega)
      unfold Ty.p
      constructor
      · have := qn_sound T.1 l h lh; push_cast at this; rw [ea] at this; rw [← eb]; linarith
      · rcases T.2 with T | ⟨h0, T⟩
        · left; have := qn_sound T l h lh; push_cast at this; rw [ea] at this; rw [← eb]; linarith
        · right; refine ⟨h0, ?_⟩; have := qn_sound T l h lh; push_cast at this; rw [ea] at this; rw [← eb]; linarith
  · intro k j hk hj
    have := (kk k (by omega) j (by omega)).resolve_left (by omega)
    have := k2_sound 26 lh this l h
    rw [ea, eb] at this
    have r := root_le j
    rw [if_pos (by have := hs.Δ4; omega)] at r
    push_cast at this
    rcases this with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by linarith))

/-! ### The edge inequality -/

lemma okRow_sound {S : Cell} {x : Ty} : ∀ {l : List Ty} {ts : List Tree}, okRow S x l ts = true → ∀ y ∈ l, ∃ T, okPair S x y T = true
  | [], _, _, y, hy => by simp at hy
  | _ :: _, [], h, _, _ => by simp [okRow] at h
  | z :: l, t :: ts, h, y, hy => by
    simp only [okRow, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨t, h.1⟩
    · exact okRow_sound h.2 y hy

lemma okAll_sound {S : Cell} : ∀ {l : List Ty} {ts : List (List Tree)}, okAll S l ts = true → ∀ x ∈ l, ∀ y ∈ l, (∃ T, okPair S x y T = true) ∨ ∃ T, okPair S y x T = true
  | [], _, _, y, hy => by simp at hy
  | _ :: _, [], h, _, _ => by simp [okAll] at h
  | z :: l, t :: ts, h, x, hx => fun y hy => by
    simp only [okAll, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with e | hx'
    · rw [e]; exact Or.inl (okRow_sound h.1 y hy)
    · rcases List.mem_cons.1 hy with e | hy'
      · rw [e]; exact Or.inr (okRow_sound h.1 x (List.mem_cons_of_mem _ hx'))
      · exact okAll_sound h.2 x hx' y hy'

/-- the conditions on an edge between vertices of the types `x`, `y` -/
structure Edg (S : Cell) (c : ℝ) (x y : Ty) (m m' t : ℝ) : Prop where
  Du : 0 < m + apR (S.cell x) (x.p c)
  Dv : 0 < m' + apR (S.cell y) (y.p c)
  m0 : 0 ≤ m
  m0' : 0 ≤ m'
  m1 : m ≤ x.cap / S.U
  m1' : m' ≤ y.cap / S.U
  t1 : -(1 / 2) ≤ t
  t2 : t ≤ 2
  h1 : t ^ 2 ≤ muR (S.cell x) (x.p c) m * muR (S.cell y) (y.p c) m'
  h2 : (1 - t) ^ 2 ≤ nuR (S.cell x) (x.p c) m * nuR (S.cell y) (y.p c) m'
  g : GR (S.br c) (S.cell x) (x.p c) m ≤ S.ar
  g' : GR (S.br c) (S.cell y) (y.p c) m' ≤ S.ar

lemma Edg.symm {S : Cell} {c : ℝ} {x y : Ty} {m m' t : ℝ} (h : Edg S c x y m m' t) : Edg S c y x m' m t :=
  ⟨h.Dv, h.Du, h.m0', h.m0, h.m1', h.m1, h.t1, h.t2, by rw [mul_comm]; exact h.h1, by rw [mul_comm]; exact h.h2, h.g', h.g⟩

/-- **(EI)** -/
lemma EI {S : Cell} {Δ : ℕ} (hs : Good S Δ) {c : ℝ} (sc : SC S Δ c) (h1 : (S.c0 / S.Cd : ℝ) ≤ c) (h2 : c ≤ S.c1 / S.Cd) {x y : Ty} (hx : x ∈ S.ty) (hy : y ∈ S.ty) (cx : 0 < x.cap) (cy : 0 < y.cap)
    {m m' t : ℝ} (he : Edg S c x y m m' t) :
    0 ≤ eR S.ar (S.br c) S.Q (S.cell x) (x.p c) m x.d y.d (muR (S.cell y) (y.p c) m') (nuR (S.cell y) (y.p c) m') (y.p c) t
        + eR S.ar (S.br c) S.Q (S.cell y) (y.p c) m' y.d x.d (muR (S.cell x) (x.p c) m) (nuR (S.cell x) (x.p c) m) (x.p c) t
        - CK (S.Kr x x) (S.Kr y y) (S.Kr x y) (muR (S.cell x) (x.p c) m) (nuR (S.cell x) (x.p c) m) (x.p c) (muR (S.cell y) (y.p c) m') (nuR (S.cell y) (y.p c) m') (y.p c) x.d y.d t := by
  have cd : (0 : ℝ) < S.Cd := by exact_mod_cast sc.Cd0
  have q : (0 : ℝ) < S.Q := by exact_mod_cast sc.Q0
  have u : (0 : ℝ) < S.U := by exact_mod_cast sc.U0
  have key : ∀ x y : Ty, x ∈ S.ty → y ∈ S.ty → 0 < x.cap → 0 < y.cap → (∃ T, okPair S x y T = true) → ∀ m m' : ℝ, Edg S c x y m m' t →
      0 ≤ eR S.ar (S.br c) S.Q (S.cell x) (x.p c) m x.d y.d (muR (S.cell y) (y.p c) m') (nuR (S.cell y) (y.p c) m') (y.p c) t
        + eR S.ar (S.br c) S.Q (S.cell y) (y.p c) m' y.d x.d (muR (S.cell x) (x.p c) m) (nuR (S.cell x) (x.p c) m) (x.p c) t
        - CK (S.Kr x x) (S.Kr y y) (S.Kr x y) (muR (S.cell x) (x.p c) m) (nuR (S.cell x) (x.p c) m) (x.p c) (muR (S.cell y) (y.p c) m') (nuR (S.cell y) (y.p c) m') (y.p c) x.d y.d t := by
    rintro x y hx hy cx cy ⟨T, hT⟩ m m' he
    have dx : (0 : ℝ) < x.d := by exact_mod_cast (sc.ty x hx).2.1
    have dy : (0 : ℝ) < y.d := by exact_mod_cast (sc.ty y hy).2.1
    obtain ⟨y1, y2, y3, y4, y5, y6, p1, p2, p3, p4, p5, p6, hF⟩ := chk_sound sc.W0 T hT ⟨sc.Cd0, sc.c01⟩ ⟨sc.U0, cx⟩ ⟨sc.U0, cy⟩ ⟨by decide, by decide⟩
      (x0 := c) (x1 := m) (x2 := m') (x3 := t) ⟨(div_le_iff₀ cd).1 h1, (le_div_iff₀ cd).1 h2⟩
      ⟨by simpa using mul_nonneg he.m0 u.le, (le_div_iff₀ u).1 he.m1⟩ ⟨by simpa using mul_nonneg he.m0' u.le, (le_div_iff₀ u).1 he.m1'⟩
      ⟨by have := he.t1; push_cast; linarith, by have := he.t2; push_cast; linarith⟩
    rw [FT_eq _ _ _ _ _ _ _ _ _ _ _ _ _ q.ne' he.Du.ne' he.Dv.ne' dx.ne' dy.ne'] at hF
    have hF := nonneg_of_mul_nonneg_right hF (by positivity)
    have DD := mul_pos he.Du he.Dv
    have z1 := mul_nonneg (add_nonneg p1 (mul_nonneg p5 DD.le)) (sub_nonneg.2 he.h1)
    have z2 := mul_nonneg (add_nonneg p2 (mul_nonneg p6 DD.le)) (sub_nonneg.2 he.h2)
    have z3 := mul_nonneg p3 (sub_nonneg.2 he.g)
    have z4 := mul_nonneg p4 (sub_nonneg.2 he.g')
    refine nonneg_of_mul_nonneg_right (a := 4096 * ((m + apR (S.cell x) (x.p c)) * (m' + apR (S.cell y) (y.p c)))) ?_ (by positivity)
    linarith
  have mem : ∀ z ∈ S.ty, 0 < z.cap → z ∈ S.act := fun z hz h => by simp [Cell.act, hz, h]
  obtain ⟨ts, hts⟩ := hs.ok
  rcases okAll_sound hts x (mem x hx cx) y (mem y hy cy) with h | h
  · exact key x y hx hy cx cy h m m' he
  · have := key y x hy hx cy cx h m' m he.symm
    have dc : ∀ l m : List ℤ, dot l m = dot m l := by
      intro l; induction l with
      | nil => intro m; cases m <;> rfl
      | cons a l ih => intro m; cases m with
        | nil => rfl
        | cons b m => show a * b + dot l m = b * a + dot m l; rw [ih, mul_comm]
    rw [CK_symm, show S.Kr y x = S.Kr x y by unfold Cell.Kr Cell.K; rw [dc]] at this
    linarith
end Md
