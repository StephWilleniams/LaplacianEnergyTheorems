/- Triangle-free graphs: what a certificate says, the edge inequality for all degrees, and the induction. -/
import TfInd

open Finset Matrix
open Kron LapEnergy

universe u

namespace Tf
open Edge2 (InI Claim Claim.step)

/-- a state of degree `d` in a cell -/
structure InC (S : Cert) (C : Cell) (p m : ℝ) : Prop where
  p0 : (C.p0 : ℝ) ≤ p * S.Pd
  p1 : p * S.Pd ≤ C.p1
  m0 : 0 ≤ m
  m1 : m * S.U ≤ C.m1

/-- the constants -/
structure Cst (S : Cert) : Prop where
  Q0 : 0 < S.R.Q
  Pd0 : 0 < S.Pd
  U0 : 0 < S.U
  W0 : 0 < S.W
  tD0 : 0 < S.tD
  b0 : 0 < S.R.br
  ab : S.R.ar = 2 * S.R.br
  b1 : S.R.br < 1 / 2
  PM : S.R.PMr * (1 - S.R.br) = S.R.ar
  PN : S.R.PNr = 2
  tN : S.R.PMr * S.tD ≤ S.tN
  PM2 : S.R.PMr ≤ 2

lemma cst_of_static {S : Cert} {top : ℕ} (h : static S top = true) : Cst S ∧ ∀ C ∈ S.cells, cellOK S C = true := by
  simp only [static, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, h13, -⟩ := h
  have Q : (0 : ℝ) < S.R.Q := by exact_mod_cast h1
  have e7 : (S.R.a : ℝ) = 2 * S.R.b := by exact_mod_cast h7
  have e8 : (2 : ℝ) * S.R.b < S.R.Q := by exact_mod_cast h8
  have e9 : (S.R.PM : ℝ) * (S.R.Q - S.R.b) = S.R.a * S.R.Q := by exact_mod_cast h9
  have e10 : (S.R.PN : ℝ) = 2 * S.R.Q := by exact_mod_cast h10
  have e11 : (S.R.PM : ℝ) * S.tD ≤ S.tN * S.R.Q := by exact_mod_cast h11
  have e12 : (S.R.PM : ℝ) ≤ 2 * S.R.Q := by exact_mod_cast h12
  refine ⟨⟨h1, h2, h3, h4, h5, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun C hC => List.all_eq_true.1 h13 C hC⟩
  · unfold Par.br; have : (0 : ℝ) < S.R.b := by exact_mod_cast h6
    positivity
  · unfold Par.ar Par.br; rw [e7]; ring
  · unfold Par.br; rw [div_lt_iff₀ Q]; linarith
  · unfold Par.PMr Par.br Par.ar; field_simp; linarith
  · unfold Par.PNr; rw [e10]; field_simp
  · unfold Par.PMr; rw [div_mul_eq_mul_div, div_le_iff₀ Q]; exact e11
  · unfold Par.PMr; rw [div_le_iff₀ Q]; exact e12

/-- signs of the multipliers -/
structure Sg (g : Mul) : Prop where
  k1 : g.k ≤ g.w
  l0 : 0 ≤ g.l
  q0 : 0 ≤ g.q
  r0 : 0 ≤ g.r
  L0 : 0 ≤ g.L
  M0 : 0 ≤ g.M
  Y0 : 0 ≤ g.Y
  Z0 : 0 ≤ g.Z
  w0 : 0 < g.w

lemma lin_nn {f0 f1 l h x P : ℝ} (hP : 0 < P) (h1 : l ≤ x * P) (h2 : x * P ≤ h) (hl : 0 ≤ f0 * P + f1 * l) (hh : 0 ≤ f0 * P + f1 * h) : 0 ≤ f0 + f1 * x := by
  refine nonneg_of_mul_nonneg_left (b := P) ?_ hP
  rcases le_total 0 f1 with h0 | h0
  · have := mul_le_mul_of_nonneg_left h1 h0; linarith
  · have := mul_le_mul_of_nonpos_left h2 h0; linarith

lemma sg_of_cell {S : Cert} (hc : Cst S) {C : Cell} (h : cellOK S C = true) {p m : ℝ} (hi : InC S C p m) :
    Sg (C.mul S.R p m) ∧ (if C.pos then 0 ≤ p else p ≤ 0) ∧ C.p0 < C.p1 ∧ 0 < C.m1 ∧
      (C.inf = true → (C.mul S.R p m).Y = 0 ∧ (C.mul S.R p m).Z = 0 ∧ C.ds = [C.ds.headD 0, 0] ∧ 0 < C.ds.headD 0) ∧ (C.inf = false → 0 ∉ C.ds) := by
  simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, sg, ⟨k1, k2, k3, k4, r1, r2⟩, ⟨l1, l2, l3, l4, q1, q2, q3, q4⟩, inf⟩ := h
  have Q : (0 : ℝ) < S.R.Q := by exact_mod_cast hc.Q0
  have P : (0 : ℝ) < S.Pd := by exact_mod_cast hc.Pd0
  have U : (0 : ℝ) < S.U := by exact_mod_cast hc.U0
  have cs := fun {x : ℤ} (h : 0 ≤ x) => (by exact_mod_cast h : (0 : ℝ) ≤ x)
  have bil : ∀ f0 f1 f2 : ℤ, 0 ≤ f0 * (S.Pd * S.U) + f1 * (C.p0 * S.U) + f2 * (0 * S.Pd) → 0 ≤ f0 * (S.Pd * S.U) + f1 * (C.p1 * S.U) + f2 * (0 * S.Pd) →
      0 ≤ f0 * (S.Pd * S.U) + f1 * (C.p0 * S.U) + f2 * (C.m1 * S.Pd) → 0 ≤ f0 * (S.Pd * S.U) + f1 * (C.p1 * S.U) + f2 * (C.m1 * S.Pd) → (0 : ℝ) ≤ f0 + f1 * p + f2 * m := by
    intro f0 f1 f2 h1 h2 h3 h4
    have h1 := cs h1; have h2 := cs h2; have h3 := cs h3; have h4 := cs h4
    push_cast at h1 h2 h3 h4
    have e : ∀ x : ℝ, (f0 * (S.Pd * S.U) + f1 * (x * S.U) + f2 * (C.m1 * S.Pd) : ℝ) = ((f0 * S.U + f2 * C.m1) * S.Pd + (f1 * S.U) * x) := fun x => by ring
    have e' : ∀ x : ℝ, (f0 * (S.Pd * S.U) + f1 * (x * S.U) + f2 * (0 * S.Pd) : ℝ) = ((f0 * S.U) * S.Pd + (f1 * S.U) * x) := fun x => by ring
    rw [e'] at h1 h2; rw [e] at h3 h4
    have u1 := lin_nn P hi.p0 hi.p1 h1 h2
    have u2 := lin_nn P hi.p0 hi.p1 h3 h4
    have := lin_nn (f0 := f0 + f1 * p) (f1 := f2) (l := 0) (h := C.m1) U (mul_nonneg hi.m0 U.le) hi.m1 (by linarith) (by linarith)
    exact this
  have L := bil _ _ _ l1 l2 l3 l4
  have Qq := bil _ _ _ q1 q2 q3 q4
  have K := lin_nn (f0 := C.w - C.k0) (f1 := -C.k1) P hi.p0 hi.p1 (by have := cs (sub_nonneg.2 k3); push_cast at this; linarith) (by have := cs (sub_nonneg.2 k4); push_cast at this; linarith)
  have Rr := lin_nn (f0 := C.r0) (f1 := C.r1) P hi.p0 hi.p1 (by have := cs r1; push_cast at this; linarith) (by have := cs r2; push_cast at this; linarith)
  refine ⟨⟨?_, div_nonneg L Q.le, div_nonneg Qq Q.le, div_nonneg Rr Q.le, div_nonneg (cs a4) Q.le, div_nonneg (cs a5) Q.le, div_nonneg (cs a6) Q.le, div_nonneg (cs a7) Q.le, ?_⟩, ?_, a1, a2, fun hf => ?_, fun hf => ?_⟩
  · exact div_le_div_of_nonneg_right (by linarith) Q.le
  · have : (0 : ℝ) < C.w := by exact_mod_cast a3
    exact div_pos this Q
  · split_ifs at sg ⊢ with hp
    · have : (0 : ℝ) ≤ C.p0 := cs sg
      by_contra hh; push Not at hh; have := mul_neg_of_neg_of_pos hh P; linarith [hi.p0]
    · have : (C.p1 : ℝ) ≤ 0 := by exact_mod_cast sg
      by_contra hh; push Not at hh; have := mul_pos hh P; linarith [hi.p1]
  · rw [if_pos hf] at inf
    refine ⟨?_, ?_, inf.2.2.1, inf.2.2.2⟩
    · simp [Cell.mul, inf.1]
    · simp [Cell.mul, inf.2.1]
  · rwa [if_neg (by rw [hf]; simp)] at inf

/-- the edge statement with `x = 1/d`, `x' = 1/d'` as free numbers -/
def PE (R : Par) (C C' : Cell) (x dm x' dm' p m p' m' t : ℝ) : Prop :=
  ∃ h1 h2 h3 h4 h1' h2' h3' h4' : ℝ, Hs C.pos p m (muT C'.pos p' m') (nuT C'.pos p' m') dm t h1 h2 h3 h4 ∧ Hs C'.pos p' m' (muT C.pos p m) (nuT C.pos p m) dm' t h1' h2' h3' h4' ∧
    0 ≤ eT R.ar R.br R.PMr R.PNr C.pos (C.mul R p m) x p m (muT C'.pos p' m') (nuT C'.pos p' m') p' (muT C'.pos p' m' - R.br * p') t h1 h2 h3 h4
      + eT R.ar R.br R.PMr R.PNr C'.pos (C'.mul R p' m') x' p' m' (muT C.pos p m) (nuT C.pos p m) p (muT C.pos p m - R.br * p) t h1' h2' h3' h4'

lemma PE.symm {R : Par} {C C' : Cell} {x dm x' dm' p m p' m' t : ℝ} (h : PE R C C' x dm x' dm' p m p' m' t) : PE R C' C x' dm' x dm p' m' p m t := by
  obtain ⟨h1, h2, h3, h4, h1', h2', h3', h4', a, b, c⟩ := h
  exact ⟨h1', h2', h3', h4', h1, h2, h3, h4, b, a, by rw [add_comm]; exact c⟩

lemma Att.max {c e h h' : ℝ} (a : Att c e h) (b : Att c e h') : Att c e (max h h') := by
  rcases le_total h h' with hh | hh
  · rw [max_eq_right hh]; exact b
  · rw [max_eq_left hh]; exact a
lemma Hs.max {pos : Bool} {p m μv νv dm t h1 h2 h3 h4 h1' h2' h3' h4' : ℝ} (a : Hs pos p m μv νv dm t h1 h2 h3 h4) (b : Hs pos p m μv νv dm t h1' h2' h3' h4') :
    Hs pos p m μv νv dm t (max h1 h1') (max h2 h2') (max h3 h3') (max h4 h4') := ⟨max_le a.h1 b.h1, max_le a.h2 b.h2, a.h3.max b.h3, a.h4.max b.h4⟩

lemma eT_mono {a b PM PN : ℝ} {pos : Bool} {g : Mul} (sg : Sg g) {x p m μv νv pv Gv t h1 h2 h3 h4 h1' h2' h3' h4' : ℝ} (e1 : h1 ≤ h1') (e2 : h2 ≤ h2') (e3 : g.Y = 0 ∨ h3 ≤ h3') (e4 : g.Z = 0 ∨ h4 ≤ h4') :
    eT a b PM PN pos g x p m μv νv pv Gv t h1 h2 h3 h4 ≤ eT a b PM PN pos g x p m μv νv pv Gv t h1' h2' h3' h4' := by
  have a1 := mul_le_mul_of_nonneg_left e1 sg.L0
  have a2 := mul_le_mul_of_nonneg_left e2 sg.M0
  have a3 : g.Y * h3 ≤ g.Y * h3' := by rcases e3 with h | h; · rw [h]; simp
                                       exact mul_le_mul_of_nonneg_left h sg.Y0
  have a4 : g.Z * h4 ≤ g.Z * h4' := by rcases e4 with h | h; · rw [h]; simp
                                       exact mul_le_mul_of_nonneg_left h sg.Z0
  unfold eT; simp only; linarith

lemma eT_affine (a b PM PN : ℝ) (pos : Bool) (g : Mul) (x1 x2 l p m μv νv pv Gv t h1 h2 h3 h4 : ℝ) :
    eT a b PM PN pos g (l * x1 + (1 - l) * x2) p m μv νv pv Gv t h1 h2 h3 h4 = l * eT a b PM PN pos g x1 p m μv νv pv Gv t h1 h2 h3 h4 + (1 - l) * eT a b PM PN pos g x2 p m μv νv pv Gv t h1 h2 h3 h4 := by
  unfold eT; cases pos <;> simp only [if_true, if_false, Bool.false_eq_true] <;> ring

/-- interpolation in `1/d` for a cell with `Y = Z = 0` -/
lemma PE.interp {R : Par} {C C' : Cell} {x1 x2 dm1 dm2 x' dm' p m p' m' t : ℝ} (sg : Sg (C.mul R p m)) (sg' : Sg (C'.mul R p' m')) (Y : (C.mul R p m).Y = 0) (Z : (C.mul R p m).Z = 0)
    (h : PE R C C' x1 dm1 x' dm' p m p' m' t) (k : PE R C C' x2 dm2 x' dm' p m p' m' t) (dm : ℝ) {l : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1) : PE R C C' (l * x1 + (1 - l) * x2) dm x' dm' p m p' m' t := by
  obtain ⟨h1, h2, h3, h4, h1', h2', h3', h4', a, b, c⟩ := h
  obtain ⟨k1, k2, k3, k4, k1', k2', k3', k4', a', b', c'⟩ := k
  have z : ∀ c e : ℝ, Att c e 0 := fun c e => ⟨0, 0, le_rfl, zero_le_one, by simp⟩
  refine ⟨max h1 k1, max h2 k2, 0, 0, max h1' k1', max h2' k2', max h3' k3', max h4' k4', ⟨max_le a.h1 a'.h1, max_le a.h2 a'.h2, z _ _, z _ _⟩, b.max b', ?_⟩
  rw [eT_affine]
  have u1 := eT_mono (a := R.ar) (b := R.br) (PM := R.PMr) (PN := R.PNr) (pos := C.pos) sg (x := x1) (p := p) (m := m) (μv := muT C'.pos p' m') (νv := nuT C'.pos p' m') (pv := p') (Gv := muT C'.pos p' m' - R.br * p') (t := t)
    (le_max_left h1 k1) (le_max_left h2 k2) (Or.inl Y) (Or.inl Z) (h3 := h3) (h3' := 0) (h4 := h4) (h4' := 0)
  have u2 := eT_mono (a := R.ar) (b := R.br) (PM := R.PMr) (PN := R.PNr) (pos := C.pos) sg (x := x2) (p := p) (m := m) (μv := muT C'.pos p' m') (νv := nuT C'.pos p' m') (pv := p') (Gv := muT C'.pos p' m' - R.br * p') (t := t)
    (le_max_right h1 k1) (le_max_right h2 k2) (Or.inl Y) (Or.inl Z) (h3 := k3) (h3' := 0) (h4 := k4) (h4' := 0)
  have v1 := eT_mono (a := R.ar) (b := R.br) (PM := R.PMr) (PN := R.PNr) (pos := C'.pos) sg' (x := x') (p := p') (m := m') (μv := muT C.pos p m) (νv := nuT C.pos p m) (pv := p) (Gv := muT C.pos p m - R.br * p) (t := t)
    (le_max_left h1' k1') (le_max_left h2' k2') (Or.inr (le_max_left h3' k3')) (Or.inr (le_max_left h4' k4'))
  have v2 := eT_mono (a := R.ar) (b := R.br) (PM := R.PMr) (PN := R.PNr) (pos := C'.pos) sg' (x := x') (p := p') (m := m') (μv := muT C.pos p m) (νv := nuT C.pos p m) (pv := p) (Gv := muT C.pos p m - R.br * p) (t := t)
    (le_max_right h1' k1') (le_max_right h2' k2') (Or.inr (le_max_right h3' k3')) (Or.inr (le_max_right h4' k4'))
  have w1 := mul_nonneg l0 (c.trans (add_le_add u1 v1))
  have w2 := mul_nonneg (sub_nonneg.2 l1) (c'.trans (add_le_add u2 v2))
  linarith

section EI
variable {S : Cert} {top : ℕ}

/-- the edge inequality for the degrees of the certificate -/
lemma EI0 (hs : Good S top) {C C' : Cell} (hC : C ∈ S.cells) (hC' : C' ∈ S.cells) {d d' : ℕ} (hd : d ∈ C.ds) (hd' : d' ∈ C'.ds) {p m p' m' t : ℝ} (hi : InC S C p m) (hi' : InC S C' p' m')
    (he : Edg S.R C.pos C'.pos p m p' m' t) (t1 : -1 ≤ t) (t2 : t ≤ S.R.PMr) :
    PE S.R C C' (1 / d) ((d - 1 : ℕ) : ℝ) (1 / d') ((d' - 1 : ℕ) : ℝ) p m p' m' t := by
  obtain ⟨hc, cells⟩ := cst_of_static hs.st
  have tD : (0 : ℝ) < S.tD := by exact_mod_cast hc.tD0
  have key : ∀ (C C' : Cell) (d d' : ℕ), C ∈ S.cells → C' ∈ S.cells → (∃ T, okPair S (C, d) (C', d') T = true) → ∀ p m p' m' : ℝ, InC S C p m → InC S C' p' m' → Edg S.R C.pos C'.pos p m p' m' t →
      PE S.R C C' (1 / d) ((d - 1 : ℕ) : ℝ) (1 / d') ((d' - 1 : ℕ) : ℝ) p m p' m' t := by
    rintro C C' d d' hC hC' ⟨T, hT⟩ p m p' m' hi hi' he
    obtain ⟨-, -, a1, a2, -, -⟩ := sg_of_cell hc (cells C hC) hi
    obtain ⟨-, -, b1, b2, -, -⟩ := sg_of_cell hc (cells C' hC') hi'
    have tn : 0 < S.tN + S.tD := by
      have h1 := hc.tN
      have h2 : (-1 : ℝ) * S.tD ≤ S.tN := le_trans (mul_le_mul_of_nonneg_right (t1.trans t2) tD.le) h1
      have : 0 < S.R.PMr := by
        have := hc.PM; have := hc.b0; have := hc.b1; have := hc.ab
        by_contra hh; push Not at hh; nlinarith
      have := mul_pos this tD
      have : (0 : ℝ) < S.tN + S.tD := by linarith
      exact_mod_cast this
    obtain ⟨y, hy, hF⟩ := chk_sound hc.W0 T hT ⟨hc.Pd0, a1⟩ ⟨hc.U0, a2⟩ ⟨hc.Pd0, b1⟩ ⟨hc.U0, b2⟩ ⟨hc.tD0, by show -(S.tD : ℤ) < S.tN; omega⟩
      (x0 := p) (x1 := m) (x2 := p') (x3 := m') (x4 := t) ⟨hi.p0, hi.p1⟩ ⟨by simpa using mul_nonneg hi.m0 (Nat.cast_nonneg _), hi.m1⟩ ⟨hi'.p0, hi'.p1⟩ ⟨by simpa using mul_nonneg hi'.m0 (Nat.cast_nonneg _), hi'.m1⟩
      ⟨by show ((-(S.tD : ℤ) : ℤ) : ℝ) ≤ _; push_cast; nlinarith, le_trans (mul_le_mul_of_nonneg_right t2 tD.le) hc.tN⟩
    exact F1_sound S.R C C' d d' y hc.Q0 he hy hF
  have mem : ∀ {C : Cell} {d : ℕ}, C ∈ S.cells → d ∈ C.ds → (C, d) ∈ S.states := fun {C d} h1 h2 => List.mem_flatMap.2 ⟨C, h1, List.mem_map.2 ⟨d, h2, rfl⟩⟩
  obtain ⟨i, hi1, hi2⟩ := List.mem_iff_getElem.1 (mem hC hd)
  obtain ⟨j, hj1, hj2⟩ := List.mem_iff_getElem.1 (mem hC' hd')
  rcases le_total i j with h | h
  · refine key C C' d d' hC hC' ?_ p m p' m' hi hi' he
    exact hs.acc i (j - i) (by omega) _ _ (by rw [List.getElem?_eq_getElem hi1, hi2]) (by rw [show i + (j - i) = j by omega, List.getElem?_eq_getElem hj1, hj2])
  · refine PE.symm (key C' C d' d hC' hC ?_ p' m' p m hi' hi ⟨he.Dv, he.Du, by rw [mul_comm]; exact he.h1, by rw [mul_comm]; exact he.h2, he.g', he.g⟩)
    exact hs.acc j (i - j) (by omega) _ _ (by rw [List.getElem?_eq_getElem hj1, hj2]) (by rw [show j + (i - j) = i by omega, List.getElem?_eq_getElem hi1, hi2])

/-- **(EI)** for all degrees -/
lemma EI (hs : Good S top) {C C' : Cell} (hC : C ∈ S.cells) (hC' : C' ∈ S.cells) {d d' : ℕ} (hd : C.has d = true) (hd' : C'.has d' = true) (d1 : 1 ≤ d) (d1' : 1 ≤ d') {p m p' m' t : ℝ} (hi : InC S C p m) (hi' : InC S C' p' m')
    (he : Edg S.R C.pos C'.pos p m p' m' t) (t1 : -1 ≤ t) (t2 : t ≤ S.R.PMr) : PE S.R C C' (1 / d) ((d - 1 : ℕ) : ℝ) (1 / d') ((d' - 1 : ℕ) : ℝ) p m p' m' t := by
  obtain ⟨hc, cells⟩ := cst_of_static hs.st
  obtain ⟨sg, -, -, -, inf, -⟩ := sg_of_cell hc (cells C hC) hi
  obtain ⟨sg', -, -, -, inf', -⟩ := sg_of_cell hc (cells C' hC') hi'
  -- one end at a time
  have step : ∀ {C C' : Cell} {x' dm' p m p' m' : ℝ} {d : ℕ}, C.has d = true → 1 ≤ d → Sg (C.mul S.R p m) → Sg (C'.mul S.R p' m') →
      (C.inf = true → (C.mul S.R p m).Y = 0 ∧ (C.mul S.R p m).Z = 0 ∧ C.ds = [C.ds.headD 0, 0] ∧ 0 < C.ds.headD 0) →
      (∀ e ∈ C.ds, PE S.R C C' (1 / e) ((e - 1 : ℕ) : ℝ) x' dm' p m p' m' t) → PE S.R C C' (1 / d) ((d - 1 : ℕ) : ℝ) x' dm' p m p' m' t := by
    intro C C' x' dm' p m p' m' d hd d1 sg sg' inf H
    unfold Cell.has at hd
    cases hf : C.inf
    · rw [hf] at hd; exact H d (by simpa using hd)
    · rw [hf] at hd
      obtain ⟨Y, Z, ds, h0⟩ := inf hf
      simp only [Bool.cond_true, decide_eq_true_eq] at hd
      generalize C.ds.headD 0 = e at *
      have a := H e (by rw [ds]; simp)
      have b := H 0 (by rw [ds]; simp)
      have e0 : (0 : ℝ) < e := by exact_mod_cast h0
      have hd' : (e : ℝ) ≤ d := by exact_mod_cast hd
      have d0 : (0 : ℝ) < d := by linarith
      have := PE.interp sg sg' Y Z a b ((d - 1 : ℕ) : ℝ) (l := e / d) (by positivity) ((div_le_one d0).2 hd')
      have e1 : (e / d * (1 / e) + (1 - e / d) * (1 / ((0 : ℕ) : ℝ)) : ℝ) = 1 / d := by simp; field_simp
      rwa [e1] at this
  refine step hd d1 sg sg' inf fun e he1 => PE.symm (step hd' d1' sg' sg inf' fun e' he2 => PE.symm ?_)
  exact EI0 hs hC hC' he1 he2 hi hi' he t1 t2
end EI

/-- the covering -/
lemma cov_sound {S : Cert} (hc : Cst S) {f : Cell → Bool} {p m : ℝ} (hp : p ≤ S.R.PMr) (hm : 0 ≤ m) (g1 : 0 ≤ p → m + (1 - S.R.br) * p ≤ S.R.ar) (g2 : p ≤ 0 → m - S.R.br * p ≤ S.R.ar) :
    ∀ (l : List Cell) (cur : ℤ), (∀ C ∈ l, cellOK S C = true) → cov S f cur l = true → (cur : ℝ) ≤ p * S.Pd → ∃ C ∈ l, f C = true ∧ InC S C p m
  | [], _, _, h, _ => by simp [cov] at h
  | C :: l, cur, hl, h, hcur => by
    have Q : (0 : ℝ) < S.R.Q := by exact_mod_cast hc.Q0
    have P : (0 : ℝ) < S.Pd := by exact_mod_cast hc.Pd0
    have U : (0 : ℝ) < S.U := by exact_mod_cast hc.U0
    rw [cov] at h
    cases hf : f C
    · rw [hf] at h
      obtain ⟨C', h1, h2⟩ := cov_sound hc hp hm g1 g2 l cur (fun C hC => hl C (List.mem_cons_of_mem _ hC)) h hcur
      exact ⟨C', List.mem_cons_of_mem _ h1, h2⟩
    · rw [hf] at h
      simp only [Bool.cond_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, h2, h3⟩ := h
      have h1 : (C.p0 : ℝ) ≤ cur := by exact_mod_cast h1
      by_cases hx : p * S.Pd ≤ C.p1
      · refine ⟨C, by simp, hf, ⟨h1.trans hcur, hx, hm, ?_⟩⟩
        have ck := hl C (by simp)
        simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at ck
        have sg := ck.2.1
        have ea : (S.R.a : ℝ) = S.R.ar * S.R.Q := by unfold Par.ar; field_simp
        have eb : (S.R.b : ℝ) = S.R.br * S.R.Q := by unfold Par.br; field_simp
        have QP : (0 : ℝ) < S.R.Q * S.Pd := by positivity
        refine le_of_mul_le_mul_right ?_ QP
        split_ifs at h2 sg with hpos
        · have h2 : ((S.R.a * S.Pd - (S.R.Q - S.R.b) * C.p0) * S.U : ℝ) ≤ C.m1 * (S.R.Q * S.Pd) := by exact_mod_cast h2
          have sg : (0 : ℝ) ≤ C.p0 := by exact_mod_cast sg
          have p0 : 0 ≤ p := by by_contra hh; push Not at hh; have := mul_neg_of_neg_of_pos hh P; linarith
          refine le_trans ?_ h2
          rw [ea, eb]
          have g := mul_le_mul_of_nonneg_right (g1 p0) (show 0 ≤ S.R.Q * S.Pd * (S.U : ℝ) by positivity)
          have b1 : 0 ≤ 1 - S.R.br := by linarith [hc.b1]
          have k := mul_le_mul_of_nonneg_left (h1.trans hcur) (show 0 ≤ (1 - S.R.br) * (S.R.Q * (S.U : ℝ)) by positivity)
          linarith
        · have h2 : ((S.R.a * S.Pd + S.R.b * C.p1) * S.U : ℝ) ≤ C.m1 * (S.R.Q * S.Pd) := by exact_mod_cast h2
          have sg : (C.p1 : ℝ) ≤ 0 := by exact_mod_cast sg
          have p0 : p ≤ 0 := by by_contra hh; push Not at hh; have := mul_pos hh P; linarith
          refine le_trans ?_ h2
          rw [ea, eb]
          have g := mul_le_mul_of_nonneg_right (g2 p0) (show 0 ≤ S.R.Q * S.Pd * (S.U : ℝ) by positivity)
          have b0 := hc.b0
          have k := mul_le_mul_of_nonneg_left hx (show 0 ≤ S.R.br * (S.R.Q * (S.U : ℝ)) by positivity)
          linarith
      · push Not at hx
        rcases h3 with h3 | h3
        · have h3 : (S.R.PM * S.Pd : ℝ) ≤ C.p1 * S.R.Q := by exact_mod_cast h3
          have em : (S.R.PM : ℝ) = S.R.PMr * S.R.Q := by unfold Par.PMr; field_simp
          rw [em] at h3
          have : S.R.PMr * S.Pd ≤ C.p1 := le_of_mul_le_mul_right (by linarith) Q
          have := mul_le_mul_of_nonneg_right hp P.le
          linarith
        · obtain ⟨C', h1, h2⟩ := cov_sound hc hp hm g1 g2 l C.p1 (fun C hC => hl C (List.mem_cons_of_mem _ hC)) h3 hx.le
          exact ⟨C', List.mem_cons_of_mem _ h1, h2⟩

lemma cover {S : Cert} {top : ℕ} (hs : Good S top) {d : ℕ} (hd : 2 ≤ d) {p m : ℝ} (hp : p ≤ S.R.PMr) (hpl : -2 ≤ p) (hcd : ∀ c, S.c = some c → (d : ℝ) - c ≤ p) (hm : 0 ≤ m)
    (g1 : 0 ≤ p → m + (1 - S.R.br) * p ≤ S.R.ar) (g2 : p ≤ 0 → m - S.R.br * p ≤ S.R.ar) : ∃ C ∈ S.cells, C.has d = true ∧ InC S C p m := by
  obtain ⟨hc, cells⟩ := cst_of_static hs.st
  have P : (0 : ℝ) < S.Pd := by exact_mod_cast hc.Pd0
  have st := hs.st
  simp only [static, Bool.and_eq_true] at st
  have st := st.2.2
  have lo : ((-(2 * S.Pd) : ℤ) : ℝ) ≤ p * S.Pd := by push_cast; nlinarith
  cases hS : S.c with
  | some c =>
    rw [hS] at st
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at st
    have h1 := hcd c hS
    have : d < c + 2 ∨ d = c + 2 := by
      have : (d : ℝ) ≤ c + 2 := by have := hc.PM2; linarith
      have : d ≤ c + 2 := by exact_mod_cast this
      omega
    rcases this with h | h
    · exact cov_sound hc hp hm g1 g2 S.cells _ cells ((st d h).resolve_left (by omega)) (by
        rw [Int.cast_max]; refine max_le lo ?_; push_cast; exact mul_le_mul_of_nonneg_right h1 P.le)
    · exfalso
      -- p ≥ 2 is impossible
      have h2 : (d : ℝ) = c + 2 := by exact_mod_cast h
      have p2 : 2 ≤ p := by linarith
      have := g1 (by linarith); have := hc.b1; have := hc.ab; nlinarith [hc.b0]
  | none =>
    rw [hS] at st
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at st
    rcases Nat.lt_or_ge d top with h | h
    · exact cov_sound hc hp hm g1 g2 S.cells _ cells ((st.1 d h).resolve_left (by omega)) lo
    · obtain ⟨C, h1, h2, h3⟩ := cov_sound hc hp hm g1 g2 S.cells _ cells st.2 lo
      refine ⟨C, h1, ?_, h3⟩
      simp only [Bool.and_eq_true] at h2
      obtain ⟨hi, hh⟩ := h2
      simp only [Cell.has, hi, Bool.cond_true, decide_eq_true_eq] at hh ⊢
      exact hh.trans h

/-- If all degrees are at least 2 and all `G_v < a`, then some `T_v ≥ 0`. -/
lemma exists_T {S : Cert} {top : ℕ} (hs : Good S top) {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {p : V → ℝ} {M N : Matrix V V ℝ}
    (h : Pair G p M N) (htf : ∀ u v w, G.Adj u v → G.Adj u w → ¬ G.Adj v w) (hd : ∀ u, 2 ≤ G.degree u) (hp : ∀ c, S.c = some c → ∀ u, (G.degree u : ℝ) - c ≤ p u) (hG : ∀ u, M u u - S.R.br * p u < S.R.ar) :
    ∃ v, 0 ≤ (M v v - S.R.br * p v) + ∑ u ∈ G.neighborFinset v, (M u u - S.R.br * p u) + (∑ w ∈ far G v, M v w ^ 2) / max (M v v) (N v v) - S.R.ar * G.degree v := by
  obtain ⟨hc, cells⟩ := cst_of_static hs.st
  have b0 := hc.b0; have b1 := hc.b1; have ab := hc.ab; have PM := hc.PM; have PN := hc.PN
  have PM0 : 0 < S.R.PMr := by by_contra hh; push Not at hh; nlinarith
  -- bounds for the state of a vertex
  have Mb : ∀ u, M u u ≤ S.R.PMr := fun u => by
    have h1 := h.diag u; have h2 := h.N0 u; have h3 := hG u
    have h4 := mul_nonneg b0.le h2
    have : M u u * (1 - S.R.br) ≤ S.R.PMr * (1 - S.R.br) := by rw [PM, ← h1] at *; linarith
    exact le_of_mul_le_mul_right this (by linarith)
  have Nb : ∀ u, N u u ≤ 2 := fun u => by
    have h1 := h.diag u; have h2 := h.M0 u; have h3 := hG u
    have h4 := mul_nonneg (show 0 ≤ 1 - S.R.br by linarith) h2
    have : S.R.br * N u u ≤ S.R.br * 2 := by rw [← h1] at h3; linarith
    exact le_of_mul_le_mul_left this b0
  have pu : ∀ u, p u ≤ S.R.PMr := fun u => by have := h.diag u; have := h.N0 u; linarith [Mb u]
  have pl : ∀ u, -p u ≤ 2 := fun u => by have := h.diag u; have := h.M0 u; linarith [Nb u]
  set m : V → ℝ := fun u => min (M u u) (N u u) with hm
  have m0 : ∀ u, 0 ≤ m u := fun u => le_min (h.M0 u) (h.N0 u)
  have cell0 : ∀ u, ∃ C ∈ S.cells, C.has (G.degree u) = true ∧ InC S C (p u) (m u) := by
    intro u
    have h1 := h.diag u; have h3 := hG u
    refine cover hs (hd u) (pu u) (by linarith [pl u]) (fun c hc => hp c hc u) (m0 u) (fun h0 => ?_) (fun h0 => ?_)
    · have : m u = N u u := min_eq_right (by linarith)
      rw [this]; linarith
    · have : m u = M u u := min_eq_left (by linarith)
      rw [this]; linarith
  choose C hC hCd hin using cell0
  have sgs := fun u => sg_of_cell hc (cells (C u) (hC u)) (hin u)
  have st : ∀ u, M u u = muT (C u).pos (p u) (m u) ∧ N u u = nuT (C u).pos (p u) (m u) ∧ max (M u u) (N u u) = DT (C u).pos (p u) (m u) := by
    intro u
    have h1 := h.diag u
    have sg := (sgs u).2.1
    unfold muT nuT DT
    split_ifs at sg ⊢
    · have e : m u = N u u := min_eq_right (by linarith)
      rw [e, max_eq_left (by linarith)]; refine ⟨?_, ?_, ?_⟩ <;> linarith
    · have e : m u = M u u := min_eq_left (by linarith)
      rw [e, max_eq_right (by linarith)]; refine ⟨?_, ?_, ?_⟩ <;> linarith
  have Dp : ∀ u, 0 < DT (C u).pos (p u) (m u) := fun u => by
    obtain ⟨w', hw'⟩ := (G.degree_pos_iff_exists_adj u).1 (by have := hd u; omega)
    rw [← (st u).2.2]; exact h.D_pos hw'
  have dm : ∀ u, ((G.degree u - 1 : ℕ) : ℝ) = (G.degree u : ℝ) - 1 := fun u => by rw [Nat.cast_sub (by have := hd u; omega)]; simp
  -- the edge inequality
  have hE : ∀ u v, G.Adj u v → PE S.R (C u) (C v) (1 / G.degree u) ((G.degree u : ℝ) - 1) (1 / G.degree v) ((G.degree v : ℝ) - 1) (p u) (m u) (p v) (m v) (-M u v) := by
    intro u v huv
    have mM := minor h.hM u v
    have mN := minor h.hN u v
    rw [h.adj huv] at mN
    have t1 : (-M u v) ^ 2 ≤ S.R.PMr ^ 2 := by
      have := mul_le_mul (Mb u) (Mb v) (h.M0 v) PM0.le; linarith
    have t2 : (1 + M u v) ^ 2 ≤ 2 ^ 2 := by
      have := mul_le_mul (Nb u) (Nb v) (h.N0 v) (by norm_num); linarith
    have t2' := (abs_le.1 (abs_le_of_sq_le_sq t2 (by norm_num))).2
    rw [← dm, ← dm]
    exact EI hs (hC u) (hC v) (hCd u) (hCd v) (by have := hd u; omega) (by have := hd v; omega) (hin u) (hin v)
      ⟨Dp u, Dp v, by rw [← (st u).1, ← (st v).1]; linarith, by rw [← (st u).2.1, ← (st v).2.1]; linarith, by rw [← (st u).1]; exact (hG u).le, by rw [← (st v).1]; exact (hG v).le⟩
      (by linarith) (abs_le.1 (abs_le_of_sq_le_sq t1 PM0.le)).2
  unfold PE at hE
  choose! h1 h2 h3 h4 k1 k2 k3 k4 HA HB HE using hE
  let e : V → V → ℝ → ℝ → ℝ → ℝ → ℝ := fun u v x1 x2 x3 x4 => eT S.R.ar S.R.br S.R.PMr S.R.PNr (C u).pos ((C u).mul S.R (p u) (m u)) (1 / G.degree u) (p u) (m u) (M v v) (N v v) (p v) (M v v - S.R.br * p v) (-M u v) x1 x2 x3 x4
  let w : V → ℝ := fun u => ((C u).mul S.R (p u) (m u)).w
  let T : V → ℝ := fun v => (M v v - S.R.br * p v) + ∑ u ∈ G.neighborFinset v, (M u u - S.R.br * p u) + (∑ w ∈ far G v, M v w ^ 2) / max (M v v) (N v v) - S.R.ar * G.degree v
  have hV : ∀ u, ∀ f1 f2 f3 f4 : V → ℝ, (∀ v ∈ G.neighborFinset u, Hs (C u).pos (p u) (m u) (M v v) (N v v) ((G.degree u : ℝ) - 1) (-M u v) (f1 v) (f2 v) (f3 v) (f4 v)) →
      ∑ v ∈ G.neighborFinset u, e u v (f1 v) (f2 v) (f3 v) (f4 v) ≤ w u * T u := by
    intro u f1 f2 f3 f4 H
    have sg := (sgs u).1
    have := vertex_sum h u (fun v hv w hw => htf u v w (by simpa using hv) (by simpa using hw)) (by have := hd u; omega) S.R.ar S.R.br S.R.PMr S.R.PNr (C u).pos ((C u).mul S.R (p u) (m u)) (m u) (st u).1 (st u).2.1 (sgs u).2.1 (Dp u)
      sg.k1 sg.l0 sg.q0 sg.r0 sg.L0 sg.M0 sg.Y0 sg.Z0 PM0.le (by rw [PN]; norm_num) pu (by rw [PN]; exact pl) H
    simp only [e, w, T]
    rw [(st u).2.2]; exact this
  have A1 := Finset.sum_le_sum fun u (_ : u ∈ (univ : Finset V)) => hV u (h1 u) (h2 u) (h3 u) (h4 u) fun v hv => by
    have := HA u v (by simpa using hv); rw [← (st v).1, ← (st v).2.1] at this; exact this
  have A2 := Finset.sum_le_sum fun u (_ : u ∈ (univ : Finset V)) => hV u (fun v => k1 v u) (fun v => k2 v u) (fun v => k3 v u) (fun v => k4 v u) fun v hv => by
    have := HB v u (by simpa [G.adj_comm] using hv); rw [← (st v).1, ← (st v).2.1, h.Mc v u] at this; exact this
  have sw := sum_adj_comm G fun u v => e u v (k1 v u) (k2 v u) (k3 v u) (k4 v u)
  have tot : 0 ≤ ∑ u, ∑ v ∈ G.neighborFinset u, (e u v (h1 u v) (h2 u v) (h3 u v) (h4 u v) + e v u (k1 u v) (k2 u v) (k3 u v) (k4 u v)) := by
    refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v hv => ?_
    have := HE u v (by simpa using hv)
    rw [← (st v).1, ← (st v).2.1, ← (st u).1, ← (st u).2.1] at this
    simp only [e]; rw [h.Mc v u]; exact this
  simp only [Finset.sum_add_distrib] at tot
  have fin : 0 ≤ ∑ u, w u * T u := by linarith
  by_contra hcon
  push Not at hcon
  have := Finset.sum_lt_sum_of_nonempty (univ_nonempty (α := V)) fun v _ => mul_neg_of_pos_of_neg (sgs v).1.w0 (hcon v)
  rw [Finset.sum_const_zero] at this
  exact absurd fin (not_le.2 this)

/-- **The inequality for triangle-free graphs**: `tr (diagonal p - A)^+ ≥ a τ + b tr p`. -/
theorem ind {S : Cert} {top : ℕ} (hs : Good S top) (k : ℕ) : ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ), Fintype.card V = k →
    (∀ u v w, G.Adj u v → G.Adj u w → ¬ G.Adj v w) → (∀ c, S.c = some c → ∀ u, (G.degree u : ℝ) - c ≤ p u) → ∀ M N : Matrix V V ℝ, Pair G p M N → Claim S.R.ar S.R.br G p M := by
  obtain ⟨hc, -⟩ := cst_of_static hs.st
  have b0 := hc.b0; have b1 := hc.b1; have ab := hc.ab
  obtain ⟨a, ha⟩ : ∃ a, a = S.R.ar := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = S.R.br := ⟨_, rfl⟩
  rw [← ha, ← hb]; rw [← hb] at b0 b1 ab; rw [← ha] at ab
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro V _ _ G _ p hk htf hp M N h
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨∅, by simp, by simp [Matrix.trace]⟩
  have IH : ∀ (S : Finset V), S.card < Fintype.card V → ∀ (M' N' : Matrix {u // u ∈ S} {u // u ∈ S} ℝ),
      Pair (G.comap (Subtype.val : {u // u ∈ S} → V)) (fun u => p u) M' N' →
      Claim a b (G.comap (Subtype.val : {u // u ∈ S} → V)) (fun u => p u) M' := by
    intro S hS M' N' h'
    refine ih _ (by rw [← hk]; exact hS) _ _ _ (Fintype.card_coe S) (fun u v w h1 h2 => htf u v w h1 h2) (fun c hc v => ?_) M' N' h'
    have : ((G.comap (Subtype.val : {u // u ∈ S} → V)).degree v : ℝ) ≤ G.degree (v : V) := by exact_mod_cast Bdg.comap_deg_le G S v
    linarith [hp c hc v]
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
      have q1 := minor h.hM x y
      have q2 := minor h.hN x y
      rw [h.adj hy] at q2
      have mx := h.M0 x; have my := h.M0 y; have nx := h.N0 x; have ny := h.N0 y
      have r1 : (2 * M x y) ^ 2 ≤ (M x x + M y y) ^ 2 := by nlinarith [sq_nonneg (M x x - M y y)]
      have r2 : (2 * (1 + M x y)) ^ 2 ≤ (N x x + N y y) ^ 2 := by nlinarith [sq_nonneg (N x x - N y y)]
      have r1 := (abs_le.1 (abs_le_of_sq_le_sq r1 (by linarith))).1
      have r2 := (abs_le.1 (abs_le_of_sq_le_sq r2 (by linarith))).2
      have s1 := mul_nonneg b0.le (show 0 ≤ M x x + M y y + N x x + N y y - 2 by linarith)
      have s2 := mul_nonneg (show 0 ≤ 1 - 2 * b by linarith) (show 0 ≤ M x x + M y y by linarith)
      have r1' : -(M x x + M y y) ≤ 2 * M x y := r1
      have d1 := h.diag x; have d2 := h.diag y
      rw [← d1, ← d2]
      linarith
  push Not at h3
  -- (iv) all degrees are at least 2
  obtain ⟨v, hv⟩ := exists_T hs h htf (fun u => by have := h1 u; have := h3 u; omega) hp (by rw [← ha, ← hb]; exact h2)
  rw [← ha, ← hb] at hv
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
end Tf
#print axioms Tf.ind
