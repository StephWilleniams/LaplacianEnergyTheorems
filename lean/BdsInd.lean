/- n = 3: the edge inequality with the Schur terms, and the induction. Parts of this file repeat BdReal, BdCore, BdInd with one more term. -/
import BdInd
import BdsSound

open Finset Matrix
open Kron LapEnergy

universe u

namespace Bds
open Edge2 (InI Claim Claim.step)
open Bdg (Cell apR muR nuR GR kaR laR qR rR eR alR side_eq AB InC SC sc_of_static mult_ok Edg cover comap_deg_le)

/-- the Schur terms of an edge: `V_u/d_u + V_v/d_v + (K_uu ν_u + K_vv ν_v) t(1-t) - 2 K_uv t³`, `V = K μ p (μ + ν)` -/
noncomputable def CK (ku kv kuv μ ν p μ' ν' p' d d' t : ℝ) : ℝ :=
  ku * (μ * p * (μ + ν)) / d + kv * (μ' * p' * (μ' + ν')) / d' + (ku * ν + kv * ν') * (t * (1 - t)) - 2 * kuv * t ^ 3

lemma CK_symm (ku kv kuv μ ν p μ' ν' p' d d' t : ℝ) : CK ku kv kuv μ ν p μ' ν' p' d d' t = CK kv ku kuv μ' ν' p' μ ν p d' d t := by
  unfold CK; ring

set_option maxHeartbeats 1000000 in
lemma F1_eq (Cu Cv : Cell) (ks : Ks) (n Q d d' : ℤ) (a b pu mu pv mv t y1 y2 y3 y4 y5 y6 : ℝ) (hQ : (Q : ℝ) ≠ 0) (ha : a * (3 * n - 2) = 2 * n)
    (hb : b * (3 * n - 2) = 2 * n - 2) (hu : mu + apR Cu pu ≠ 0) (hv : mv + apR Cv pv ≠ 0) (hd : (d : ℝ) ≠ 0) (hd' : (d' : ℝ) ≠ 0) (hk : (ks.rk : ℝ) ≠ 0) :
    F1 Cu Cv ks n Q d d' pu mu pv mv t y1 y2 y3 y4 y5 y6 = (ks.rk * (d * d' * (3 * n - 2) * Q ^ 3) : ℝ) * (4096 * ((mu + apR Cu pu) * (mv + apR Cv pv) *
      (eR a b Q Cu pu mu d d' (muR Cv pv mv) (nuR Cv pv mv) pv t + eR a b Q Cv pv mv d' d (muR Cu pu mu) (nuR Cu pu mu) pu t
        - CK (ks.uu / ks.rk) (ks.vv / ks.rk) (ks.uv / ks.rk) (muR Cu pu mu) (nuR Cu pu mu) pu (muR Cv pv mv) (nuR Cv pv mv) pv d d' t))
      - (y1 + y5 * ((mu + apR Cu pu) * (mv + apR Cv pv))) * (muR Cu pu mu * muR Cv pv mv - t ^ 2)
      - (y2 + y6 * ((mu + apR Cu pu) * (mv + apR Cv pv))) * (nuR Cu pu mu * nuR Cv pv mv - (1 - t) ^ 2)
      - y3 * (a - GR b Cu pu mu) - y4 * (a - GR b Cv pv mv)) := by
  have base := Bdg.F1_eq Cu Cv n Q d d' a b pu mu pv mv t y1 y2 y3 y4 y5 y6 hQ ha hb hu hv hd hd'
  obtain ⟨-, -, -, a4, -, -, -, -, a9, a10, -⟩ := side_eq Cu n Q d a b pu mu t hQ ha hb
  obtain ⟨-, -, -, b4, -, -, -, -, b9, b10, -⟩ := side_eq Cv n Q d' a b pv mv t hQ ha hb
  have e : F1 Cu Cv ks n Q d d' pu mu pv mv t y1 y2 y3 y4 y5 y6 = ks.rk * Bdg.F1 Cu Cv n Q d d' pu mu pv mv t y1 y2 y3 y4 y5 y6
      - 4096 * (3 * n - 2) * Q ^ 3 * ((mu + apR Cu pu) * (mv + apR Cv pv) * (ks.uu * d' * (muR Cu pu mu * pu * (muR Cu pu mu + nuR Cu pu mu))
        + ks.vv * d * (muR Cv pv mv * pv * (muR Cv pv mv + nuR Cv pv mv)) + d * d' * (ks.uu * nuR Cu pu mu + ks.vv * nuR Cv pv mv) * (t * (1 - t))
        - 2 * d * d' * ks.uv * t ^ 3)) := by
    unfold F1 Fall F3 Bdg.F1 Bdg.Fall
    simp only [rops, one_mul, mul_one] at a4 a9 a10 b4 b9 b10 ⊢
    simp only [a4, a9, a10, b4, b9, b10]
    push_cast; ring
  rw [e, base]
  unfold CK
  generalize eR a b Q Cu pu mu d d' (muR Cv pv mv) (nuR Cv pv mv) pv t + eR a b Q Cv pv mv d' d (muR Cu pu mu) (nuR Cu pu mu) pu t = E1
  field_simp
  ring

/-- interpolation in the degree of one end -/
lemma deg_interp (a b Q : ℝ) (C C' : Cell) (p m p' m' d d' d1 d2 t ku kv kuv : ℝ) (hd1 : 0 < d1) (h1 : d1 ≤ d) (h2 : d ≤ d2) (hd' : 0 < d')
    (hq : 0 ≤ qR Q C' p' m')
    (e1 : 0 ≤ eR a b Q C p m d1 d' (muR C' p' m') (nuR C' p' m') p' t + eR a b Q C' p' m' d' d1 (muR C p m) (nuR C p m) p t
      - CK ku kv kuv (muR C p m) (nuR C p m) p (muR C' p' m') (nuR C' p' m') p' d1 d' t)
    (e2 : 0 ≤ eR a b Q C p m d2 d' (muR C' p' m') (nuR C' p' m') p' t + eR a b Q C' p' m' d' d2 (muR C p m) (nuR C p m) p t
      - CK ku kv kuv (muR C p m) (nuR C p m) p (muR C' p' m') (nuR C' p' m') p' d2 d' t) :
    0 ≤ eR a b Q C p m d d' (muR C' p' m') (nuR C' p' m') p' t + eR a b Q C' p' m' d' d (muR C p m) (nuR C p m) p t
      - CK ku kv kuv (muR C p m) (nuR C p m) p (muR C' p' m') (nuR C' p' m') p' d d' t := by
  rcases h1.eq_or_lt with rfl | h1
  · exact e1
  have h12 : 0 < d2 - d1 := by linarith
  have d0 : 0 < d := by linarith
  have d20 : 0 < d2 := by linarith
  refine nonneg_of_mul_nonneg_right (a := (d2 - d1) * d) ?_ (by positivity)
  have key : (d2 - d1) * d * (eR a b Q C p m d d' (muR C' p' m') (nuR C' p' m') p' t + eR a b Q C' p' m' d' d (muR C p m) (nuR C p m) p t)
      = (d2 - d) * d1 * (eR a b Q C p m d1 d' (muR C' p' m') (nuR C' p' m') p' t + eR a b Q C' p' m' d' d1 (muR C p m) (nuR C p m) p t)
        + (d - d1) * d2 * (eR a b Q C p m d2 d' (muR C' p' m') (nuR C' p' m') p' t + eR a b Q C' p' m' d' d2 (muR C p m) (nuR C p m) p t)
        + qR Q C' p' m' / d' * ((d - d1) * (d2 - d) * (d2 - d1)) := by
    unfold eR
    generalize kaR Q C p = ka
    generalize laR Q C p m = la
    generalize qR Q C p m = q
    generalize rR Q C p = r
    generalize GR b C p m = G
    generalize kaR Q C' p' = ka'
    generalize laR Q C' p' m' = la'
    generalize qR Q C' p' m' = q'
    generalize rR Q C' p' = r'
    generalize GR b C' p' m' = G'
    simp only
    generalize t * (1 - t) / (m + apR C p) = x1
    generalize m * t ^ 2 / (m + apR C p) = x4
    generalize (1 - t) ^ 2 / (m + apR C p) = x3
    generalize t ^ 2 / (m + apR C p) = x2
    generalize apR C p / (m + apR C p) = x5
    generalize t * (1 - t) / (m' + apR C' p') = z1
    generalize m' * t ^ 2 / (m' + apR C' p') = z4
    generalize (1 - t) ^ 2 / (m' + apR C' p') = z3
    generalize t ^ 2 / (m' + apR C' p') = z2
    generalize apR C' p' / (m' + apR C' p') = z5
    field_simp
    ring
  have key2 : (d2 - d1) * d * CK ku kv kuv (muR C p m) (nuR C p m) p (muR C' p' m') (nuR C' p' m') p' d d' t
      = (d2 - d) * d1 * CK ku kv kuv (muR C p m) (nuR C p m) p (muR C' p' m') (nuR C' p' m') p' d1 d' t
        + (d - d1) * d2 * CK ku kv kuv (muR C p m) (nuR C p m) p (muR C' p' m') (nuR C' p' m') p' d2 d' t := by
    unfold CK; field_simp; ring
  rw [mul_sub, key, key2]
  have := mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 h2)
  have p1 := mul_nonneg (mul_nonneg (sub_nonneg.2 h2) hd1.le) e1
  have p2 := mul_nonneg (mul_nonneg (sub_nonneg.2 h1.le) d20.le) e2
  have p3 := mul_nonneg (div_nonneg hq hd'.le) (mul_nonneg this h12.le)
  linarith

section Cov
variable {r : Par3}

lemma okRowAux_sound {x : St3} : ∀ {l : List St3} {ts : List Bdg.Tree}, okRowAux r x l ts = true →
    ∀ y ∈ l, (x.1.1.hand && y.1.1.hand) = false → ∃ T, okPair r x y T = true
  | [], _, _, y, hy, _ => by simp at hy
  | z :: l, ts, h, y, hy, hh => by
    cases hz : (x.1.1.hand && z.1.1.hand)
    · rcases ts with _ | ⟨t, ts⟩
      · simp [okRowAux, hz] at h
      · rw [okRowAux.eq_def] at h
        simp only [hz] at h
        simp only [Bool.and_eq_true] at h
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨t, h.1⟩
        · exact okRowAux_sound h.2 y hy hh
    · rw [okRowAux.eq_def] at h
      simp only [hz] at h
      rcases List.mem_cons.1 hy with rfl | hy
      · rw [hh] at hz; simp at hz
      · exact okRowAux_sound h y hy hh

lemma pair_ok (hs : Good3 r) {x y : St3} (hx : x ∈ r.states) (hy : y ∈ r.states) (hh : (x.1.1.hand && y.1.1.hand) = false) :
    (∃ T, okPair r x y T = true) ∨ (∃ T, okPair r y x T = true) := by
  have key : ∀ i j (hi : i < r.states.length) (hj : j < r.states.length), i ≤ j → (r.states[i].1.1.hand && r.states[j].1.1.hand) = false →
      ∃ T, okPair r r.states[i] r.states[j] T = true := by
    intro i j hi hj hij hh
    obtain ⟨ts, h⟩ := hs.rows i hi
    rw [List.drop_eq_getElem_cons hi] at h
    refine okRowAux_sound h _ ?_ hh
    rw [← List.drop_eq_getElem_cons hi, List.mem_iff_getElem]
    exact ⟨j - i, by simp; omega, by simp [Nat.add_sub_cancel' hij]⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
  rcases le_total i j with h | h
  · exact Or.inl (key i j hi hj h hh)
  · exact Or.inr (key j i hj hi h (by rwa [Bool.and_comm]))

/-- the kernel `K_uv = (th/thD) w(u) w(v)` -/
noncomputable def KW (r : Par3) (w w' : ℤ) : ℝ := (r.th * (w * w')) / (r.thD * (r.Qw * r.Qw))

/-- (EI) at the extreme degrees -/
lemma EI0 (hs : Good3 r) {a b : ℝ} (hab : AB r.s.n a b) {x y : St3} (hx : x ∈ r.states) (hy : y ∈ r.states) (hh : (x.1.1.hand && y.1.1.hand) = false)
    {p m p' m' t : ℝ} (hu : InC r.s x.1.1 p m) (hv : InC r.s y.1.1 p' m') (he : Edg r.s a b x.1.1 y.1.1 p m p' m' t) :
    0 ≤ eR a b r.s.Q x.1.1 p m x.2 y.2 (muR y.1.1 p' m') (nuR y.1.1 p' m') p' t + eR a b r.s.Q y.1.1 p' m' y.2 x.2 (muR x.1.1 p m) (nuR x.1.1 p m) p t
        - CK (KW r x.1.2 x.1.2) (KW r y.1.2 y.1.2) (KW r x.1.2 y.1.2) (muR x.1.1 p m) (nuR x.1.1 p m) p (muR y.1.1 p' m') (nuR y.1.1 p' m') p' x.2 y.2 t := by
  have sc := sc_of_static hs.st
  have mem : ∀ z ∈ r.states, z.1.1 ∈ r.s.cells ∧ (z.2 = z.1.1.d1 ∨ z.2 = z.1.1.d2) := by
    intro z hz
    obtain ⟨c, hc, hz⟩ := List.mem_flatMap.1 hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    have hc' : c.1 ∈ r.s.cells := (List.of_mem_zip (a := c.1) (b := c.2) hc).1
    rcases hz with rfl | rfl <;> exact ⟨hc', by simp⟩
  have rk : ∀ w w' : ℤ, (((r.ks w w').rk : ℤ) : ℝ) = r.thD * (r.Qw * r.Qw) := fun w w' => by simp [Par3.ks]
  have rk0 : (0 : ℝ) < r.thD * (r.Qw * r.Qw) := by
    have h1 : (0 : ℝ) < r.thD := by exact_mod_cast hs.pos.1
    have h2 : (0 : ℝ) < r.Qw := by exact_mod_cast hs.pos.2
    positivity
  have ku : ∀ w w' : ℤ, (((r.ks w w').uu : ℤ) : ℝ) / (((r.ks w w').rk : ℤ) : ℝ) = KW r w w := fun w w' => by rw [rk]; simp [Par3.ks, KW]
  have kv : ∀ w w' : ℤ, (((r.ks w w').vv : ℤ) : ℝ) / (((r.ks w w').rk : ℤ) : ℝ) = KW r w' w' := fun w w' => by rw [rk]; simp [Par3.ks, KW]
  have kuv : ∀ w w' : ℤ, (((r.ks w w').uv : ℤ) : ℝ) / (((r.ks w w').rk : ℤ) : ℝ) = KW r w w' := fun w w' => by rw [rk]; simp [Par3.ks, KW]
  have key : ∀ x y : St3, x ∈ r.states → y ∈ r.states → (∃ T, okPair r x y T = true) → ∀ p m p' m' : ℝ, InC r.s x.1.1 p m → InC r.s y.1.1 p' m' →
      Edg r.s a b x.1.1 y.1.1 p m p' m' t →
      0 ≤ eR a b r.s.Q x.1.1 p m x.2 y.2 (muR y.1.1 p' m') (nuR y.1.1 p' m') p' t + eR a b r.s.Q y.1.1 p' m' y.2 x.2 (muR x.1.1 p m) (nuR x.1.1 p m) p t
        - CK (KW r x.1.2 x.1.2) (KW r y.1.2 y.1.2) (KW r x.1.2 y.1.2) (muR x.1.1 p m) (nuR x.1.1 p m) p (muR y.1.1 p' m') (nuR y.1.1 p' m') p' x.2 y.2 t := by
    rintro x y hx hy ⟨T, hT⟩ p m p' m' hu hv he
    obtain ⟨-, -, -, -, -, ⟨a1, a2, a3, a4⟩, -⟩ := mult_ok sc (mem x hx).1 hu
    obtain ⟨-, -, -, -, -, ⟨b1, b2, b3, b4⟩, -⟩ := mult_ok sc (mem y hy).1 hv
    have dx : (0 : ℝ) < x.2 := by
      have : 0 < x.2 := by rcases (mem x hx).2 with h | h <;> omega
      exact_mod_cast this
    have dy : (0 : ℝ) < y.2 := by
      have : 0 < y.2 := by rcases (mem y hy).2 with h | h <;> omega
      exact_mod_cast this
    have n3 := sc.n3
    have n3' := hab.n3
    have hn1 : ((Nat.sub r.s.n 1 : ℕ) : ℝ) = r.s.n - 1 := by
      show ((r.s.n - 1 : ℕ) : ℝ) = _
      rw [Nat.cast_sub (by omega)]; simp
    have hn2 : ((Int.mul 2 (Int.sub (Int.ofNat r.s.n) 1) : ℤ) : ℝ) = 2 * (r.s.n - 1) := by
      show ((2 * ((r.s.n : ℤ) - 1) : ℤ) : ℝ) = _
      push_cast; ring
    have pos : (0 : ℝ) < r.s.n - 1 := by linarith
    obtain ⟨y1, y2, y3, y4, y5, y6, p1, p2, p3, p4, p5, p6, hF⟩ := chk_sound sc.W0 T hT ⟨sc.Pd0, a3⟩ ⟨sc.U0, a4⟩ ⟨sc.Pd0, b3⟩ ⟨sc.U0, b4⟩
      ⟨by show 0 < r.s.n - 1; omega, by
        have : ((-1 : ℤ) : ℝ) < ((Int.mul 2 (Int.sub (Int.ofNat r.s.n) 1) : ℤ) : ℝ) := by rw [hn2]; push_cast; linarith
        exact_mod_cast this⟩ (x4 := t)
      ⟨hu.p0, hu.p1⟩ ⟨hu.m0, hu.m1⟩ ⟨hv.p0, hv.p1⟩ ⟨hv.m0, hv.m1⟩ (by
        unfold InI
        simp only [hn1, hn2]
        have e : -(1 / (r.s.n - 1) : ℝ) * (r.s.n - 1) = -1 := by field_simp
        constructor
        · rw [← e.trans (by norm_num : (-1 : ℝ) = ((-1 : ℤ) : ℝ))]; exact mul_le_mul_of_nonneg_right he.t1 pos.le
        · exact mul_le_mul_of_nonneg_right he.t2 pos.le)
    have q1 : ((Int.ofNat r.s.n : ℤ) : ℝ) = r.s.n := Int.cast_natCast _
    have q2 : ((Int.ofNat r.s.Q : ℤ) : ℝ) = r.s.Q := Int.cast_natCast _
    have q3 : ((Int.ofNat x.2 : ℤ) : ℝ) = x.2 := Int.cast_natCast _
    have q4 : ((Int.ofNat y.2 : ℤ) : ℝ) = y.2 := Int.cast_natCast _
    have Q0 : (0 : ℝ) < r.s.Q := by exact_mod_cast sc.Q0
    rw [F1_eq _ _ _ _ _ _ _ a b _ _ _ _ _ _ _ _ _ _ _ (by rw [q2]; exact Q0.ne') (by rw [q1]; exact hab.ha) (by rw [q1]; exact hab.hb)
      he.Du.ne' he.Dv.ne' (by rw [q3]; exact dx.ne') (by rw [q4]; exact dy.ne') (by rw [rk]; exact rk0.ne'), ku, kv, kuv, rk, q1, q2, q3, q4] at hF
    have e0 : (0 : ℝ) < 3 * r.s.n - 2 := by linarith
    have hF := nonneg_of_mul_nonneg_right hF (by positivity)
    have DD := mul_pos he.Du he.Dv
    have z1 := mul_nonneg (show 0 ≤ y1 + y5 * ((m + apR x.1.1 p) * (m' + apR y.1.1 p')) by positivity) (sub_nonneg.2 he.h1)
    have z2 := mul_nonneg (show 0 ≤ y2 + y6 * ((m + apR x.1.1 p) * (m' + apR y.1.1 p')) by positivity) (sub_nonneg.2 he.h2)
    have z3 := mul_nonneg p3 (sub_nonneg.2 he.g)
    have z4 := mul_nonneg p4 (sub_nonneg.2 he.g')
    refine nonneg_of_mul_nonneg_right (a := 4096 * ((m + apR x.1.1 p) * (m' + apR y.1.1 p'))) ?_ (by positivity)
    linarith
  rcases pair_ok hs hx hy hh with h | h
  · exact key x y hx hy h p m p' m' hu hv he
  · have := key y x hy hx h p' m' p m hv hu he.symm
    rw [CK_symm, show KW r y.1.2 x.1.2 = KW r x.1.2 y.1.2 by unfold KW; ring] at this
    linarith

/-- **(EI)** -/
lemma EI (hs : Good3 r) {a b : ℝ} (hab : AB r.s.n a b) {c c' : Cell} {w w' : ℤ} (hcw : (c, w) ∈ r.wcells) (hcw' : (c', w') ∈ r.wcells) {d d' : ℕ} (hd : c.d1 ≤ d ∧ d ≤ c.d2)
    (hd' : c'.d1 ≤ d' ∧ d' ≤ c'.d2) {p m p' m' t : ℝ} (hm : 0 ≤ m) (hm' : 0 ≤ m') (hu : InC r.s c p m) (hv : InC r.s c' p' m') (he : Edg r.s a b c c' p m p' m' t) :
    0 ≤ eR a b r.s.Q c p m d d' (muR c' p' m') (nuR c' p' m') p' t + eR a b r.s.Q c' p' m' d' d (muR c p m) (nuR c p m) p t
        - CK (KW r w w) (KW r w' w') (KW r w w') (muR c p m) (nuR c p m) p (muR c' p' m') (nuR c' p' m') p' d d' t := by
  have sc := sc_of_static hs.st
  have hc : c ∈ r.s.cells := (List.of_mem_zip hcw).1
  have hc' : c' ∈ r.s.cells := (List.of_mem_zip hcw').1
  obtain ⟨-, -, q0, -, -, ⟨a1, a2, -, -⟩, H⟩ := mult_ok sc hc hu
  obtain ⟨-, -, q0', -, -, ⟨b1, b2, -, -⟩, H'⟩ := mult_ok sc hc' hv
  cases hh : (c.hand && c'.hand)
  · -- interpolation from the four corners
    have base : ∀ e ∈ [c.d2, c.d1], ∀ e' ∈ [c'.d2, c'.d1], 0 ≤ eR a b r.s.Q c p m (e : ℕ) (e' : ℕ) (muR c' p' m') (nuR c' p' m') p' t
        + eR a b r.s.Q c' p' m' (e' : ℕ) (e : ℕ) (muR c p m) (nuR c p m) p t
        - CK (KW r w w) (KW r w' w') (KW r w w') (muR c p m) (nuR c p m) p (muR c' p' m') (nuR c' p' m') p' (e : ℕ) (e' : ℕ) t := by
      intro e he1 e' he2
      refine EI0 hs hab (x := ((c, w), e)) (y := ((c', w'), e')) (List.mem_flatMap.2 ⟨(c, w), hcw, ?_⟩) (List.mem_flatMap.2 ⟨(c', w'), hcw', ?_⟩) hh hu hv he
      · simpa using he1
      · simpa using he2
    have r0 : ∀ {x : ℕ}, 2 ≤ x → (0 : ℝ) < x := fun h => Nat.cast_pos.2 (by omega)
    have le : ∀ {x y : ℕ}, x ≤ y → (x : ℝ) ≤ y := fun h => Nat.cast_le.2 h
    have step : ∀ e' ∈ [c'.d2, c'.d1], 0 ≤ eR a b r.s.Q c p m d (e' : ℕ) (muR c' p' m') (nuR c' p' m') p' t
        + eR a b r.s.Q c' p' m' (e' : ℕ) d (muR c p m) (nuR c p m) p t
        - CK (KW r w w) (KW r w' w') (KW r w w') (muR c p m) (nuR c p m) p (muR c' p' m') (nuR c' p' m') p' d (e' : ℕ) t := by
      intro e' he2
      refine deg_interp a b r.s.Q c c' p m p' m' d e' c.d1 c.d2 t (KW r w w) (KW r w' w') (KW r w w') (r0 a1) (le hd.1) (le hd.2) (r0 ?_) q0' (base _ (by simp) e' he2) (base _ (by simp) e' he2)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he2; omega
    have := deg_interp a b r.s.Q c' c p' m' p m d' d c'.d1 c'.d2 t (KW r w' w') (KW r w w) (KW r w w') (r0 b1) (le hd'.1) (le hd'.2) (r0 (by omega)) q0
      (by have := step c'.d1 (by simp); rw [CK_symm] at this; linarith) (by have := step c'.d2 (by simp); rw [CK_symm] at this; linarith)
    rw [CK_symm] at this; linarith
  · -- Lemma H
    simp only [Bool.and_eq_true] at hh
    have w0 : ∀ {c : Cell} {w : ℤ}, (c, w) ∈ r.wcells → c.hand = true → w = 0 := fun {c w} h h' => by
      have := List.all_eq_true.1 hs.hand _ h
      simpa [h'] using this
    have ck0 : CK (KW r w w) (KW r w' w') (KW r w w') (muR c p m) (nuR c p m) p (muR c' p' m') (nuR c' p' m') p' d d' t = 0 := by
      rw [w0 hcw hh.1, w0 hcw' hh.2]; simp [CK, KW]
    rw [ck0, sub_zero]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H hh.1
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := H' hh.2
    have sg := hu.sg
    have sg' := hv.sg
    have Du := he.Du
    have Dv := he.Dv
    have k1 := he.h1
    have k2 := he.h2
    have g := he.g
    have g' := he.g'
    have b1 := hab.b1
    have aa : 1 / 2 ≤ a := by linarith [hab.ba]
    have hx : ∀ {e : ℕ} {P : ℝ}, 2 ≤ e → e + 1 ≤ r.s.n → 0 ≤ P → a * P ≤ b * P * (1 + 1 / e) := by
      intro e P e2 en P0
      have e2 : (2 : ℝ) ≤ e := by exact_mod_cast e2
      have en : (e : ℝ) + 1 ≤ r.s.n := by exact_mod_cast en
      have : a ≤ b * (1 + 1 / e) := by
        have h : b * (1 + 1 / (e : ℝ)) = b * (e + 1) / e := by field_simp
        rw [h, le_div_iff₀ (by linarith)]
        have := hab.abn
        have := hab.ab
        nlinarith [hab.ba]
      nlinarith
    simp only [h1, g1, Bool.false_eq_true, if_false, eR, apR, muR, nuR, GR, h3, h4, h5, h6, g3, g4, g5, g6] at sg sg' Du Dv k1 k2 g g' ⊢
    have x1 := hx (P := -p) (by omega) (by omega : d + 1 ≤ r.s.n) (by linarith)
    have x2 := hx (P := -p') (by omega) (by omega : d' + 1 ≤ r.s.n) (by linarith)
    have y1 : 0 ≤ b * -p := mul_nonneg (by linarith) (by linarith)
    have y2 : 0 ≤ b * -p' := mul_nonneg (by linarith) (by linarith)
    have := Bdg.lemmaH aa hab.a1 hm hm' (show 0 ≤ -p by linarith) (show 0 ≤ -p' by linarith) Du Dv (by linarith) (by linarith) k1
      (by rw [← sub_eq_add_neg, ← sub_eq_add_neg]; exact k2)
    have z1 : (m + b * -p) * (1 + 1 / (d : ℝ)) = m + m / d + b * -p * (1 + 1 / d) := by ring
    have z2 : (m' + b * -p') * (1 + 1 / (d' : ℝ)) = m' + m' / d' + b * -p' * (1 + 1 / d') := by ring
    rw [z1, z2]
    linarith
end Cov

/-- If all degrees are at least 2 and all `G_v < a`, then some `T_v ≥ 0`. -/
lemma exists_T {r : Par3} (hs : Good3 r) {a b : ℝ} (hab : AB r.s.n a b) {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p : V → ℝ} {M N : Matrix V V ℝ} (h : Pair G p M N)
    (hd : ∀ u, 2 ≤ G.degree u) (hp : ∀ u, (G.degree u : ℝ) - r.s.cN / r.s.cD ≤ p u) (hG : ∀ u, M u u - b * p u < a) :
    ∃ v, 0 ≤ (M v v - b * p v) + ∑ u ∈ G.neighborFinset v, (M u u - b * p u)
      + (∑ w ∈ far G v, M v w ^ 2) / max (M v v) (N v v) - a * G.degree v := by
  have sc := sc_of_static hs.st
  have b1 := hab.b1
  have a1 := hab.a1
  have ba := hab.ba
  have hab2 := hab.ab
  have n3 := hab.n3
  set ρ : ℝ := r.s.n / (r.s.n - 1) with hρ
  have pos : (0 : ℝ) < r.s.n - 1 := by linarith
  have ρb : b * ρ = a := by rw [hρ, ← mul_div_assoc, ← hab.abn]; field_simp
  have ρ1 : ρ = 1 + 1 / (r.s.n - 1) := by rw [hρ]; field_simp; ring
  have ρ0 : 1 ≤ ρ := by rw [ρ1]; have : 0 < 1 / ((r.s.n : ℝ) - 1) := by positivity
                        linarith
  -- bounds for the state of a vertex
  have pu : ∀ u, p u ≤ 2 := fun u => by
    by_contra hc; push Not at hc
    have := h.diag u; have := h.N0 u; have := hG u
    nlinarith [mul_nonneg (show 0 ≤ 1 - b by linarith) (show 0 ≤ p u - 2 by linarith)]
  have pl : ∀ u, -ρ ≤ p u := fun u => by
    by_contra hc; push Not at hc
    have := h.M0 u; have := hG u
    nlinarith [mul_nonneg (show 0 ≤ b by linarith) (show 0 ≤ -ρ - p u by linarith)]
  have Mb : ∀ u, M u u ≤ 2 := fun u => by
    have := mul_le_mul_of_nonneg_left (pu u) (show 0 ≤ b by linarith)
    linarith [hG u]
  have Nb : ∀ u, N u u ≤ ρ := fun u => by
    have h1 := h.diag u; have := hG u
    rcases le_total 0 (p u) with h0 | h0
    · have := mul_nonneg (show 0 ≤ 1 - b by linarith) h0
      linarith
    · have := mul_nonneg (show 0 ≤ 1 - b by linarith) (show 0 ≤ p u + ρ by linarith [pl u])
      linarith
  -- choose a cell for every vertex
  have wex : ∀ c ∈ r.s.cells, ∃ w, (c, w) ∈ r.wcells := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
    exact ⟨r.ws[i]'(by rw [hs.len]; exact hi), List.mem_iff_getElem.2 ⟨i, by simp [Par3.wcells, hs.len, hi], by simp [Par3.wcells]⟩⟩
  have cell0 : ∀ u, ∃ c ∈ r.s.cells, c.d1 ≤ G.degree u ∧ G.degree u ≤ c.d2 ∧ InC r.s c (p u) (min (M u u) (N u u)) := by
    intro u
    have h1 := h.diag u; have := hG u
    refine cover sc hab (hd u) (hp u) (pl u) (pu u) (le_min (h.M0 u) (h.N0 u)) (fun h0 => ?_) (fun h0 => ?_)
    · rw [min_eq_right (by linarith)]; linarith
    · rw [min_eq_left (by linarith)]; linarith
  choose c hc hc1 hc2 hin using cell0
  choose w hw using fun u => wex (c u) (hc u)
  -- the kernel
  let K : Matrix V V ℝ := Matrix.of fun u v => ∑ i : Fin 1, (fun _ => (r.th : ℝ) / (r.thD * (r.Qw * r.Qw))) i * (fun _ u => ((w u : ℤ) : ℝ)) i u * (fun _ u => ((w u : ℤ) : ℝ)) i v
  have hK : K.PosSemidef := posSemidef_gram (V := V) (fun _ : Fin 1 => (r.th : ℝ) / (r.thD * (r.Qw * r.Qw))) (fun _ => by positivity) (fun _ u => ((w u : ℤ) : ℝ))
  have hKe : ∀ u v, K u v = KW r (w u) (w v) := fun u v => by simp only [K, Matrix.of_apply, Fin.sum_univ_one, KW]; ring
  have hS := h.schur (fun u => by have := hd u; omega) hK
  set m : V → ℝ := fun u => min (M u u) (N u u) with hm
  have m0 : ∀ u, 0 ≤ m u := fun u => le_min (h.M0 u) (h.N0 u)
  have st : ∀ u, M u u = muR (c u) (p u) (m u) ∧ N u u = nuR (c u) (p u) (m u) ∧ max (M u u) (N u u) = m u + apR (c u) (p u) ∧
      M u u - b * p u = GR b (c u) (p u) (m u) := by
    intro u
    have h1 := h.diag u
    have sg := (hin u).sg
    unfold muR nuR apR GR
    split_ifs at sg ⊢
    · have e : m u = N u u := min_eq_right (by linarith)
      rw [e, max_eq_left (by linarith)]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · have e : m u = M u u := min_eq_left (by linarith)
      rw [e, max_eq_right (by linarith)]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have Dp : ∀ u, 0 < m u + apR (c u) (p u) := fun u => by
    obtain ⟨w', hw'⟩ := (G.degree_pos_iff_exists_adj u).1 (by have := hd u; omega)
    rw [← (st u).2.2.1]; exact h.D_pos hw'
  let E : V → V → ℝ := fun u v => eR a b r.s.Q (c u) (p u) (m u) (G.degree u) (G.degree v) (M v v) (N v v) (p v) (-M u v)
  -- the edge inequality
  let S : V → V → ℝ := fun u v => K u u * M u u * p u * (M u u + N u u) / G.degree u + K u u * N u u * ((-M u v) * (1 + M u v)) - K u v * (-M u v) ^ 3
  have hE : ∀ u, ∀ v ∈ G.neighborFinset u, 0 ≤ (E u v - S u v) + (E v u - S v u) := by
    intro u v huv
    have huv : G.Adj u v := by simpa using huv
    have mM := minor h.hM u v
    have mN := minor h.hN u v
    rw [h.adj huv] at mN
    have t1 : (-M u v) ^ 2 ≤ 2 ^ 2 := by
      have := mul_le_mul (Mb u) (Mb v) (h.M0 v) (by norm_num)
      linarith
    have t2 : (1 + M u v) ^ 2 ≤ ρ ^ 2 := by
      have := mul_le_mul (Nb u) (Nb v) (h.N0 v) (by linarith)
      linarith
    have t2' := (abs_le.1 (abs_le_of_sq_le_sq t2 (by linarith))).2
    have := EI hs hab (hw u) (hw v) ⟨hc1 u, hc2 u⟩ ⟨hc1 v, hc2 v⟩ (m0 u) (m0 v) (hin u) (hin v) (t := -M u v)
      ⟨Dp u, Dp v, by rw [ρ1] at t2'; linarith, (abs_le.1 (abs_le_of_sq_le_sq t1 (by norm_num))).2,
        by rw [← (st u).1, ← (st v).1]; linarith, by rw [← (st u).2.1, ← (st v).2.1]; linarith,
        by rw [← (st u).2.2.2]; exact (hG u).le, by rw [← (st v).2.2.2]; exact (hG v).le⟩
    rw [← (st u).1, ← (st v).1, ← (st u).2.1, ← (st v).2.1] at this
    have e : E v u = eR a b r.s.Q (c v) (p v) (m v) (G.degree v) (G.degree u) (M u u) (N u u) (p u) (-M u v) := by
      show eR a b r.s.Q (c v) (p v) (m v) (G.degree v) (G.degree u) (M u u) (N u u) (p u) (-M v u) = _
      rw [h.Mc v u]
    have k : K v u = K u v := by rw [hKe, hKe]; unfold KW; ring
    rw [e]
    simp only [S]
    rw [h.Mc v u, k, hKe u v, hKe u u, hKe v v]
    unfold CK at this
    refine this.trans (le_of_eq ?_)
    simp only [E]
    ring
  have hEsum : 0 ≤ ∑ u, ∑ v ∈ G.neighborFinset u, E u v := by
    have h1 := Finset.sum_nonneg fun u (_ : u ∈ (univ : Finset V)) => Finset.sum_nonneg (hE u)
    have h2 := sum_adj_comm G E
    have h3 := sum_adj_comm G S
    have h4 : 0 ≤ ∑ u, ∑ v ∈ G.neighborFinset u, S u v := hS
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1
    linarith
  -- sum at each vertex
  have hV : ∀ u, ∑ v ∈ G.neighborFinset u, E u v
      ≤ (G.degree u + 1) * (M u u - b * p u) - a * G.degree u + (∑ w ∈ far G u, M u w ^ 2) / max (M u u) (N u u) := by
    intro u
    obtain ⟨k, l, q, rn, r0, -, -⟩ := mult_ok sc (hc u) (hin u)
    have := Bdg.vertex_sum h u (by have := hd u; omega) a b r.s.Q (c u) (m u) (m0 u) (st u).1 (st u).2.1 (hin u).sg (Dp u) k.2 l q rn r0
    rw [(st u).2.2.1, (st u).2.2.2]; exact this
  have hsum := Finset.sum_le_sum fun u (_ : u ∈ (univ : Finset V)) => hV u
  by_contra hcon
  push Not at hcon
  have hneg := Finset.sum_lt_sum_of_nonempty (univ_nonempty (α := V)) fun v _ => hcon v
  have e : ∑ v, ((M v v - b * p v) + ∑ u ∈ G.neighborFinset v, (M u u - b * p u)
      + (∑ w ∈ far G v, M v w ^ 2) / max (M v v) (N v v) - a * G.degree v)
      = ∑ u, ((G.degree u + 1) * (M u u - b * p u) - a * G.degree u + (∑ w ∈ far G u, M u w ^ 2) / max (M u u) (N u u)) := by
    have h2 := sum_adj_comm G fun u _ => M u u - b * p u
    simp only [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul] at h2
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, add_mul, one_mul] at h2 ⊢
    linarith
  rw [e] at hneg
  simp only [Finset.sum_const_zero] at hneg
  linarith

/-- **The inequality (S_c)**: if `p u ≥ deg u - c` for all `u`, then `tr (diagonal p - A)^+ ≥ a τ + b tr p`. -/
theorem ind {r : Par3} (hs : Good3 r) {a b : ℝ} (hab : AB r.s.n a b) (k : ℕ) : ∀ (V : Type u) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ), Fintype.card V = k → (∀ u, (G.degree u : ℝ) - r.s.cN / r.s.cD ≤ p u) →
    ∀ M N : Matrix V V ℝ, Pair G p M N → Claim a b G p M := by
  have b1 := hab.b1
  have a1 := hab.a1
  have ba := hab.ba
  have hab2 := hab.ab
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro V _ _ G _ p hk hp M N h
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨∅, by simp, by simp [Matrix.trace]⟩
  have IH : ∀ (S : Finset V), S.card < Fintype.card V → ∀ (M' N' : Matrix {u // u ∈ S} {u // u ∈ S} ℝ),
      Pair (G.comap (Subtype.val : {u // u ∈ S} → V)) (fun u => p u) M' N' →
      Claim a b (G.comap (Subtype.val : {u // u ∈ S} → V)) (fun u => p u) M' := by
    intro S hS M' N' h'
    refine ih _ (by rw [← hk]; exact hS) _ _ _ (Fintype.card_coe S) (fun v => ?_) M' N' h'
    have : ((G.comap (Subtype.val : {u // u ∈ S} → V)).degree v : ℝ) ≤ G.degree (v : V) := by exact_mod_cast comap_deg_le G S v
    linarith [hp v]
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
      have s1 := mul_nonneg (show 0 ≤ 1 - b by linarith) (show 0 ≤ M x x + M y y + N x x + N y y - 2 by linarith)
      have s2 := mul_nonneg (show 0 ≤ 2 * b - 1 by linarith) (show 0 ≤ N x x + N y y by linarith)
      have d1 := h.diag x; have d2 := h.diag y
      rw [← d1, ← d2]
      linarith
  push Not at h3
  -- (iv) all degrees are at least 2
  obtain ⟨v, hv⟩ := exists_T hs hab h (fun u => by have := h1 u; have := h3 u; omega) hp h2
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

/-- An accepted certificate for `n` and `c = cN/cD` proves `LE(G) ≥ 4n/(3n-2) τ(G)` for mean degree at most `c`. -/
theorem lapEnergy_of_good {r : Par3} (hs : Good3 r) {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : 2 * (G.edgeFinset.card : ℝ) / Fintype.card V ≤ r.s.cN / r.s.cD) :
    4 * r.s.n / (3 * r.s.n - 2) * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  obtain ⟨M, N, hM, hN, hMN, hX, tM, tN, -⟩ := parts (G.isHermitian_lapMatrix ℝ) (2 * (G.edgeFinset.card : ℝ) / Fintype.card V)
  have hX2 : M - N = diagonal (fun u => (G.degree u : ℝ) - 2 * (G.edgeFinset.card : ℝ) / Fintype.card V) - G.adjMatrix ℝ := by
    rw [hX]; ext a b
    by_cases h : a = b <;> simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, h]
  obtain ⟨I, hI, h⟩ := ind hs (AB.mk' r.s.n (sc_of_static hs.st).n3) _ V G _ rfl (fun u => by linarith) M N ⟨hM, hN, hMN, hX2⟩
  have hα : (I.card : ℝ) ≤ G.indepNum := by exact_mod_cast hI.card_le_indepNum
  have htr : M.trace - N.trace = 0 := by
    rw [← Matrix.trace_sub, hX2, Matrix.trace_sub, Matrix.trace_diagonal, sum_shift G]; simp
  rw [sum_shift G] at h
  have : lapEnergy G = M.trace + N.trace := by
    rw [tM, tN, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => abs_split _ _
  rw [this]
  have n3 : (3 : ℝ) ≤ r.s.n := by exact_mod_cast (sc_of_static hs.st).n3
  have e : (4 * r.s.n / (3 * r.s.n - 2) : ℝ) = 2 * (2 * r.s.n / (3 * r.s.n - 2)) := by ring
  have : 0 ≤ 2 * (r.s.n : ℝ) / (3 * r.s.n - 2) := div_nonneg (by linarith) (by linarith)
  have := mul_le_mul_of_nonneg_left hα this
  rw [e]; linarith
end Bds
