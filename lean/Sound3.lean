/- Soundness of Check3.lean: an accepted certificate proves the edge inequality on the whole root box. -/
import Sound2
import RootData

open Finset
open Kron

namespace Edge3

variable {n : ℕ} {S : ℕ → ℕ} {z : ℕ → ℝ} {α β : Type*}

def Sd.map (f : α → β) (s : Sd α) : Sd β :=
  ⟨f s.A0, f s.At, f s.ZE, f s.ZX, f s.cost, f s.De, f s.pDe, f s.nDe, f s.one, f s.mu, f s.nu, f s.D, f s.Dmu, f s.Dnu,
    f s.peel, f s.low, f s.lf, f s.lv⟩

/-- continuous functions as a model -/
def cops : Ops {f : ℝ → ℝ // Continuous f} where
  add a b := ⟨fun d => a.1 d + b.1 d, a.2.add b.2⟩
  sub a b := ⟨fun d => a.1 d - b.1 d, a.2.sub b.2⟩
  mul a b := ⟨fun d => a.1 d * b.1 d, a.2.mul b.2⟩
  int k := ⟨fun _ => (k : ℝ), continuous_const⟩

macro "side_cases" C:term ", " f:term : tactic =>
  `(tactic| (unfold side; cases ($C).pos <;> cases ($f) <;> cases Nat.beq ($C).cl 2 <;> cases Nat.beq ($C).cl 1 <;> rfl))

set_option maxHeartbeats 4000000
lemma side_x (C : Cell) (f : Bool) (d : ℕ) (a1 a2 a3 a4 a5 a6 : SubR n S z) :
    (side (sops n S z) C f d a1 a2 a3 a4 a5 a6).map SubR.x = side zops C f d a1.x a2.x a3.x a4.x a5.x a6.x := by
  side_cases C, f
lemma side_b (C : Cell) (f : Bool) (d : ℕ) (a1 a2 a3 a4 a5 a6 : SubR n S z) :
    (side (sops n S z) C f d a1 a2 a3 a4 a5 a6).map SubR.b = side bops C f d a1.b a2.b a3.b a4.b a5.b a6.b := by
  side_cases C, f
lemma side_g (C : Cell) (f : Bool) (d : ℕ) (a1 a2 a3 a4 a5 a6 : SubR n S z) :
    (side (sops n S z) C f d a1 a2 a3 a4 a5 a6).map SubR.g = side gops C f d a1.g a2.g a3.g a4.g a5.g a6.g := by
  side_cases C, f
lemma side_r (C : Cell) (f : Bool) (d : ℕ) (a1 a2 a3 a4 a5 a6 : SubR n S z) :
    (side (sops n S z) C f d a1 a2 a3 a4 a5 a6).map SubR.r = side rops C f d a1.r a2.r a3.r a4.r a5.r a6.r := by
  side_cases C, f
lemma side_c (C : Cell) (f : Bool) (d : ℕ) (a1 a2 a3 a4 a5 a6 : {f : ℝ → ℝ // Continuous f}) (x : ℝ) :
    (side cops C f d a1 a2 a3 a4 a5 a6).map (fun g => g.1 x)
      = side rops C f d (a1.1 x) (a2.1 x) (a3.1 x) (a4.1 x) (a5.1 x) (a6.1 x) := by
  side_cases C, f

macro "F_cases" C:term : tactic =>
  `(tactic| (unfold F half; cases Nat.beq ($C).cl 0 <;> cases ($C).pos <;> rfl))

section
variable (Cu Cv : Cell) (u v : Sd (SubR n S z)) (T ht hy d he zu zv : SubR n S z) (Y : ℕ → SubR n S z)
lemma F_x : (F (sops n S z) Cu Cv u v T ht hy d he zu zv Y).x
    = F zops Cu Cv (u.map SubR.x) (v.map SubR.x) T.x ht.x hy.x d.x he.x zu.x zv.x (fun i => (Y i).x) := by F_cases Cu
lemma F_b : (F (sops n S z) Cu Cv u v T ht hy d he zu zv Y).b
    = F bops Cu Cv (u.map SubR.b) (v.map SubR.b) T.b ht.b hy.b d.b he.b zu.b zv.b (fun i => (Y i).b) := by F_cases Cu
lemma F_g : (F (sops n S z) Cu Cv u v T ht hy d he zu zv Y).g
    = F gops Cu Cv (u.map SubR.g) (v.map SubR.g) T.g ht.g hy.g d.g he.g zu.g zv.g (fun i => (Y i).g) := by F_cases Cu
lemma F_r : (F (sops n S z) Cu Cv u v T ht hy d he zu zv Y).r
    = F rops Cu Cv (u.map SubR.r) (v.map SubR.r) T.r ht.r hy.r d.r he.r zu.r zv.r (fun i => (Y i).r) := by F_cases Cu
end
lemma F_c (Cu Cv : Cell) (u v : Sd {f : ℝ → ℝ // Continuous f}) (T ht hy d he zu zv : {f : ℝ → ℝ // Continuous f})
    (Y : ℕ → {f : ℝ → ℝ // Continuous f}) (x : ℝ) : (F cops Cu Cv u v T ht hy d he zu zv Y).1 x
    = F rops Cu Cv (u.map (fun g => g.1 x)) (v.map (fun g => g.1 x)) (T.1 x) (ht.1 x) (hy.1 x) (d.1 x) (he.1 x)
        (zu.1 x) (zv.1 x) (fun i => (Y i).1 x) := by F_cases Cu

/-! Degrees -/
def cz (pos : Bool) (cl : ℕ) : Cell := ⟨cl, pos, false, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩

lemma deg_closed : ∀ p ∈ [true, false], ∀ p' ∈ [true, false], ∀ cl ∈ [0, 1, 2], ∀ cl' ∈ [0, 1, 2],
    ∀ o ∈ opts cl, ∀ o' ∈ opts cl', ∀ i ∈ [0, 1, 2, 3, 4, 5],
    Nat.ble (Fall gops (cz p cl) (cz p' cl') o.1 0 o'.1 0 (gvar 0) (gvar 0) (gvar 1) (gvar 1) (gvar 2) (gvar 2) (gvar 3)
      (gvar 3) (gvar 4) (gvar 4) (gvar 5) (gvar 5) (fun _ => 0) (fun _ => 0) (fun _ _ => 0) i)
      ((degs (cnt o.1 o'.1)).getD i 0) = true := by decide +kernel

lemma side_deg (C : Cell) (f : Bool) (d : ℕ) (a1 a2 a3 a4 a5 a6 : ℕ → ℕ) :
    side gops C f d a1 a2 a3 a4 a5 a6 = side gops (cz C.pos C.cl) f 0 a1 a2 a3 a4 a5 a6 := by
  unfold side cz
  cases C.pos <;> cases f <;> cases Nat.beq C.cl 2 <;> cases Nat.beq C.cl 1 <;> rfl

lemma F_deg (Cu Cv : Cell) (u v : Sd (ℕ → ℕ)) (T ht hy he zu zv : ℕ → ℕ) (k k' : ℤ) (Y : ℕ → ℕ → ℕ) :
    F gops Cu Cv u v T ht hy (gops.int k) he zu zv Y
      = F gops (cz Cu.pos Cu.cl) (cz Cv.pos Cv.cl) u v T ht hy (gops.int k') he zu zv Y := by
  unfold F half cz
  cases Cu.pos <;> cases Nat.beq Cu.cl 0 <;> rfl

lemma Fall_deg (Cu Cv : Cell) (hu : Cu.cl ≤ 2) (hv : Cv.cl ≤ 2) {ou ov : Bool × ℕ} (h1 : ou ∈ opts Cu.cl) (h2 : ov ∈ opts Cv.cl)
    (i : ℕ) (hi : i < 6) :
    Fall gops Cu Cv ou.1 ou.2 ov.1 ov.2 (gvar 0) (gvar 0) (gvar 1) (gvar 1) (gvar 2) (gvar 2) (gvar 3)
      (gvar 3) (gvar 4) (gvar 4) (gvar 5) (gvar 5) (fun _ => 0) (fun _ => 0) (fun _ _ => 0) i
      ≤ (degs (cnt ou.1 ov.1)).getD i 0 := by
  have e : Fall gops Cu Cv ou.1 ou.2 ov.1 ov.2 (gvar 0) (gvar 0) (gvar 1) (gvar 1) (gvar 2) (gvar 2) (gvar 3)
      (gvar 3) (gvar 4) (gvar 4) (gvar 5) (gvar 5) (fun _ => 0) (fun _ => 0) (fun _ _ => 0)
      = Fall gops (cz Cu.pos Cu.cl) (cz Cv.pos Cv.cl) ou.1 0 ov.1 0 (gvar 0) (gvar 0) (gvar 1) (gvar 1) (gvar 2) (gvar 2) (gvar 3)
      (gvar 3) (gvar 4) (gvar 4) (gvar 5) (gvar 5) (fun _ => 0) (fun _ => 0) (fun _ _ => 0) := by
    unfold Fall
    rw [side_deg Cu, side_deg Cv, F_deg Cu Cv _ _ _ _ _ _ _ _ _ (Int.ofNat (Nat.mul 0 0))]
  rw [e]
  exact Nat.le_of_ble_eq_true (deg_closed _ (by cases Cu.pos <;> simp) _ (by cases Cv.pos <;> simp) _
    (by interval_cases Cu.cl <;> simp) _ (by interval_cases Cv.cl <;> simp) _ h1 _ h2 i (by simp; omega))

/-! Homogeneity -/

lemma side_hom (C : Cell) (f : Bool) (d : ℕ) (p hp m hm y hy : ℝ) :
    let s := side rops C f d (p * hp) hp (m * hm) hm (y * hy) hy
    let s' := side rops C f d p 1 m 1 y 1
    let e := fac rops f hy
    let r := hp ^ 4 * hm ^ 3
    (s.A0 = r * hy ^ 2 * e * s'.A0 ∧ s.At = r * hy ^ 2 * e * s'.At ∧ s.ZE = r * hy ^ 2 * e * s'.ZE ∧
      s.ZX = r * hy ^ 2 * e * s'.ZX ∧ s.cost = r * hy ^ 2 * e * s'.cost) ∧
    (s.De = r * e * s'.De ∧ s.pDe = r * e * s'.pDe ∧ s.nDe = r * e * s'.nDe) ∧
    (s.one = r * s'.one ∧ s.mu = r * s'.mu ∧ s.nu = r * s'.nu ∧ s.D = r * s'.D ∧ s.Dmu = r * s'.Dmu ∧ s.Dnu = r * s'.Dnu) ∧
    (s.peel = r * hy ^ 2 * s'.peel ∧ s.low = r * hy ^ 2 * s'.low ∧ s.lf = r * hy ^ 2 * s'.lf ∧ s.lv = r * hy ^ 2 * s'.lv) := by
  unfold side fac
  cases C.pos <;> cases f <;> cases Nat.beq C.cl 2 <;> cases Nat.beq C.cl 1 <;>
    simp only [Bool.cond_true, Bool.cond_false, rops] <;>
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> push_cast <;> ring

end Edge3
