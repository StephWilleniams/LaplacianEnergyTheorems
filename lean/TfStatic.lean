/- The static conditions of a certificate for triangle-free graphs. -/
import TfEdge
namespace Tf

def cellOK (S : Cert) (C : Cell) : Bool :=
  let k := fun (p : Int) => C.k0 * S.Pd + C.k1 * p
  let r := fun (p : Int) => C.r0 * S.Pd + C.r1 * p
  let l := fun (p m : Int) => C.l0 * (S.Pd * S.U) + C.l1 * (p * S.U) + C.l2 * (m * S.Pd)
  let q := fun (p m : Int) => C.q0 * (S.Pd * S.U) + C.q1 * (p * S.U) + C.q2 * (m * S.Pd)
  decide (C.p0 < C.p1 ∧ 0 < C.m1 ∧ 0 < C.w ∧ 0 ≤ C.L ∧ 0 ≤ C.M ∧ 0 ≤ C.Y ∧ 0 ≤ C.Z) &&
  (decide (if C.pos then 0 ≤ C.p0 else C.p1 ≤ 0) &&
  (decide (0 ≤ k C.p0 ∧ 0 ≤ k C.p1 ∧ k C.p0 ≤ C.w * S.Pd ∧ k C.p1 ≤ C.w * S.Pd ∧ 0 ≤ r C.p0 ∧ 0 ≤ r C.p1) &&
  (decide (0 ≤ l C.p0 0 ∧ 0 ≤ l C.p1 0 ∧ 0 ≤ l C.p0 C.m1 ∧ 0 ≤ l C.p1 C.m1 ∧ 0 ≤ q C.p0 0 ∧ 0 ≤ q C.p1 0 ∧ 0 ≤ q C.p0 C.m1 ∧ 0 ≤ q C.p1 C.m1) &&
  decide (if C.inf then C.Y = 0 ∧ C.Z = 0 ∧ C.ds = [C.ds.headD 0, 0] ∧ 0 < C.ds.headD 0 else 0 ∉ C.ds))))

/-- the cells with `f C`, in the given order, cover `p` from `cur/Pd` to `PM`, and `m` up to the bound given by `G ≤ a` -/
def cov (S : Cert) (f : Cell → Bool) : Int → List Cell → Bool
  | _, [] => false
  | cur, C :: l => bif f C then
      decide (C.p0 ≤ cur) && (decide ((if C.pos then (S.R.a * S.Pd - (S.R.Q - S.R.b) * C.p0) * S.U else (S.R.a * S.Pd + S.R.b * C.p1) * S.U) ≤ C.m1 * (S.R.Q * S.Pd)) &&
        (decide (S.R.PM * S.Pd ≤ C.p1 * S.R.Q) || cov S f C.p1 l))
    else cov S f cur l

/-- the cell contains states of degree `d` -/
def Cell.has (d : Nat) (C : Cell) : Bool := bif C.inf then decide (C.ds.headD 0 ≤ d) else decide (d ∈ C.ds)

def static (S : Cert) (top : Nat) : Bool :=
  decide (0 < S.R.Q ∧ 0 < S.Pd ∧ 0 < S.U ∧ 0 < S.W ∧ 0 < S.tD ∧ 0 < S.R.b ∧ S.R.a = 2 * S.R.b ∧ 2 * S.R.b < S.R.Q ∧ S.R.PM * (S.R.Q - S.R.b) = S.R.a * S.R.Q ∧ S.R.PN = 2 * S.R.Q ∧
    S.R.PM * S.tD ≤ S.tN * S.R.Q ∧ S.R.PM ≤ 2 * S.R.Q) &&
  (S.cells.all (cellOK S) && (match S.c with
    | some c => (List.range (c + 2)).all fun d => decide (d < 2) || cov S (Cell.has d) (max (-(2 * S.Pd)) ((d - c) * S.Pd)) S.cells
    | none => ((List.range top).all fun d => decide (d < 2) || cov S (Cell.has d) (-(2 * S.Pd)) S.cells) && cov S (fun C => C.inf && Cell.has top C) (-(2 * S.Pd)) S.cells))

/-- pair number `(x, x + y)` has an accepted tree -/
def Acc (S : Cert) (x y : Nat) : Prop := ∀ u v, S.states[x]? = some u → S.states[x + y]? = some v → ∃ T, okPair S u v T = true

/-- the certificate is complete and correct -/
structure Good (S : Cert) (top : Nat) : Prop where
  st : static S top = true
  acc : ∀ x y, x + y < S.states.length → Acc S x y

theorem okRow_sound {S : Cert} {x : St} : ∀ {l : List St} {ts : List Tree}, okRow S x l ts = true → ∀ (i : Nat) (v : St), l[i]? = some v → ∃ T, okPair S x v T = true
  | [], _, _, i, v, h => by simp at h
  | _ :: _, [], h, _, _, _ => by simp [okRow] at h
  | y :: l, t :: ts, h, i, v, hv => by
    simp only [okRow, Bool.and_eq_true] at h
    cases i with
    | zero => simp at hv; subst hv; exact ⟨t, h.1⟩
    | succ i => exact okRow_sound h.2 i v (by simpa using hv)

/-- the check used in the generated files -/
theorem acc_of_part {S : Cert} {x sk n : Nat} {ts : List Tree} (h : (match S.states.drop x with | [] => false | y :: l => okRow S y (((y :: l).drop sk).take n) ts) = true)
    {y : Nat} (h1 : sk ≤ y) (h2 : y < sk + n) : Acc S x y := by
  intro u v hu hv
  have e : S.states.drop x = u :: S.states.drop (x + 1) := by
    obtain ⟨hx, rfl⟩ := List.getElem?_eq_some_iff.1 hu
    exact List.drop_eq_getElem_cons hx
  rw [e] at h
  simp only at h
  rw [← e, List.drop_drop] at h
  refine okRow_sound h (y - sk) v ?_
  rw [List.getElem?_take, if_pos (by omega), List.getElem?_drop, show x + sk + (y - sk) = x + y by omega]; exact hv
end Tf
