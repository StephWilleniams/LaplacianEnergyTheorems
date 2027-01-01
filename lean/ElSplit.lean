/- Large trees: the two halves of a box can be checked in different theorems. -/
import ElStatic
namespace El
open Kron

/-- the box has an accepted tree for the cells `u`, `v` -/
def Box (s : Par) (u v : Cell) (bc bu bv bt : Iv) : Prop := ∃ T, chk s.W (mask s.W 384) s.k u v (pairs u v) T bc bu bv bt = true

theorem Box.split0 {s : Par} {u v : Cell} {bc bu bv bt : Iv} : Box s u v (lo bc) bu bv bt → Box s u v (hi bc) bu bv bt → Box s u v bc bu bv bt
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨.S 0 a b, (Bool.and_eq_true_iff).2 ⟨ha, hb⟩⟩
theorem Box.split1 {s : Par} {u v : Cell} {bc bu bv bt : Iv} : Box s u v bc (lo bu) bv bt → Box s u v bc (hi bu) bv bt → Box s u v bc bu bv bt
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨.S 1 a b, (Bool.and_eq_true_iff).2 ⟨ha, hb⟩⟩
theorem Box.split2 {s : Par} {u v : Cell} {bc bu bv bt : Iv} : Box s u v bc bu (lo bv) bt → Box s u v bc bu (hi bv) bt → Box s u v bc bu bv bt
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨.S 2 a b, (Bool.and_eq_true_iff).2 ⟨ha, hb⟩⟩
theorem Box.split3 {s : Par} {u v : Cell} {bc bu bv bt : Iv} : Box s u v bc bu bv (lo bt) → Box s u v bc bu bv (hi bt) → Box s u v bc bu bv bt
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨.S 3 a b, (Bool.and_eq_true_iff).2 ⟨ha, hb⟩⟩

theorem acc_of_box {s : Par} {x y : Nat} {u v : Cell} (hu : s.cells[x]? = some u) (hv : s.cells[x + y]? = some v)
    (h : Box s u v ⟨s.cl, s.ch, s.cD⟩ ⟨u.m0, u.m1, s.U⟩ ⟨v.m0, v.m1, s.U⟩ ⟨-1, 2, 1⟩) : Acc s x y := by
  intro u' v' hu' hv' _
  rw [hu] at hu'; rw [hv] at hv'
  cases hu'; cases hv'
  exact h
end El
