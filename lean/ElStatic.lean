/- The check used in the generated certificate files. -/
import ElEdge
namespace El

theorem okRowAux_sound {s : Par} {x : Cell} : ∀ {l : List Cell} {ts : List Tree}, okRowAux s x l ts = true → ∀ (i : Nat) (v : Cell), l[i]? = some v →
    (x.hand && v.hand) = false → ∃ T, okPair s x v T = true
  | [], _, _, i, v, h, _ => by simp at h
  | y :: l, ts, h, i, v, hv, hh => by
    rw [okRowAux.eq_def] at h
    cases hz : (x.hand && y.hand)
    · simp only [hz] at h
      rcases ts with _ | ⟨t, ts⟩
      · simp at h
      · simp only [Bool.and_eq_true] at h
        cases i with
        | zero => simp at hv; subst hv; exact ⟨t, h.1⟩
        | succ i => exact okRowAux_sound h.2 i v (by simpa using hv) hh
    · simp only [hz] at h
      cases i with
      | zero => simp at hv; subst hv; rw [hh] at hz; simp at hz
      | succ i => exact okRowAux_sound h i v (by simpa using hv) hh

theorem acc_of_part {s : Par} {x sk n : Nat} {ts : List Tree} (h : part s x sk n ts = true)
    {y : Nat} (h1 : sk ≤ y) (h2 : y < sk + n) : Acc s x y := by
  intro u v hu hv hh
  have e : s.cells.drop x = u :: s.cells.drop (x + 1) := by
    obtain ⟨hx, rfl⟩ := List.getElem?_eq_some_iff.1 hu
    exact List.drop_eq_getElem_cons hx
  rw [part, e] at h
  simp only at h
  rw [← e, List.drop_drop] at h
  refine okRowAux_sound h (y - sk) v ?_ hh
  rw [List.getElem?_take, if_pos (by omega), List.getElem?_drop, show x + sk + (y - sk) = x + y by omega]; exact hv
end El
