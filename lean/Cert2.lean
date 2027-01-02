/- What has to be checked for one strip: side conditions, and one tree for each pair of states. -/
import Check2
namespace Edge2
open Kron

/-- a state: a cell of `m`, and 6/degree -/
abbrev St := Cell × Int
def states (s : Strip) : List St := s.cells.flatMap fun c => (Xs c.cl).map fun x => (c, x)

/-- the first state of the list against all states of the list -/
def okRowAux (s : Strip) (x : St) : List St → List Tree → Bool
  | [], _ => true
  | y :: l, t :: ts => okPair s x.1 y.1 x.2 y.2 t && okRowAux s x l ts
  | _ :: _, [] => false
def okRow (s : Strip) : List St → List Tree → Bool
  | [], _ => true
  | x :: l, ts => okRowAux s x (x :: l) ts

/-- the cells for (k, cl) cover `[cur/U, cov/U]` -/
def cov (k cl : Nat) : Int → List Cell → Int
  | cur, [] => cur
  | cur, c :: l => if c.k = k ∧ c.cl = cl ∧ c.x0 ≤ cur then cov k cl (max cur c.x1) l else cov k cl cur l

def nnAt (s : Strip) (c : Cell) (f : Int × Int) : Bool :=
  decide (0 ≤ f.1 * s.U + f.2 * c.x0) && decide (0 ≤ f.1 * s.U + f.2 * c.x1)
def cellOK (s : Strip) (c : Cell) : Bool :=
  decide (c.x0 < c.x1) && decide (c.k ≤ 2) && decide (c.w.length ≤ 20) &&
  nnAt s c (c.ka0, c.ka1) && nnAt s c (1024 - c.ka0, -c.ka1) && nnAt s c (c.la0, c.la1) &&
  nnAt s c c.r1 && nnAt s c c.r2 && nnAt s c c.r3 && nnAt s c c.r4

def static (s : Strip) : Bool :=
  let l := s.phi.l; let u := s.phi.u; let d : Int := s.phi.d; let B := s.B; let U : Int := s.U
  decide (0 < s.phi.d) && decide (l < u) && decide (9 * d ≤ 32 * l) && decide (2 * u ≤ d) && decide (0 < s.U) && decide (0 < s.W) &&
  decide (500 ≤ B) && decide (B ≤ 700) &&
  decide (800 * d ≤ B * (d + l)) && decide (800 * d ≤ (1000 - B) * (3 * d - u)) &&
  decide (85 * (B - 500) * (3 * d - 2 * l) ≤ 27000 * d) && decide (800 * d + B * (2 * d - l) ≤ 2000 * d) &&
  s.cells.all (cellOK s) &&
  [0, 1].all fun cl =>
    (s.cells.any fun c => decide (c.k = 0 ∧ c.cl = cl ∧ c.x0 ≤ 0 ∧ 0 ≤ c.x1)) && (s.cells.any fun c => decide (c.k = 1 ∧ c.cl = cl ∧ c.x0 ≤ 0 ∧ 0 ≤ c.x1)) &&
    (s.cells.any fun c => decide (c.k = 2 ∧ c.cl = cl ∧ c.x0 ≤ 0 ∧ 0 ≤ c.x1)) &&
    decide (U * (800 * d - B * l) ≤ cov 0 cl 0 s.cells * (1000 * d)) &&
    decide (U * (800 * d - (1000 - B) * (d - u)) ≤ cov 1 cl 0 s.cells * (1000 * d)) &&
    decide (U * (800 * d - (1000 - B) * (2 * d - u)) ≤ cov 2 cl 0 s.cells * (1000 * d))

/-- The certificate for one strip is accepted. -/
structure Good (s : Strip) : Prop where
  st : static s = true
  rows : ∀ a < (states s).length, ∃ ts, okRow s ((states s).drop a) ts = true
end Edge2
