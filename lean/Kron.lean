/-
Kernel-friendly arithmetic for proving polynomial inequalities on boxes (no Mathlib here).

A polynomial with integer coefficients in variables `z_0, z_1, …` is packed into ONE integer by substituting
`z_i = 2^(s_i)` with suitable shifts `s_i` (Kronecker substitution). The integers are pairs of natural numbers
`p - n`, because the Lean kernel computes with natural numbers quickly.
A formula is written once, for arbitrary operations (`Ops`), and then evaluated
  * with packed integers (`zops`), * with bounds for the sum of the absolute coefficients (`bops`),
  * with degree vectors (`gops`), * with real numbers.
Soundness is proved in KronSound.lean.
-/
namespace Kron

/-- the integer `p - n` -/
structure Z where (p : Nat) (n : Nat)

/-- operations used by the formulas -/
structure Ops (α : Type _) where
  add : α → α → α
  sub : α → α → α
  mul : α → α → α
  int : Int → α

def Z.add (a b : Z) : Z := ⟨Nat.sub (Nat.add a.p b.p) (Nat.add a.n b.n), Nat.sub (Nat.add a.n b.n) (Nat.add a.p b.p)⟩
def Z.sub (a b : Z) : Z := ⟨Nat.sub (Nat.add a.p b.n) (Nat.add a.n b.p), Nat.sub (Nat.add a.n b.p) (Nat.add a.p b.n)⟩
def Z.mul (a b : Z) : Z :=
  ⟨Nat.sub (Nat.add (Nat.mul a.p b.p) (Nat.mul a.n b.n)) (Nat.add (Nat.mul a.p b.n) (Nat.mul a.n b.p)),
   Nat.sub (Nat.add (Nat.mul a.p b.n) (Nat.mul a.n b.p)) (Nat.add (Nat.mul a.p b.p) (Nat.mul a.n b.n))⟩
def Z.int : Int → Z
  | Int.ofNat n => ⟨n, 0⟩
  | Int.negSucc n => ⟨0, Nat.succ n⟩
def zops : Ops Z := ⟨Z.add, Z.sub, Z.mul, Z.int⟩
/-- bounds for the sum of the absolute values of the coefficients -/
def bops : Ops Nat := ⟨Nat.add, Nat.add, Nat.mul, Int.natAbs⟩

/-- an interval `[l/d, u/d]` -/
structure Iv where (l u : Int) (d : Nat)

/-- numerator `l + u z` of a variable -/
def Iv.num (b : Iv) (s : Nat) : Z := Z.add (Z.int b.l) (Z.mul (Z.int b.u) ⟨Nat.pow 2 s, 0⟩)
/-- denominator `d (1 + z)` -/
def Iv.den (b : Iv) (s : Nat) : Z := ⟨Nat.mul b.d (Nat.add 1 (Nat.pow 2 s)), 0⟩
def Iv.bnum (b : Iv) : Nat := Nat.add b.l.natAbs b.u.natAbs
def Iv.bden (b : Iv) : Nat := Nat.mul b.d 2

/-- number with bit `W-1` set in each of `K` slots of `W` bits -/
def mask (W K : Nat) : Nat := Nat.mul (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul W K)) 1) (Nat.sub (Nat.pow 2 W) 1)) (Nat.pow 2 (Nat.sub W 1))

/-- `x ≥ 0` and bit `W-1` of each slot is clear, and the coefficients are small: then all coefficients are `≥ 0` -/
def ok (W : Nat) (msk : Nat) (x : Z) (b : Nat) : Bool :=
  Nat.ble (Nat.succ b) (Nat.pow 2 (Nat.sub W 1)) && (Nat.ble x.n x.p && Nat.beq (Nat.land (Nat.sub x.p x.n) msk) 0)

end Kron
