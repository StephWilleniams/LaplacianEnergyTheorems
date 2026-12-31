/- Kernel checker for reflection certificates: lower bounds of the trace norm of `δ I + diag z - A`, `A` the adjacency matrix of a path or a cycle. -/
namespace Cyc

def dot : List Int → List Int → Int
  | a :: l, b :: m => Int.add (Int.mul a b) (dot l m)
  | _, _ => 0

/-- `S/d` is a reflection; the certificate is used for `δ` up to `hi/64` -/
structure Cert where (d : Nat) (S : List (List Int)) (hi : Nat)

def ent (S : List (List Int)) (i j : Nat) : Int := (S.getD i []).getD j 0

/-- sum of `f 0, ..., f (n-1)` -/
def sm (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => Int.add (sm f n) (f n)
def al (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && al f n

/-- consecutive vertices of the path `0, ..., n-1`, or of the cycle -/
def con (n : Nat) (cyc : Bool) (i j : Nat) : Bool :=
  Nat.beq (i + 1) j || (Nat.beq (j + 1) i || (cyc && ((Nat.beq i 0 && Nat.beq (j + 1) n) || (Nat.beq j 0 && Nat.beq (i + 1) n))))

/-- `S` is symmetric, `S² = d²`, and `tr (X S) ≥ d (t0 + t1 δ)` at `δ = lo/64` and `δ = hi/64` -/
def okCert (n : Nat) (cyc : Bool) (t0 t1 : Int) (q lo : Nat) (C : Cert) : Bool :=
  let a := Int.sub (sm (fun i => bif Nat.testBit q i then ent C.S i i else 0) n) (sm (fun i => sm (fun j => bif con n cyc i j then ent C.S i j else 0) n) n)
  let b := sm (fun i => ent C.S i i) n
  Nat.blt 0 C.d && (al (fun i => Nat.ble (C.S.getD i []).length n && al (fun j => decide (ent C.S i j = ent C.S j i) &&
    decide (dot (C.S.getD i []) (C.S.getD j []) = bif Nat.beq i j then Int.ofNat C.d * Int.ofNat C.d else 0)) n) n &&
  (decide (Int.ofNat C.d * (64 * t0 + t1 * Int.ofNat lo) ≤ 64 * a + b * Int.ofNat lo) && decide (Int.ofNat C.d * (64 * t0 + t1 * Int.ofNat C.hi) ≤ 64 * a + b * Int.ofNat C.hi)))

/-- certificates for `δ` from `lo/64` to 1 -/
def okList (n : Nat) (cyc : Bool) (t0 t1 : Int) (q : Nat) : Nat → List Cert → Bool
  | lo, [] => Nat.ble 64 lo
  | lo, C :: l => okCert n cyc t0 t1 q lo C && okList n cyc t0 t1 q C.hi l

/-- certificates for the patterns `q, q+1, ...`: `z_i` is bit `i` of `q` -/
def okRange (n : Nat) (cyc : Bool) (t0 t1 : Int) : Nat → List (List Cert) → Bool
  | _, [] => true
  | q, l :: r => okList n cyc t0 t1 q 0 l && okRange n cyc t0 t1 (q + 1) r
end Cyc
