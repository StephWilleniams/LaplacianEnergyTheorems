/- Generated from all-graphs/multipliers.txt: the 36 cells (order as in PROOF.md, section 7). -/
import Cert3
namespace Edge3
def c0 : Cell := ⟨0,false,false,-6,0,5,877,1000,0,0,0,0,0,0,0⟩
def c1 : Cell := ⟨0,true,false,0,1,2,877,1000,0,0,0,0,100,0,32⟩
def c2 : Cell := ⟨0,true,false,1,2,2,373,500,0,0,0,0,78,7,18⟩
def c3 : Cell := ⟨0,true,false,2,3,2,307,500,0,0,0,0,58,19,6⟩
def c4 : Cell := ⟨0,true,false,15,22,10,483,1000,0,0,0,0,4,28,0⟩
def c5 : Cell := ⟨0,true,false,550,833,250,149,500,0,0,0,0,0,28,0⟩
def c6 : Cell := ⟨1,false,true,-12,-9,10,107,500,200,0,0,0,0,0,0⟩
def c7 : Cell := ⟨1,false,false,-18,-9,20,273,500,160,65,70,1,94,0,0⟩
def c8 : Cell := ⟨1,false,false,-9,0,20,877,1000,196,62,67,-35,164,0,0⟩
def c9 : Cell := ⟨1,true,false,0,1,4,877,1000,186,86,-29,-89,148,0,32⟩
def c10 : Cell := ⟨1,true,false,1,2,4,203,250,174,64,-51,-47,128,0,32⟩
def c11 : Cell := ⟨1,true,false,2,3,4,373,500,156,33,-13,-24,102,7,18⟩
def c12 : Cell := ⟨1,true,false,3,4,4,17,25,136,24,9,-44,80,7,18⟩
def c13 : Cell := ⟨1,true,false,20,23,20,307,500,192,40,0,-65,64,19,6⟩
def c14 : Cell := ⟨1,true,false,23,26,20,23,40,200,6,24,-45,46,19,6⟩
def c15 : Cell := ⟨1,true,false,13,15,10,107,200,200,31,3,-64,42,19,6⟩
def c16 : Cell := ⟨1,true,false,15,18,10,483,1000,200,32,0,-65,36,28,0⟩
def c17 : Cell := ⟨1,true,false,9,11,5,101,250,198,37,-3,-73,30,28,0⟩
def c18 : Cell := ⟨1,true,false,550,833,250,149,500,136,-4,10,-51,24,28,0⟩
def c19 : Cell := ⟨2,false,true,-12,-9,10,107,500,200,0,0,0,0,0,0⟩
def c20 : Cell := ⟨2,false,false,-18,-9,20,273,500,180,73,65,-25,76,0,0⟩
def c21 : Cell := ⟨2,false,false,-9,0,20,877,1000,196,47,57,-23,88,0,0⟩
def c22 : Cell := ⟨2,true,false,0,1,4,877,1000,198,37,-17,-36,128,0,32⟩
def c23 : Cell := ⟨2,true,false,1,2,4,203,250,198,20,-1,-24,164,0,32⟩
def c24 : Cell := ⟨2,true,false,2,3,4,373,500,200,22,-2,-27,166,7,18⟩
def c25 : Cell := ⟨2,true,false,3,4,4,17,25,200,19,0,-27,150,7,18⟩
def c26 : Cell := ⟨2,true,false,8,9,8,307,500,200,6,15,-33,142,19,6⟩
def c27 : Cell := ⟨2,true,false,9,10,8,581,1000,200,1,17,-32,134,19,6⟩
def c28 : Cell := ⟨2,true,false,10,11,8,137,250,200,1,13,-23,124,19,6⟩
def c29 : Cell := ⟨2,true,false,11,12,8,103,200,200,-5,16,-23,116,19,6⟩
def c30 : Cell := ⟨2,true,false,30,33,20,483,1000,200,-5,13,-18,108,28,0⟩
def c31 : Cell := ⟨2,true,false,33,36,20,443,1000,200,3,8,-22,98,28,0⟩
def c32 : Cell := ⟨2,true,false,9,10,5,101,250,200,-15,17,-32,88,28,0⟩
def c33 : Cell := ⟨2,true,false,10,11,5,351,1000,200,-22,20,-43,78,28,0⟩
def c34 : Cell := ⟨2,true,false,11,13,5,149,500,200,4,6,-48,68,28,0⟩
def c35 : Cell := ⟨2,true,false,650,833,250,193,1000,198,14,-1,-47,54,28,0⟩
def cells : List Cell := [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35]

/-- The box at the path `p` below the root of the pair `(Cu, Cv)` is covered by accepted leaves. -/
inductive Acc (Cu Cv : Cell) : List (Nat × Bool) → Prop
  | leaf {W : Nat} {p : List (Nat × Bool)} {T : Tree} (h : okAt W Cu Cv p T = true) : Acc Cu Cv p
  | split {p : List (Nat × Bool)} (k : Nat) (h1 : Acc Cu Cv ((k, false) :: p)) (h2 : Acc Cu Cv ((k, true) :: p)) : Acc Cu Cv p
end Edge3
