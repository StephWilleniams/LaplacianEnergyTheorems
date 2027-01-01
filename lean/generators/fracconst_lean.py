import re
P='/home/claude/leanwork/'
rd=lambda n:open(P+n+'.lean').read()
def rep(s,a,b,n=1):
    c=s.count(a); assert (c==n if n else c>0),(c,a); return s.replace(a,b)
HD='/- Fractional-part theorem with a general constant `a = Ac/1000`: %s This is a copy of %s with `a` in place of 4/5. -/\n'
body=lambda s,ns:s[s.index('namespace '+ns)+len('namespace '+ns):]
def strip_end(s): return s[:s.rindex('end Edge2')]
def BA(s):
    s=re.sub(r'\bB Xu Xv\b','B Ac Xu Xv',s); s=s.replace('(B X : ℤ)','(B Ac X : ℤ)').replace('(B X : Int)','(B Ac X : Int)')
    s=re.sub(r'\bB (Xu|Xv|X)\b(?! Xv)',r'B Ac \1',s); s=s.replace('B Ac Ac','B Ac'); return s
# ---- FcEdge
e=strip_end(body(rd('Edge2'),'Edge2')); c=strip_end(body(rd('Check2'),'Edge2')); d=strip_end(body(rd('Cert2'),'Edge2'))
e=rep(e,'\nopen Kron\n','\n'); c=rep(c,'\nopen Kron\n','\n'); d=rep(d,'\nopen Kron\n','\n')
e=rep(e,'(B : Int) (X : Int) (Phi','(B Ac X : Int) (Phi'); e=rep(e,'o.mul (c 5033164800) hh','o.mul (c (6291456 * Ac)) hh')
e=rep(e,'(Cu Cv : Cell) (Xu Xv : Int)','(Cu Cv : Cell) (Ac Xu Xv : Int)'); e=rep(e,'o.mul (c 800)','o.mul (c Ac)',2)
c=BA(c); c=rep(c,'F o Cu Cv Xu Xv','F o Cu Cv Ac Xu Xv'); c=rep(c,'(B : Int) (U W','(B Ac : Int) (U W'); c=rep(c,'Cu Cv s.B Ac Xu Xv','Cu Cv s.B s.Ac Xu Xv')
i=d.index('def static'); j=d.index('/-- The certificate for one strip')
d=d[:i]+'''/-- one of the two lower bounds for the two eigenvalues of an edge is large enough at both ends of the strip; the sum of the two numbers `k` is `n`,
and `rn/rd ≤ √(1 + δ²)`, where `δ` is half of the difference -/
def c2ok (s : Strip) (n rn rd : Int) : Bool :=
  let l := s.phi.l; let u := s.phi.u; let d : Int := s.phi.d
  let g := fun f : Int => n * d - 2 * f
  (decide (s.Ac * d + s.B * g l ≤ 1000 * g l) && decide (s.Ac * d + s.B * g u ≤ 1000 * g u)) ||
  (decide (2 * rd * (s.Ac * d + s.B * g l) ≤ 1000 * (rd * g l + 2 * rn * d)) && decide (2 * rd * (s.Ac * d + s.B * g u) ≤ 1000 * (rd * g u + 2 * rn * d)))

def static (s : Strip) : Bool :=
  let l := s.phi.l; let u := s.phi.u; let d : Int := s.phi.d; let B := s.B; let U : Int := s.U; let Ac := s.Ac
  decide (0 < s.phi.d) && decide (l < u) && decide (0 < l) && decide (u < d) && decide (0 < s.U) && decide (0 < s.W) &&
  decide (0 < B) && decide (B < 1000) &&
  decide (Ac * d ≤ B * (d + l)) && decide (Ac * d ≤ (1000 - B) * (3 * d - u)) &&
  (c2ok s 0 1 1 && c2ok s 1 19 17 && c2ok s 2 1 1 && c2ok s 2 41 29 && c2ok s 3 19 17 && c2ok s 4 1 1) && decide (Ac * d + B * (2 * d - l) ≤ 2000 * d) &&
  s.cells.all (cellOK s) &&
  [0, 1].all fun cl =>
    (s.cells.any fun c => decide (c.k = 0 ∧ c.cl = cl ∧ c.x0 ≤ 0 ∧ 0 ≤ c.x1)) && (s.cells.any fun c => decide (c.k = 1 ∧ c.cl = cl ∧ c.x0 ≤ 0 ∧ 0 ≤ c.x1)) &&
    (s.cells.any fun c => decide (c.k = 2 ∧ c.cl = cl ∧ c.x0 ≤ 0 ∧ 0 ≤ c.x1)) &&
    decide (U * (Ac * d - B * l) ≤ cov 0 cl 0 s.cells * (1000 * d)) &&
    decide (U * (Ac * d - (1000 - B) * (d - u)) ≤ cov 1 cl 0 s.cells * (1000 * d)) &&
    decide (U * (Ac * d - (1000 - B) * (2 * d - u)) ≤ cov 2 cl 0 s.cells * (1000 * d))

'''+d[j:]
open(P+'FcEdge.lean','w').write(HD%('the polynomial of the edge inequality, the checker and the side conditions.','Edge2.lean, Check2.lean and Cert2.lean')+'import Kron\nnamespace EdgeC\nopen Kron\n'+e+c+d+'end EdgeC\n')
# ---- FcSound
s=rd('Sound2'); s=s[s.index('variable {n'):]; s=strip_end(s); s=BA(s)
s=rep(s,"(cz k) (cz k') 0 0 0","(cz k) (cz k') 0 0 0 0",0)
open(P+'FcSound.lean','w').write(HD%('soundness of the checker.','Sound2.lean')+'import Sound2\nimport FcEdge\n\nopen Finset\nopen Kron\n\nnamespace EdgeC\n\n'+s+'end EdgeC\n#print axioms EdgeC.chk_sound\n')
# ---- FcReal
r=strip_end(body(rd('Edge2Real'),'Edge2')); r=BA(r)
r=rep(r,'variable (b : ℝ)','variable (a b : ℝ)'); r=rep(r,'- 4 / 5 + lin','- a + lin'); r=rep(r,'(1 + x) - 4 / 5 -','(1 + x) - a -')
r=rep(r,'def alR (b : ℝ)','def alR (a b : ℝ)'); r=rep(r,'lemma eR_mul (b : ℝ)','lemma eR_mul (a b : ℝ)')
r=re.sub(r'\b(eR|alR) b\b',r'\1 a b',r).replace('eR (B / 1000)','eR (Ac / 1000) (B / 1000)').replace('alR (B / 1000)','alR (Ac / 1000) (B / 1000)').replace('eR_mul (B / 1000)','eR_mul (Ac / 1000) (B / 1000)')
r=rep(r,'(4 / 5 - GR','(Ac / 1000 - GR',2); r=rep(r,'generalize apR C φ = a at *','generalize apR C φ = a1 at *')
open(P+'FcReal.lean','w').write(HD%('the edge inequality over the reals.','Edge2Real.lean')+'import FcSound\n\nopen Finset\nopen Kron\n\nnamespace EdgeC\n'+r+'end EdgeC\n')
# ---- FcL1
f=strip_end(body(rd('Frac'),'Edge2')); f=BA(f)
i=f.index('/-- The side conditions, over the reals'); j=f.index('  c4 : 4 / 5')
f=f[:i]+'''/-- the bound for an edge that is a component or hangs at a leaf -/
def C2R (a b φ n r : ℝ) : Prop := a + b * (n - 2 * φ) ≤ n - 2 * φ ∨ a + b * (n - 2 * φ) ≤ (n - 2 * φ) / 2 + r

/-- The side conditions, over the reals. -/
structure SC (s : Strip) (φ : ℝ) : Prop where
  W0 : 0 < s.W
  U0 : (0 : ℝ) < s.U
  d0 : 0 < s.phi.d
  lu : s.phi.l < s.phi.u
  p1 : 0 < φ
  p2 : φ < 1
  b1 : 0 < (s.B : ℝ) / 1000
  b2 : (s.B : ℝ) / 1000 < 1
  c1 : (s.Ac : ℝ) / 1000 ≤ (s.B : ℝ) / 1000 * (1 + φ)
  c1' : (s.Ac : ℝ) / 1000 ≤ (1 - (s.B : ℝ) / 1000) * (3 - φ)
  c2 : C2R (s.Ac / 1000) (s.B / 1000) φ 0 1 ∧ C2R (s.Ac / 1000) (s.B / 1000) φ 1 (19 / 17) ∧ C2R (s.Ac / 1000) (s.B / 1000) φ 2 1 ∧
    C2R (s.Ac / 1000) (s.B / 1000) φ 2 (41 / 29) ∧ C2R (s.Ac / 1000) (s.B / 1000) φ 3 (19 / 17) ∧ C2R (s.Ac / 1000) (s.B / 1000) φ 4 1
'''+f[j:]
f=rep(f,'  c4 : 4 / 5 +','  c4 : (s.Ac : ℝ) / 1000 +')
i=f.index('lemma sc_of_static'); j=f.index('  -- covering')
f=f[:i]+'''lemma c2_sound {s : Strip} {n rn rd : ℤ} (h : c2ok s n rn rd = true) {φ : ℝ} (hφ : InI φ s.phi) (hd : 0 < s.phi.d) (hr : 0 < rd) :
    C2R (s.Ac / 1000) (s.B / 1000) φ n (rn / rd) := by
  obtain ⟨q1, q2⟩ := hφ
  have d0 : (0 : ℝ) < s.phi.d := by exact_mod_cast hd
  have r0 : (0 : ℝ) < rd := by exact_mod_cast hr
  simp only [c2ok, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  -- an affine function that is nonnegative at both ends
  have aff : ∀ al be : ℝ, 0 ≤ al * s.phi.d + be * s.phi.l → 0 ≤ al * s.phi.d + be * s.phi.u → 0 ≤ al + be * φ := by
    intro al be h1 h2
    refine nonneg_of_mul_nonneg_left (b := (s.phi.d : ℝ)) ?_ d0
    rcases le_total 0 be with hb | hb
    · linarith [mul_le_mul_of_nonneg_left q1 hb]
    · linarith [mul_le_mul_of_nonpos_left q2 hb]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    have h1 := (Int.cast_le (R := ℝ)).2 h1
    have h2 := (Int.cast_le (R := ℝ)).2 h2
    push_cast at h1 h2
    have := aff ((1000 - s.B) * n - s.Ac) (-2 * (1000 - s.B)) (by linarith) (by linarith)
    linarith
  · right
    have h1 := (Int.cast_le (R := ℝ)).2 h1
    have h2 := (Int.cast_le (R := ℝ)).2 h2
    push_cast at h1 h2
    have := aff (1000 * (rd * n + 2 * rn) - 2 * rd * (s.Ac + s.B * n)) (-2 * (1000 * rd - 2 * rd * s.B)) (by linarith) (by linarith)
    refine le_of_mul_le_mul_left (a := 2000 * (rd : ℝ)) ?_ (by positivity)
    have e : 2000 * (rd : ℝ) * (((n : ℝ) - 2 * φ) / 2 + rn / rd) = 1000 * rd * (n - 2 * φ) + 2000 * rn := by field_simp; ring
    rw [e]; linarith

lemma sc_of_static {s : Strip} (h : static s = true) {φ : ℝ} (hφ : InI φ s.phi) : SC s φ := by
  simp only [static, Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, and_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14, h15⟩ := h
  have hC2 : C2R (s.Ac / 1000) (s.B / 1000) φ 0 1 ∧ C2R (s.Ac / 1000) (s.B / 1000) φ 1 (19 / 17) ∧ C2R (s.Ac / 1000) (s.B / 1000) φ 2 1 ∧
      C2R (s.Ac / 1000) (s.B / 1000) φ 2 (41 / 29) ∧ C2R (s.Ac / 1000) (s.B / 1000) φ 3 (19 / 17) ∧ C2R (s.Ac / 1000) (s.B / 1000) φ 4 1 := by
    obtain ⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩ := h11
    have g1 := c2_sound g1 hφ h1 (by norm_num)
    have g2 := c2_sound g2 hφ h1 (by norm_num)
    have g3 := c2_sound g3 hφ h1 (by norm_num)
    have g4 := c2_sound g4 hφ h1 (by norm_num)
    have g5 := c2_sound g5 hφ h1 (by norm_num)
    have g6 := c2_sound g6 hφ h1 (by norm_num)
    push_cast at g1 g2 g3 g4 g5 g6
    rw [div_one] at g1 g3 g6
    exact ⟨g1, g2, g3, g4, g5, g6⟩
  obtain ⟨q1, q2⟩ := hφ
  have d0 : (0 : ℝ) < s.phi.d := by exact_mod_cast h1
  have U0 : (0 : ℝ) < s.U := by exact_mod_cast h5
  have r3 : (0 : ℝ) < s.phi.l := by exact_mod_cast h3
  have r4 : (s.phi.u : ℝ) < s.phi.d := by exact_mod_cast h4
  have r7 : (0 : ℝ) < s.B := by exact_mod_cast h7
  have r8 : (s.B : ℝ) < 1000 := by exact_mod_cast h8
  have r9 : (s.Ac : ℝ) * s.phi.d ≤ s.B * (s.phi.d + s.phi.l) := by exact_mod_cast h9
  have r10 : (s.Ac : ℝ) * s.phi.d ≤ (1000 - s.B) * (3 * s.phi.d - s.phi.u) := by exact_mod_cast h10
  have r12 : (s.Ac : ℝ) * s.phi.d + s.B * (2 * s.phi.d - s.phi.l) ≤ 2000 * s.phi.d := by exact_mod_cast h12
  set d : ℝ := (s.phi.d : ℝ) with hdd
  set b : ℝ := (s.B : ℝ) / 1000 with hb
  set a : ℝ := (s.Ac : ℝ) / 1000 with ha
  have hB : (s.B : ℝ) = 1000 * b := by rw [hb]; ring
  have hA : (s.Ac : ℝ) = 1000 * a := by rw [ha]; ring
  rw [hB] at r7 r8 r9 r10 r12
  rw [hA] at r9 r10 r12
  have canc : ∀ {x y : ℝ}, x * d ≤ y * d → x ≤ y := fun h => le_of_mul_le_mul_right h d0
  have b0 : 0 ≤ b := by linarith
  have b1' : 0 ≤ 1 - b := by linarith
  have m1 := mul_le_mul_of_nonneg_left q1 b0
  have m2 := mul_le_mul_of_nonneg_left q2 b1'
  have x1 : a ≤ b * (1 + φ) := canc (by linarith)
  have x2 : a ≤ (1 - b) * (3 - φ) := canc (by linarith)
  have x4 : a + b * (2 - φ) ≤ 2 := canc (by linarith)
  have p1 : 0 < φ := by by_contra h; push Not at h; linarith [mul_nonpos_of_nonpos_of_nonneg h d0.le]
  have p2 : φ < 1 := by by_contra h; push Not at h; linarith [mul_le_mul_of_nonneg_right h d0.le]
  refine ⟨h6, U0, h1, h2, p1, p2, by linarith, by linarith, x1, x2, hC2, x4, fun c hc => List.all_eq_true.1 h13 c hc, ?_⟩
'''+f[j:]
i=f.index('  -- covering'); t=f[i:]
t=t.replace('800 * s.phi.d','s.Ac * s.phi.d').replace('800 * d','s.Ac * d').replace('4 / 5 * d','a * d')
t=rep(t,'  rw [hB] at f0 f1 f2\n','  rw [hB, hA] at f0 f1 f2\n'); t=rep(t,'  rw [← hb] at hG\n','  rw [← hb, ← ha] at hG\n'); t=rep(t,'F1_eq _ _ _ _ _ _ _ _ _ _ _ _ _ Du','F1_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ Du')
t=t.replace('≤ 4 / 5','≤ s.Ac / 1000').replace('eR (s.B / 1000)','eR (s.Ac / 1000) (s.B / 1000)')
t=rep(t,'lemma eR_affine (b : ℝ)','lemma eR_affine (a b : ℝ)'); t=t.replace('eR b C','eR a b C'); t=t.replace('eR_affine _ c','eR_affine _ _ c')
f=f[:i].replace('φ)) ≤ 4 / 5 →','φ)) ≤ (s.Ac : ℝ) / 1000 →')+t
f=f.replace('okPair s','okPair s')
assert '4 / 5' not in f and '800' not in f,[l for l in f.split('\n') if '4 / 5' in l or '800' in l]
open(P+'FcL1.lean','w').write(HD%('from the certificate to the edge inequality for all degrees.','Frac.lean')+'import FcReal\nimport MatrixFacts\n\nopen Finset Matrix\nopen Kron LapEnergy\n\nuniverse u\n\nnamespace EdgeC\n'+f+'end EdgeC\n')
# ---- FcL2
g=strip_end(body(rd('Frac2'),'Edge2'))
g=re.sub(r'\beR b\b','eR a b',g)
i=g.index('lemma vertex_sum'); j=g.index('end Vertex'); v=g[i:j]
v=rep(v,'(b : ℝ) {φ','(a b : ℝ) {φ'); v=v.replace('4 / 5','a'); 
# inside vertex_sum the letter a was used for apR
v=v.replace('set a := apR c φ with ha','set q := apR c φ with hq'); k=v.index('set q := apR'); w=v[k:]
w=re.sub(r'\(m \+ a\)','(m + q)',w); w=re.sub(r'\ba / \(m','q / (m',w); w=w.replace('a / (0 + a)','q / (0 + q)').replace('/ (0 + a)','/ (0 + q)').replace('m + a ','m + q ').replace('m + a\n','m + q\n').replace('m + a:','m + q:').replace(', ha]',', hq]').replace('[ha]','[hq]')
w=w.replace('rw [ha] at','rw [hq] at')
v=v[:k]+w
t=g[j:]
t=t.replace('≤ 4 / 5','≤ s.Ac / 1000').replace('- 4 / 5 * G','- s.Ac / 1000 * G').replace('vertex_sum h u (by have := hd u; omega) b','vertex_sum h u (by have := hd u; omega) (s.Ac / 1000) b').replace('eR a b (c','eR (s.Ac / 1000) b (c')
t=t.replace('Claim (4 / 5)','Claim (s.Ac / 1000)').replace('4 / 5 ≤ M x x','s.Ac / 1000 ≤ M x x').replace('suffices 4 / 5 +','suffices (s.Ac : ℝ) / 1000 +').replace('`(4/5) (','`a (')
t=t.replace('all `G_v ≤ 4/5`','all `G_v ≤ a`')
t=rep(t,'interval_cases i <;> interval_cases j <;> norm_num at q0 q1 q2 q3 q4 q5 ⊢ <;> nlinarith','obtain ⟨z0, z1, z2, z3, z4, z5⟩ := c2\n      unfold C2R at z0 z1 z2 z3 z4 z5\n      interval_cases i <;> interval_cases j <;> push_cast at q0 q1 q2 q3 q4 q5 ⊢ <;>\n        first\n        | (rcases z0 with z | z <;> linarith)\n        | (rcases z1 with z | z <;> linarith)\n        | (rcases z2 with z | z <;> linarith)\n        | (rcases z3 with z | z <;> linarith)\n        | (rcases z4 with z | z <;> linarith)\n        | (rcases z5 with z | z <;> linarith)')
assert '4 / 5' not in t,[l for l in t.split('\n') if '4 / 5' in l]
g=g[:i]+v+t
open(P+'FcL2.lean','w').write(HD%('the induction.','Frac2.lean')+'import FcL1\n\nopen Finset Matrix\nopen Kron LapEnergy\n\nuniverse u\n\nnamespace EdgeC\n'+g+'end EdgeC\n#print axioms EdgeC.fracL\n')
