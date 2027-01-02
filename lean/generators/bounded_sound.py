# writes BdSound.lean into the current directory (its transfer lemmas are repetitive): python3 generators/bounded_sound.py
A=' '.join(f'a{i}' for i in range(1,17)); 
def tr(f,ops):
    return f"""set_option maxHeartbeats 2000000 in
lemma Fall_{f} (Cu Cv : Cell) (n Q d d' : ℤ) ({A} : SubR N S z) :
    (Fall (sops N S z) Cu Cv n Q d d' {A}).{f}
      = Fall {ops} Cu Cv n Q d d' {' '.join(f'a{i}.{f}' for i in range(1,17))} := by
  unfold Fall side
  cases Cu.pos <;> cases Cv.pos <;> rfl

"""
g="(gvar 1) (gvar 1) (gvar 2) (gvar 2) (gvar 3) (gvar 3) (gvar 4) (gvar 4) (gvar 0) (gvar 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)"
ys='y1 y2 y3 y4 y5 y6'
s="""/- Soundness of the checker in BdEdge.lean: an accepted certificate proves the edge inequality on the whole box. -/
import Sound2
import BdEdge

open Finset
open Kron

namespace Bdg
open Edge2 (InI param natS)

variable {N : ℕ} {S : ℕ → ℕ} {z : ℕ → ℝ}

"""+tr('x','zops')+tr('b','bops')+tr('r','rops')+tr('g','gops')+f"""def cz (p : Bool) : Cell := ⟨false, p, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

lemma deg_closed : ∀ k k' : Bool, ∀ i ∈ [0, 1, 2, 3, 4],
    Nat.ble (Fall gops (cz k) (cz k') 0 0 0 0 {g} i) (degs.getD i 0) = true := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma deg_indep (Cu Cv : Cell) (n Q d d' : ℤ) ({A} : ℕ → ℕ) :
    Fall gops Cu Cv n Q d d' {A} = Fall gops (cz Cu.pos) (cz Cv.pos) 0 0 0 0 {A} := by
  unfold Fall side cz
  cases Cu.pos <;> cases Cv.pos <;> rfl

/-- The declared degrees are correct. Variables: 0 = t, 1 = p_u, 2 = m_u, 3 = p_v, 4 = m_v. -/
lemma Fall_deg (Cu Cv : Cell) (n Q d d' : ℤ) (i : ℕ) (hi : i < 5) :
    Fall gops Cu Cv n Q d d' {g} i ≤ degs.getD i 0 := by
  rw [deg_indep]
  exact Nat.le_of_ble_eq_true (deg_closed _ _ i (by simp; omega))

def F1 (Cu Cv : Cell) (n Q d d' : ℤ) (pu mu pv mv t {ys} : ℝ) : ℝ :=
  Fall rops Cu Cv n Q d d' pu 1 mu 1 pv 1 mv 1 t 1 {ys}

set_option maxHeartbeats 4000000 in
lemma F1_cont (Cu Cv : Cell) (n Q d d' : ℤ) ({ys} : ℝ) {{f0 f1 f2 f3 f4 : ℝ → ℝ}} (h0 : Continuous f0) (h1 : Continuous f1)
    (h2 : Continuous f2) (h3 : Continuous f3) (h4 : Continuous f4) :
    Continuous fun e => F1 Cu Cv n Q d d' (f0 e) (f1 e) (f2 e) (f3 e) (f4 e) {ys} := by
  unfold F1 Fall side
  cases Cu.pos <;> cases Cv.pos <;> simp only [Bool.cond_true, Bool.cond_false, F, rops] <;> fun_prop

/-! Homogeneity: the numerators at a point are the value at the affine point times the product of the denominators. -/

lemma side_hom (C : Cell) (n Q d : ℤ) (p H m J t I : ℝ) :
    let s := side rops C n Q d (p * H) H (m * J) J (t * I) I
    let s' := side rops C n Q d p 1 m 1 t 1
    s.al = H ^ 2 * J ^ 2 * I ^ 2 * s'.al ∧ s.be = H ^ 2 * J ^ 2 * s'.be ∧ s.ga = H ^ 2 * J ^ 2 * s'.ga ∧ s.D = H * J * s'.D ∧
    s.nx = H ^ 2 * J ^ 2 * s'.nx ∧ s.mx = H ^ 2 * J ^ 2 * s'.mx ∧ s.px = H ^ 2 * J ^ 2 * s'.px ∧ s.hx = H ^ 2 * J ^ 2 * s'.hx ∧
    s.mu = H * J * s'.mu ∧ s.nu = H * J * s'.nu ∧ s.G = H * J * s'.G := by
  unfold side
  cases C.pos <;> simp only [Bool.cond_true, Bool.cond_false, rops] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

lemma Fall_hom (Cu Cv : Cell) (n Q d d' : ℤ) (pu Hu mu Ju pv Hv mv Jv t I {ys} : ℝ) :
    Fall rops Cu Cv n Q d d' (pu * Hu) Hu (mu * Ju) Ju (pv * Hv) Hv (mv * Jv) Jv (t * I) I {ys}
      = Hu ^ 2 * Ju ^ 2 * Hv ^ 2 * Jv ^ 2 * I ^ 2 * F1 Cu Cv n Q d d' pu mu pv mv t {ys} := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := side_hom Cu n Q d pu Hu mu Ju t I
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := side_hom Cv n Q d' pv Hv mv Jv t I
  unfold F1 Fall F
  simp only [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11]
  generalize side rops Cu n Q d pu 1 mu 1 t 1 = u
  generalize side rops Cv n Q d' pv 1 mv 1 t 1 = v
  simp only [rops]
  ring

/-- One box, half-open. -/
lemma leaf_open {{W : ℕ}} (hW : 0 < W) {{Cu Cv : Cell}} {{n Q d d' : ℤ}} {{b0 b1 b2 b3 b4 : Iv}} {{{ys} : ℕ}}
    (h : leaf W (mask W 243) Cu Cv n Q d d' b0 b1 b2 b3 b4 {ys} = true)
    (d0 : 0 < b0.d) (d1 : 0 < b1.d) (d2 : 0 < b2.d) (d3 : 0 < b3.d) (d4 : 0 < b4.d) {{x0 x1 x2 x3 x4 : ℝ}}
"""
for i in range(5): s+=f"    (h{i} : (b{i}.l : ℝ) ≤ x{i} * b{i}.d ∧ x{i} * b{i}.d < b{i}.u)"+('\n' if i<4 else ' :\n')
s+=f"    0 ≤ F1 Cu Cv n Q d d' x0 x1 x2 x3 x4 {ys} := by\n"
for i in range(5): s+=f"  obtain ⟨z{i}, p{i}, e{i}⟩ := param d{i} h{i}.1 h{i}.2\n"
s+="""  set z : ℕ → ℝ := fun i => if i = 0 then z4 else if i = 1 then z0 else if i = 2 then z1 else if i = 3 then z2 else if i = 4 then z3 else 0 with hz
  have zn : ∀ i, 0 ≤ z i := by intro i; simp only [hz]; split_ifs <;> first | assumption | exact le_refl _
  set S : ℕ → ℕ := fun i => W * stride degs i with hS
  let N : (b : Iv) → (j : ℕ) → j < 5 → SubR 5 S z := fun b j hj => ⟨_, _, _, _, Rep.num b j hj⟩
  let D : (b : Iv) → (j : ℕ) → j < 5 → SubR 5 S z := fun b j hj => ⟨_, _, _, _, Rep.den b j hj⟩
"""
s+="  let A := Fall (sops 5 S z) Cu Cv n Q d d' "+' '.join(f'(N b{i} {(i+1)%5} (by omega)) (D b{i} {(i+1)%5} (by omega))' for i in range(5))+' '+' '.join(f'(natS y{i})' for i in range(1,7))+"\n  have hA := A.h\n"
for f in 'rgxb': s+=f"  have h{f} : A.{f} = _ := Fall_{f} Cu Cv n Q d d'{' _'*16}\n"
s+=f"""  have hok : ok W (mask W (slots degs)) A.x A.b = true := by rw [hx, hb]; exact h
  have hnn := nonneg_of_ok (G := degs) hW zn hA (fun i hi => by rw [hg]; exact Fall_deg Cu Cv n Q d d' i hi) hok
  rw [hr] at hnn
  have e : Fall rops Cu Cv n Q d d' {' '.join(f'((b{i}.l : ℝ) + b{i}.u * z{i}) (b{i}.d * (1 + z{i}))' for i in range(5))} {ys} ≥ 0 := hnn
  rw [{', '.join(f'e{i}' for i in range(5))}, Fall_hom] at e
"""
for i in range(5): s+=f"  have q{i} : (0 : ℝ) < b{i}.d := by exact_mod_cast d{i}\n"
s+=f"""  exact nonneg_of_mul_nonneg_right e (by positivity)

/-- One closed box. -/
lemma leaf_closed {{W : ℕ}} (hW : 0 < W) {{Cu Cv : Cell}} {{n Q d d' : ℤ}} {{b0 b1 b2 b3 b4 : Iv}} {{{ys} : ℕ}}
    (h : leaf W (mask W 243) Cu Cv n Q d d' b0 b1 b2 b3 b4 {ys} = true)
    {' '.join(f'(d{i} : 0 < b{i}.d ∧ b{i}.l < b{i}.u)' for i in range(5))} {{x0 x1 x2 x3 x4 : ℝ}}
    {' '.join(f'(h{i} : InI x{i} b{i})' for i in range(5))} :
    0 ≤ F1 Cu Cv n Q d d' x0 x1 x2 x3 x4 {ys} := by
  let g : Iv → ℝ → ℝ → ℝ := fun b x d => x - d * (x - b.l / b.d)
  have hg : ∀ (b : Iv) (x d : ℝ), 0 < b.d ∧ b.l < b.u → InI x b → 0 < d → d < 1 →
      (b.l : ℝ) ≤ g b x d * b.d ∧ g b x d * b.d < b.u := by
    intro b x d hb hx h0 h1
    have q : (0 : ℝ) < b.d := by exact_mod_cast hb.1
    have l : (b.l : ℝ) < b.u := by exact_mod_cast hb.2
    have e : g b x d * b.d = x * b.d - d * (x * b.d - b.l) := by simp only [g]; field_simp
    rw [e]
    obtain ⟨a1, a2⟩ := hx
    constructor
    · nlinarith
    · rcases a1.eq_or_lt with h | h
      · rw [← h]; linarith
      · nlinarith
  have gc : ∀ b x, Continuous (g b x) := fun b x => by simp only [g]; fun_prop
  have hc := F1_cont Cu Cv n Q d d' {ys} {' '.join(f'(gc b{i} x{i})' for i in range(5))}
  have h0' : F1 Cu Cv n Q d d' {' '.join(f'(g b{i} x{i} 0)' for i in range(5))} {ys}
      = F1 Cu Cv n Q d d' x0 x1 x2 x3 x4 {ys} := by simp [g]
  rw [← h0']
  have ht' := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine ge_of_tendsto ht' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with e he
  exact leaf_open hW h {' '.join(f'd{i}.1' for i in range(5))} {' '.join(f'(hg b{i} x{i} e d{i} h{i} he.1 he.2)' for i in range(5))}

lemma split_box {{x : ℝ}} {{b : Iv}} (h : InI x b) : InI x (lo b) ∨ InI x (hi b) := Edge2.split_box h
lemma lo_ok {{b : Iv}} (h : 0 < b.d ∧ b.l < b.u) : 0 < (lo b).d ∧ (lo b).l < (lo b).u := Edge2.lo_ok h.1 h.2
lemma hi_ok {{b : Iv}} (h : 0 < b.d ∧ b.l < b.u) : 0 < (hi b).d ∧ (hi b).l < (hi b).u := Edge2.hi_ok h.1 h.2

/-- **An accepted tree proves the inequality on the whole box**, with multipliers `y_i ≥ 0` that depend on the point. -/
theorem chk_sound {{W : ℕ}} (hW : 0 < W) {{Cu Cv : Cell}} {{n Q d d' : ℤ}} (T : Tree) : ∀ {{b0 b1 b2 b3 b4 : Iv}},
    chk W (mask W 243) Cu Cv n Q d d' T b0 b1 b2 b3 b4 = true →
    {' → '.join(f'0 < b{i}.d ∧ b{i}.l < b{i}.u' for i in range(5))} →
    ∀ {{x0 x1 x2 x3 x4 : ℝ}}, {' → '.join(f'InI x{i} b{i}' for i in range(5))} →
    ∃ {ys} : ℝ, 0 ≤ y1 ∧ 0 ≤ y2 ∧ 0 ≤ y3 ∧ 0 ≤ y4 ∧ 0 ≤ y5 ∧ 0 ≤ y6 ∧ 0 ≤ F1 Cu Cv n Q d d' x0 x1 x2 x3 x4 {ys} := by
  induction T with
  | L {ys} =>
    intro b0 b1 b2 b3 b4 h d0 d1 d2 d3 d4 x0 x1 x2 x3 x4 h0 h1 h2 h3 h4
    exact ⟨{', '.join(ys.split())}, {'Nat.cast_nonneg _, '*6}leaf_closed hW h d0 d1 d2 d3 d4 h0 h1 h2 h3 h4⟩
  | S k a b iha ihb =>
    intro b0 b1 b2 b3 b4 h d0 d1 d2 d3 d4 x0 x1 x2 x3 x4 h0 h1 h2 h3 h4
    rcases k with _ | _ | _ | _ | k
"""
for i in range(5):
    bx=lambda f:' '.join(f'({f} b{j})' if j==i else f'b{j}' for j in range(5))
    dd=lambda f:' '.join(f'({f} d{j})' if j==i else f'd{j}' for j in range(5))
    s+=f"""    · have h := (Bool.and_eq_true_iff (x := chk W (mask W 243) Cu Cv n Q d d' a {bx('lo')})
        (y := chk W (mask W 243) Cu Cv n Q d d' b {bx('hi')})).1 h
      rcases split_box h{i} with h{i} | h{i}
      · exact iha h.1 {dd('lo_ok')} h0 h1 h2 h3 h4
      · exact ihb h.2 {dd('hi_ok')} h0 h1 h2 h3 h4
"""
s+="end Bdg\n#print axioms Bdg.chk_sound\n"
open('BdSound.lean','w').write(s)
