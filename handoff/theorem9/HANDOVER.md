# Elementary route to LE >= (8/5) tau on more ranges of the mean degree: handover

Status: evidence from a floating-point linear programme (LP) only. No certificate exists, nothing here is proved except where stated. a = 4/5 throughout.

## 1. Statement to prove for a slice [cl, ch]
The slice lies strictly between two consecutive integers. b in (1/2, 1) is one rational number for the slice. For every real c in the slice and every (H, p) with
    p_v in Z - c and d_H(v) <= j_v := c + p_v for all v        (class C(c))
show  (S)  tr(diag(p) - A)^+ >= a tau(H) + b sum p_v.
Applied to p = d - c (trace 0) this gives LE = 2 tr(..)^+ >= (8/5) tau. The class is closed under induced subgraphs (p is kept, degrees drop), so induction on |V| works. It does not give QE.

## 2. Induction
X = diag(p) - A = M - N, mu, nu diagonals, m = min(mu,nu), D = max(mu,nu) = m + |p|, G = mu - b p = m + g(p), g(p) = (1-b)p for p >= 0, b|p| for p <= 0. Edge u~v: t = -M_uv, N_uv = 1 - t.
(i) isolated vertex: delete. (ii) G_x >= a for some x: delete x. So G < a everywhere from now on; this bounds p and m: m < a - g(p).
(iii) degree 1: vertex x with neighbour y, delete both. Needs a + b(p_x + p_y) <= mu_x + mu_y. Sufficient: for every pair of values j, j' >= 1 with g(p) < a, g(p') < a and every c in the slice
    a + b S <= max( S, S/2 + sqrt(1 + (p-p')^2/4) ),  S = p + p'.        (K2)
  Lean form (`Pair.edge_trace`): replace the square root by (e(p-p') + 2f)/2 for a rational point e^2 + f^2 = 1. Alternatively allow cells with d = 1 below; the edge argument is valid for d >= 1, then (K2) is not needed.
  `k2(c,b)` in scan.py computes the margin of (K2).
(iv) otherwise all d >= 2, and sum over edges of E'(u,v) >= 0 suffices:

## 3. The edge inequality (EI)
    e(u;v) = G_u (1 + 1/d_u) - a
             + kappa_u [ t(1-t)/D_u - m_u/d_u ]                                       (K)   kappa <= 1
             - lam_u   [ nu_v + p_v/d_u - t^2/D_u ]                                   (R)   lam >= 0
             - q_u     [ mu_v + (d_v - 1 - p_v)/d_u - (1-t)^2/D_u ]                   (Q)   q >= 0
             - r_u     [ m_u(nu_v + p_v/d_u) - m_u t^2/D_u - (|p_u|/D_u)(2 s t - s^2) ]     (R')  r >= 0, only if p_u <= 0; s any fixed number, several s may be used at once
    C_K(u,v) = K_uu mu_u p_u(mu_u+nu_u)/d_u + (same for v) + (K_uu nu_u + K_vv nu_v) t(1-t) - 2 K_uv t^3    (S)   K_uv = sum_g th_g w_g(u) w_g(v), th_g >= 0
    (EI)  E'(u,v) = e(u;v) + e(v;u) - C_K(u,v) >= 0
for all c in the slice and all states (j_u, d_u, m_u), (j_v, d_v, m_v) with 2 <= d <= j (or 1 <= d <= j), m >= 0, G <= a at both ends, and all t with
    C1 = mu_u mu_v - t^2 >= 0,   C2 = nu_u nu_v - (1-t)^2 >= 0.
The four families, (S) and the summation are proved in Lean for any multipliers that depend only on the state of u (`Pair.row`, `Pair.RR`, `Bdg.QQ`, `Bdg.vertex_sum`, `Pair.schur`; first proofs in bounded-degree/PROOF.md, sections 3, 4).
Variables: c, m_u, m_v, t (four), for each pair of (j, d).
*Degrees.* If the multipliers are the same for all d in [d1, d2] (same j), it is enough to check the four corners: d_u E' is a concave quadratic function of d_u because q_v >= 0 (`Bdg.deg_interp`, `Bds.deg_interp`).

## 4. What I tested
lp.py: `run(c, b, cw, NM)` maximises the margin s with E' >= s at ONE value of c. Separate multipliers for every (j, d), piecewise linear in m with NM equidistant nodes; one s = 1/2 in (R'); kernels w = indicator of an interval of j. States and t on a grid, constraints added when violated. cw=True adds Lam*(G - a + a/(d+1)) (Caro-Wei). lp2.py adds a penalty ga for lost edges and allows d = 1. scan*.py are drivers.
A few seconds to 20 s per run. The grid can miss the worst t; a certificate will have a slightly smaller margin than printed.
Best margin over b in {.59, .605, .62, .635} (scan3, NM=5), for c = 4.85, 5.15, 5.25 from scan (NM=6, other b):
  4.8 .026 (.62) | 4.85 .018 (.62) | 4.9 -.005 | 4.95 < 0 | 5.05 -.025 (.60) | 5.1 .064 (.605) | 5.15 .067 (.60) | 5.25 .073 (.58) | 5.28 .077 (.59) | 5.52 .091 (.59) | 5.58 .065 (.605)
  5.64 .049 (.605) | 5.7 .017 (.62) | 5.8 -.010 | 6.1 -.003 (.605) | 6.15 .039 (.605) | 6.25 .045 (.59) | 6.55 .066 (.605) | 6.65 .020 (.62)
Not tested: 7 and above; b as a finer variable; several s; more general kernels; kappa below -5.
Useful targets: [4.77, 4.87], [5.1, 5.72], [6.12, 6.28], [6.5, 6.66]; then 7.13-7.285 and so on.
*Penalty* (statement a tau + b tr P - ga sum (j_v - d_v); lp2): tried (b, ga) = (.62,0), (.62,.01), (.64,.01), (.66,.015), (.68,.015), (.68,.02), (.70,.03) at c = 4.85, 5.0, 5.2. At 5.0 always negative, best -.06 at (.64,.01). The loss at a deletion was bounded crudely by ga (d_u - 1) per edge, without credit for triangles; in K_n that credit is everything. This crude bound, not the idea, may be what fails.

## 5. Which certificates Lean can take
The checkers prove a polynomial nonnegative on boxes by nonnegative Bernstein coefficients, in exact integers. For each pair of cells i <= j and each corner (d, d') a binary tree. At a leaf, with integers y1..y6 >= 0 in units of 1/4096 (choose them freely per leaf):
    F = D_u D_v E' - (y1 + y5 D_u D_v) C1 - (y2 + y6 D_u D_v) C2 - y3 (a - G_u) - y4 (a - G_v)
must have only nonnegative Bernstein coefficients on the box in (c, m_u, m_v, t). No strict margin is needed. Infeasible boxes: large y's.
Please produce, per slice, two text files like bounded-degree/certificates (bounded.py and bounded3.py in this folder are my translators):
 NAME.txt   line 1: `cl ch b`;  line 2: `NC NW th_1 .. th_NW`;  line 3: the list of s used in (R');  then one line per cell:
            j d1 d2 m0 m1   k0 k1  l0 l1  q0 q1  (r0 r1 for each s)  (w0 w1 for each g)
            all rationals; kappa = k0 + k1 m, and so on, affine in m on [m0, m1]; constant in c. If multipliers must also depend on c, say so (it is possible, one more coefficient).
 NAME.tree  `R i d j d'` then the tree in preorder: `S k` (halve variable k: 0 = c, 1 = m_u, 2 = m_v, 3 = t; lower half first), `L y1 y2 y3 y4 y5 y6`.
Root box: c in [cl, ch], m in the cells, t in a fixed rational interval containing [1 - max sqrt(nu nu'), max sqrt(mu mu')], e.g. [-1, 2].
Side conditions: for each j for which g(j - c) < a somewhere on the slice and each d with 2 <= d <= j (or 1 <= d), the cells cover 0 <= m <= max over the slice of a - g(j - c); 0 <= lam, q, r and kappa <= 1 at the ends of each m-interval; r = 0 if j > c; th >= 0; (K2) if d = 1 is not covered.
*Size.* Small common denominators (1000 to 4000) are best. Without (S) the degree is about (3,2,2,2); with (S) about (5,4,4,3), five or six times as many coefficients, so use few kernels and w constant on a cell if possible. Kernel time so far: about 5 ms per leaf with 243 coefficients, about 30 ms with 1600. So 100,000 to 300,000 leaves in total are fine. Please split the output so that no slice has more than about 50,000 leaves.
*Which checker.* Edge2/Sound2 has (K),(R),(R'),(S) with p = k - phi but not (Q), and only two degree classes. Bdg has (K),(R),(Q),(R') with p a free variable. Bds is Bdg plus one kernel. A new checker for the format above is a combination of the two and is my job; the search does not have to wait for it.
An exact checker in Python for this format, written from this text, would be a useful independent test before I start.
