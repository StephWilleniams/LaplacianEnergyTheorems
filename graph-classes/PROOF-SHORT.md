# Short proofs for the graph classes, as proved in Lean

This file gives the proofs behind Theorem `thm:maxdeg` (a) and Theorem `thm:classes` (a), (b) and (e) in the form in which they were checked in Lean.
They differ from `graph-classes/PROOF.md` and `bounded-max-degree/PROOF.md`. Parts (c) and (d) were formalised along the written proofs; section 5 lists the small changes.
Lean names are in `code`; the file is named where it is not obvious.

## 0. Conventions

‖X‖ is the trace norm (sum of |eigenvalues|) of a symmetric matrix. L, A are the Laplacian and adjacency matrix, n the number of vertices, α the independence number, τ = n - α,
c the mean degree. LE(G) = ‖L - cI‖. For a principal submatrix we write X[S].

**Pinching** (`tn_pinch`). If S, T are disjoint sets of indices, ‖X‖ ≥ ‖X[S]‖ + ‖X[T]‖.

**Reflections** (`tn_refl`). If S is symmetric and S² = d²I with d > 0, then d‖X‖ ≥ tr(XS). [Write X = R - R' with R, R' positive semidefinite and ‖X‖ = tr R + tr R'. The matrices dI ± S are positive semidefinite.]

**Matchings** (`tn_match`). Let M be a set of disjoint pairs {u,v} with X_uv = -1. Then ‖X‖ ≥ 2|M| + Σ X_ww over the indices w outside the pairs. [Take S_uv = -1 on the pairs and S_ww = 1 outside.]

A **labelled graph** is a graph H with integers k_v ≥ d_H(v). For real c put X(H) = diag(k_v - c) - A(H). For k_v = d_H(v) this is L - cI. If vertices are deleted from H, the other vertices keep
their labels, and X of the smaller graph is a principal submatrix of X(H).

## 1. At most one cycle in every component (Theorem `thm:classes` (b), Theorem `thm:maxdeg` (a))

λ₂ = (43√5 - 15)/41 and γ = (5 - √5)/2.

**Lemma 1** (`Cyc.tn_cycle`). Let 0 ≤ c ≤ 2 and let the cycle C_m have labels k_i ≥ 2. Then ‖X(C_m)‖ ≥ 2⌈m/2⌉ = 2τ(C_m), except possibly if m = 5 and all labels are 2.

*Proof.* If m is even, use a perfect matching. Let m be odd; we need m + 1. Write k_i - c = δ + z_i with δ = 2 - c ∈ [0,2] and integers z_i ≥ 0.
 1. The reflection S = I - (2/m)J gives ‖X‖ ≥ (1 - 2/m) Σ(δ + z_i) + 4 (`Cyc.tn_J`). This is at least m + 1 if δ ≥ 1, and also if m = 3.
 2. If some z_i ≥ 2, match the other m - 1 vertices and leave i alone: ‖X‖ ≥ (m - 1) + 2 + δ.
 3. There remain δ < 1, z ∈ {0,1}^m and m ≥ 5. For m = 5 and z ≠ 0 the norm is at least 6, and for m = 7 it is at least 8. Both are finite checks: for each z one or a few reflections with
    rational entries prove the bound for all δ ∈ [0,1], because tr(XS) is linear in δ.
 4. m ≥ 9 and some z_i = 1. Cut the cycle into the path on the 8 vertices after i and the rest, which is a path with an odd number of vertices whose last vertex is i. For the path P_8 with any labels δ + z_j, z ∈ {0,1}^8,
    the norm is at least 9 - δ (finite check, one reflection for each z). The rest gives at least (m - 9) + (1 + δ). The sum is m + 1.
 5. m ≥ 9 and z = 0. For m = 9 one reflection gives 10. For m ≥ 11 cut off a path with 10 vertices, whose norm is at least 12 - δ; the rest gives (m - 11) + δ. ∎

The finite checks use 422 reflections for 417 labelled matrices (`CycCertData.lean`).

**Theorem 2** (`oneCycle_ind`). Let 0 ≤ c ≤ 2, 0 ≤ D ≤ 2 and -1 ≤ s ≤ 0 with s(2 - 2c) ≤ D. Let H be a labelled graph in which every component has at most one cycle. If H contains an induced 5-cycle whose labels are all 2, assume that
   ‖X(C_5)‖ ≥ 3(2 - D) + 5s(2 - c) for this cycle with labels 2.   (*)
Then ‖X(H)‖ ≥ (2 - D) τ(H) + s Σ_v (k_v - c).

*Proof.* Induction on the number of vertices. The hypotheses pass to induced subgraphs. By pinching it is enough to remove a set of vertices for which the norm of the block pays for the loss on the right side.
 * *A vertex v of degree 0.* τ does not change, and |k_v - c| ≥ s(k_v - c).
 * *A vertex x of degree 1 with neighbour y.* Remove both. τ decreases by at most 1, the block has norm ≥ 2, and since k_x, k_y ≥ 1 and s ≤ 0, s(k_x + k_y - 2c) ≤ s(2 - 2c) ≤ D.
 * *All degrees are at least 2.* A connected graph with at most one cycle has at most as many edges as vertices, so all degrees are 2 and every component is a cycle. Remove one of them, C_m. Its labels are at least 2, so
   s Σ(k_v - c) ≤ 0 on it, and Lemma 1 pays for τ(C_m) = ⌈m/2⌉. In the exceptional case use (*). ∎

**Corollary 3** (`lapEnergy_ge_two_tau_of_oneCycle`). If every component of G has at most one cycle and none is a C_5, then LE(G) ≥ 2τ(G).
*Proof.* The mean degree is at most 2. Take k_v = d(v), D = s = 0; then Σ(k_v - c) = 0. An induced 5-cycle whose vertices have degree 2 in G is a component. ∎

**Theorem 4** (`lapEnergy_gt_lam2_of_oneCycle`). If every component of G has at most one cycle and G has an edge, then LE(G) > λ₂ τ(G).
*Proof.* Put E = ‖X(C_5)‖ for labels 2. Lemma 1, step 1, gives E ≥ 10 - 3c. For γ ≤ c ≤ 2 the eigenvalues of C_5 give E = c + 2√5.
If c ≤ 4/3, then E ≥ 6 and D = s = 0 works: LE ≥ 2τ. Let c > 4/3. If E ≥ 6 the same holds. Otherwise put D = 2(6 - E)(c - 1)/(c + 4) and s = -(6 - E)/(c + 4). Then s(2 - 2c) = D, and (*) is an equality.
It remains to see that D < 2 - λ₂ = (97 - 43√5)/41 =: η. For c < γ, 2(6 - E)(c - 1) - η(c + 4) ≤ 2(3c - 4)(c - 1) - η(c + 4) = 6(c - γ)(c - c'), with c' < 1; for c > γ the same expression is -2(c - γ)(c - c'') with c'' < 1.14.
Both are negative. And c ≠ γ, because c is rational. ∎

A graph of maximum degree at most 2 has at most one cycle in every component (`oneCycle_of_degree_le_two`), so Theorem 4 contains Theorem `thm:maxdeg` (a) (`lapEnergy_gt_maxDegree_two`).
The constant is best possible: for x copies of C_5 and y copies of K_2 with y/x → 5(1 + √5)/4 from below, the ratio tends to λ₂ (`lam2_best`).

*What is not needed:* matching numbers, the lemma τ(H) = k + 1 + τ(F), and the statement (P4) for mean degree at most 1.

## 2. Trivially perfect graphs (Theorem `thm:classes` (a), first part)

A connected trivially perfect graph has a vertex that is joined to all others (`TPset_of_no_path`: take a vertex of largest degree).

For a projection Q (Q = Qᵀ = Q²) and a graph S put F(S,c,Q) = tr((L_S - cI)Q). Then tr(L_S - cI)^+ ≥ F(S,c,Q). Let z(S) be the degree sum.

**Theorem 5** (`tp_ind`). Let m ≥ 1 be an integer, m - 1 < C ≤ m, β = 1 - 1/m. Let S be a trivially perfect graph with n ≥ 1 vertices, j ≥ 0 an integer with j ≤ C, and c = C - j. There is a projection Q with Q·1 = 0 such that
   F(S,c,Q) ≥ τ(S) + β (z(S) - cn) + j(c + 1 - n)/m.
For j = 0 this is tr(L_S - CI)^+ ≥ τ + β tr(L_S - CI), the inequality needed for LE ≥ 2τ.

The number j is the number of ancestors of S in the forest that describes a larger trivially perfect graph. The last term is what these ancestors have to give or receive.

*Proof.* Induction on n.
 * *n = 1.* Q = 0. The claim is ((m - 1) - j) c ≥ 0. If c > 0 then j < C ≤ m, so j ≤ m - 1.
 * *S is disconnected*, S = S₁ ∪ S₂. Add the projections. The right side is additive except for the last term, where j(c+1-n₁)/m + j(c+1-n₂)/m - j(c+1-n)/m = j(c+1)/m ≥ 0.
 * *S has a vertex r joined to all others, n ≥ 2, c ≤ 1.* Take Q = I - J/n, so F = z - c(n-1). As j ≥ C - 1 > m - 2, we have j ≥ m - 1. With z ≥ 2(n - 1) and τ ≤ n - 1, m times the difference of the two sides is at least
   z - 2(n-1) + (j - (m-1))(n - 1 - c) + (n-1)(1-c) ≥ 0.
 * *S has such a vertex r, n ≥ 2, c > 1.* Then j + 1 ≤ C. Apply the induction hypothesis to S - r and j + 1, and call the projection Q'. Let w = (-(n-1), 1, ..., 1) with the first entry at r. Since Q'·1 = 0, Q = Q' + wwᵀ/|w|² is a
   projection with Q·1 = 0. Here L_S w = n w, and on vectors with sum 0 on S - r, L_S acts as L_{S-r} + I. So F(S,c,Q) = F(S - r, c - 1, Q') + n - c. With τ(S) ≤ 1 + τ(S - r) and z(S) = z(S-r) + 2(n-1) the claim follows,
   with equality in all estimates. ∎

## 3. Split graphs and the theorem for components (Theorem `thm:classes` (a), second part)

The proof for connected split graphs (`Wset_of_split`) follows the text, with two changes. The bounds (a) and (b) of the text are F(S,c,Q) for Q = (projection onto the vectors on K with sum 0) + (coordinates i ∈ I with d_i > c), and for Q = I - J/n.
Because S is connected, c ≤ 1 needs only the second bound, so (P4) is not used. The exceptions are treated by other projections, without characteristic polynomials:
 * k = 2: the two edges of a matching between K and I, that is, Q projects onto (e_u - e_a)/√2 and (e_v - e_b)/√2.
 * k = 3 with 3 edges between K and I, and k = 4 with 5 edges (|I| = 2): the vectors with sum 0 on K ∪ {i}, where i ∈ I has the larger degree.
 * k = 3 with 4 edges: the vectors on S with sum 0 that are orthogonal to e_i - e_j, I = {i,j}.

Complete multipartite graphs with parts q₁, ..., q_p satisfy the same inequality (`CT.phM_ge`, `multi_rep`). Their Laplacian eigenvalues are 0, n (p - 1 times) and n - q_i (q_i - 1 times).
So the theorem in Lean is a little stronger than part (a) of the text:

**Theorem 6** (`lapEnergy_ge_two_tau_of_components`). If every component of G is a split graph, a trivially perfect graph or a complete multipartite graph, then LE(G) ≥ 2τ(G).

Different components may be of different kinds.

## 4. Connected graphs with few cycles (Theorem `thm:classes` (e))

κ = √5 - 2 and ε = κ/10.

**Theorem 7** (`forest_ind`, `WT_tree`). For every tree T with n ≥ 3 vertices, ‖L_T - 2I‖ ≥ 2τ(T) + ε(n + 14).

*Proof.* We work with labelled forests H, where the labels are the degrees in T, and c = 2. An edge never has the labels 1, 1. Give weights: a vertex has weight κ if its label is 1, -ε if its label is 2, and 0 otherwise. An edge has weight 2ε if both labels are 2,
-ε if exactly one label is 2, and 0 otherwise. Let W(H) be the total weight.

*Claim:* ‖X(H)‖ ≥ 2τ(H) + W(H). Induction, by removing blocks. The norm of the block of an edge is at least 2, and at least √5 = 2 + κ if the labels are different, because the trace norm of the 2 × 2 matrix with diagonal p, q and off-diagonal entries -1 is at least √((p - q)² + 4).
 * *An isolated vertex.* |k - 2| is at least its weight.
 * *A leaf x with neighbour y, not both labels 2.* Remove x and y; τ decreases by at most 1. If y has label 2 it has at most one other neighbour. If the labels are different and one of them is 1, or exactly one is 2, the weight that is lost is at most κ;
   if both labels are at least 3 it is at most 0.
 * *Both labels 2.* If y has no other neighbour, or its other neighbour z does not have label 2, remove x and y; the weight lost is at most 0. Let z have label 2.
   - If z has no further neighbour, remove the path x, y, z. The weight lost is ε, τ decreases by at most 1, and the norm of the block is at least 2.8.
   - If z has a further neighbour w with label 2, remove x, y, z, w. The weight lost is at most 4ε < 0.1, τ decreases by at most 2, and the norm of the block is at least 4.4.
   - If w does not have label 2, remove x, y, z, w and use the blocks {x,y} and {z,w}, with norms ≥ 2 and ≥ 2 + κ. The weight lost is at most κ.

*The weight of T.* An edge with labels k, l has weight at least ε(3[k = 2] - 2) + ε(3[l = 2] - 2). Give each end its term. Then the total weight is at least the sum over v of 8ε, ε or -2d(v)ε
if d(v) = 1, d(v) = 2 or d(v) ≥ 3. In all cases this is at least ε(1 - 7(d(v) - 2)). Now Σ(d(v) - 2) = -2. ∎

**Theorem 8** (`lapEnergy_gt_two_tau_of_sparse`). If G is connected with n vertices and n - 1 + g edges, g ≥ 1 and n ≥ 255g, then LE(G) > 2τ(G).
*Proof.* Let T be a spanning tree. L_G - L_T is positive semidefinite with trace 2g, and ‖(c - 2)I‖ = 2(g - 1). So LE(G) ≥ ‖L_T - 2I‖ - 4g + 2. An independent set of T becomes independent in G after removing one end of each of the g other edges,
so τ(T) ≥ τ(G) - g. Hence LE(G) ≥ 2τ(G) + ε(n + 14) - 6g + 2, and ε · 255 > 6. ∎

*What is not needed:* runs of vertices of degree 2, maximum matchings and augmenting paths.

## 5. Cographs and triangle-free graphs

(c) The Lean proof (`CT.ine`, `lapEnergy_ge_of_cograph`, `cograph_best`) uses the inequalities (C1), (C2), (C3) of the text with the same case distinctions. The four Turán inequalities (T) are proved only for cographs, by the same induction.
The eigenvalues are not used as such: for each cotree there is a list of integers, and for every real c a projection Q with tr((L - cI)Q) equal to the sum of the positive parts of (entry - c) (`Rep.spec`).

(d) The Lean proof (`TriangleFree.lean`) follows the text and uses its certificates.
