#!/usr/bin/env python3
"""Independent check of the explicit graphs of the second audit round.

Input: dump.out, written by Dump.lean (`#eval` of the Lean definitions: the edge lists as Lean sees them).
Every graph is built again here from the description in paper/main.tex, compared with the Lean edge list,
and its numbers (n, m, alpha, tau, LE, QE) are computed in floating point (alpha exactly).
Nothing here is imported from the repository.
"""
import ast, itertools, math, re, sys
import numpy as np
import networkx as nx

OK = True
def check(name, cond, detail=""):
    global OK
    print(("  ok   " if cond else "  FAIL ") + name + (("   " + detail) if detail else ""))
    if not cond:
        OK = False

# ---------------------------------------------------------------- read the dump
dump = {}
for line in open(sys.argv[1] if len(sys.argv) > 1 else "dump.out"):
    line = line.rstrip("\n")
    if not line:
        continue
    key, _, rest = line.partition(" ")
    if key == "pathOfCliques":
        key = "poc_loops" if rest.startswith("loops") else "poc_block"
        rest = rest[rest.index("["):]
    dump[key] = rest
def edges(key):
    return {tuple(sorted(e)) for e in ast.literal_eval(dump[key])}

# ---------------------------------------------------------------- tools
def graph(n, E):
    G = nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(E); return G
def alpha(G):
    """exact independence number: sum over components of the clique number of the complement"""
    a = 0
    for comp in nx.connected_components(G):
        H = nx.complement(G.subgraph(comp))
        a += max(len(c) for c in nx.find_cliques(H))
    return a
def energies(G):
    n = G.number_of_nodes(); m = G.number_of_edges()
    A = nx.to_numpy_array(G, nodelist=sorted(G.nodes())); D = np.diag(A.sum(1))
    c = 2 * m / n
    le = np.abs(np.linalg.eigvalsh(D - A) - c).sum()
    qe = np.abs(np.linalg.eigvalsh(D + A) - c).sum()
    return le, qe
def disjoint(*graphs):
    G = nx.Graph(); off = 0
    for H in graphs:
        nodes = sorted(H.nodes()); idx = {v: off + i for i, v in enumerate(nodes)}
        G.add_nodes_from(idx.values()); G.add_edges_from((idx[u], idx[v]) for u, v in H.edges()); off += len(nodes)
    return G
K = nx.complete_graph
def srg(G):
    """(n, k, lambda, mu) if G is strongly regular, else None"""
    n = G.number_of_nodes(); A = nx.to_numpy_array(G, nodelist=sorted(G.nodes())).astype(int)
    k = set(A.sum(1)); A2 = A @ A
    lam = {A2[i, j] for i in range(n) for j in range(n) if i != j and A[i, j]}
    mu = {A2[i, j] for i in range(n) for j in range(n) if i != j and not A[i, j]}
    return (n, k.pop(), lam.pop(), mu.pop()) if len(k) == len(lam) == len(mu) == 1 else None

# ---------------------------------------------------------------- 18 vertices (Proposition prop:counterexample)
print("graph18")
E = {(i, j) for i in range(6) for j in range(i + 1, 6)}                 # K6 on 0..5
E |= {(i, j) for i in range(6, 12) for j in range(12, 18)}              # K66
E |= {(6, 7), (12, 13), (0, 8)}                                          # one edge in each part; bridge at 8, not on an added edge
check("Lean edges = paper", edges("graph18") == E)
G = graph(18, E); le, qe = energies(G)
check("n, m, connected", (G.number_of_nodes(), G.number_of_edges(), nx.is_connected(G)) == (18, 54, True))
check("alpha = 6, tau = 12", alpha(G) == 6)
check("LE = 23.61 < 24", abs(le - 23.61) < 0.005 and le < 24, f"LE = {le:.6f}")

# ---------------------------------------------------------------- 20 vertices
print("graph20")
parts = [range(8, 12), range(12, 16), range(16, 20)]
E = {(i, j) for i in range(8) for j in range(i + 1, 8)}
E |= {(i, j) for a in range(3) for b in range(a + 1, 3) for i in parts[a] for j in parts[b]}   # K444
E |= {(8, 9), (12, 13), (16, 17), (0, 10)}
check("Lean edges = paper", edges("graph20") == E)
G = graph(20, E); le, qe = energies(G)
check("n, m, connected", (G.number_of_nodes(), G.number_of_edges(), nx.is_connected(G)) == (20, 80, True))
check("alpha = 4, tau = 16", alpha(G) == 4)
check("LE = 31.66 < 31.7 < 32", abs(le - 31.66) < 0.005 and le < 31.7, f"LE = {le:.6f}")

# ---------------------------------------------------------------- 13 vertices, QE
print("graph13")
k5 = [3, 4, 7, 8, 12]
E = {tuple(sorted(e)) for e in itertools.combinations(k5, 2)} | {(2, 12)}
E |= {(0, 6), (0, 9), (0, 10), (1, 5), (1, 6), (2, 10), (2, 11), (5, 9), (5, 10), (9, 11)}
check("Lean edges = paper", edges("graph13") == E)
G = graph(13, E); le, qe = energies(G)
check("n, m, connected", (G.number_of_nodes(), G.number_of_edges(), nx.is_connected(G)) == (13, 21, True))
check("alpha = 4, tau = 9", alpha(G) == 4)
check("QE = 17.859 < 17.9 < 18", abs(qe - 17.859) < 0.0005 and qe < 17.9, f"QE = {qe:.6f}")

# ---------------------------------------------------------------- small unions
print("small unions")
C5 = nx.cycle_graph(5)
check("Lean C5.G = 5-cycle", edges("c5") == {tuple(sorted(e)) for e in C5.edges()})
check("Mathlib cycleGraph 5 = 5-cycle", edges("cycle5") == {tuple(sorted(e)) for e in C5.edges()})
check("Mathlib cycleGraph 4 = 4-cycle", edges("cycle4") == {(0, 1), (1, 2), (2, 3), (0, 3)})
check("Mathlib pathGraph 4 = path", edges("path4") == {(0, 1), (1, 2), (2, 3)})
G = disjoint(C5, K(2), K(2), K(2)); le, qe = energies(G)
check("C5 + 3 K2: n = 11, tau = 6, LE = 82/11 + 2 sqrt 5 = 11.93 < 12",
      G.number_of_nodes() == 11 and 11 - alpha(G) == 6 and abs(le - (82 / 11 + 2 * math.sqrt(5))) < 1e-9 and abs(le - 11.93) < 0.005, f"LE = {le:.6f}")
G = disjoint(K(3), K(2)); le, qe = energies(G)
check("K3 + K2: QE = 28/5, tau = 3", abs(qe - 28 / 5) < 1e-9 and 5 - alpha(G) == 3, f"QE = {qe:.6f}")
G = disjoint(K(4), K(2), K(2)); le, qe = energies(G)
check("K4 + 2 K2: QE = 8, tau = 5", abs(qe - 8) < 1e-9 and 8 - alpha(G) == 5, f"QE = {qe:.6f}")

# ---------------------------------------------------------------- Clebsch
print("Clebsch graph")
CL = graph(16, edges("clebsch"))
# independent model: even-weight words of length 5, adjacent when they differ in exactly four places
ev = [w for w in itertools.product((0, 1), repeat=5) if sum(w) % 2 == 0]
M = nx.Graph(); M.add_nodes_from(range(16))
M.add_edges_from((i, j) for i in range(16) for j in range(i + 1, 16) if sum(a != b for a, b in zip(ev[i], ev[j])) == 4)
check("Lean graph is srg(16,5,0,2)", srg(CL) == (16, 5, 0, 2), str(srg(CL)))
check("isomorphic to the halved 5-cube model", nx.is_isomorphic(CL, M))
check("alpha = 5", alpha(CL) == 5)
G = disjoint(CL, K(4), K(4), K(4), K(4)); le, qe = energies(G)
check("Clebsch + 4 K4: mean degree 4, LE = 40, tau = 23", 2 * G.number_of_edges() / 32 == 4 and abs(le - 40) < 1e-9 and 32 - alpha(G) == 23, f"LE = {le:.6f}")

# ---------------------------------------------------------------- GQ(2,4)
print("GQ(2,4): the 27 lines")
pairs = ast.literal_eval(re.sub(r"([abc]\d+)", r"'\1'", dump["gq24"]))
names = sorted({x for p in pairs for x in p})
L27 = nx.Graph(); L27.add_nodes_from(names); L27.add_edges_from(pairs)
check("27 vertices", len(names) == 27 and dump["gq24n"] == "27")
check("Lean graph is srg(27,10,1,5)", srg(L27) == (27, 10, 1, 5), str(srg(L27)))
# independent model: points of the elliptic quadric x0 x1 + x2 x3 + x4^2 + x4 x5 + x5^2 = 0 in PG(5,2), adjacent when orthogonal
def q2(x): return (x[0] * x[1] + x[2] * x[3] + x[4] * x[4] + x[4] * x[5] + x[5] * x[5]) % 2
P2 = [x for x in itertools.product((0, 1), repeat=6) if any(x) and q2(x) == 0]
Q27 = nx.Graph(); Q27.add_nodes_from(range(len(P2)))
Q27.add_edges_from((i, j) for i in range(len(P2)) for j in range(i + 1, len(P2))
                   if (q2(tuple((a + b) % 2 for a, b in zip(P2[i], P2[j]))) - q2(P2[i]) - q2(P2[j])) % 2 == 0)
check("the quadric model has 27 points", len(P2) == 27)
check("isomorphic to the collinearity graph of Q^-(5,2) = GQ(2,4)", nx.is_isomorphic(L27, Q27))
a27 = alpha(L27); check("alpha = 6", a27 == 6)
le27, qe27 = energies(L27)
G = disjoint(L27, K(9), K(9), K(9)); le, qe = energies(G)
check("54 vertices: LE = 72, alpha = 9, tau = 45", G.number_of_nodes() == 54 and abs(le - 72) < 1e-8 and alpha(G) == 9, f"LE = {le:.6f}")
G = disjoint(*([L27] * 13 + [K(13)] * 27)); le, qe = energies(G)
tauQ = G.number_of_nodes() - (13 * a27 + 27)
check("13 GQ(2,4) + 27 K13: QE = 936, tau = 597, ratio 312/199", abs(qe - 936) < 1e-7 and tauQ == 597 and abs(936 / 597 - 312 / 199) < 1e-12, f"QE = {qe:.6f}")

# ---------------------------------------------------------------- GQ(3,9)
print("GQ(3,9)")
pts = ast.literal_eval(dump["pts"])
def vec(a): return tuple(a // 3 ** i % 3 for i in range(6))
mine = []
for x in itertools.product(range(3), repeat=6):
    if any(x) and sum(t * t for t in x) % 3 == 0:
        if x[next(i for i in range(6) if x[i])] == 1:      # one vector for each projective point
            mine.append(sum(t * 3 ** i for i, t in enumerate(x)))
check("112 isotropic points of x0^2+...+x5^2 = 0 in PG(5,3)", len(mine) == 112)
check("Lean list pts = these points, each once", len(pts) == 112 and sorted(pts) == sorted(mine))
E39 = {(i, j) for i in range(112) for j in range(i + 1, 112) if sum(a * b for a, b in zip(vec(pts[i]), vec(pts[j]))) % 3 == 0}
check("Lean edges = orthogonality", edges("gq39") == E39)
G39 = graph(112, E39)
check("srg(112,30,2,10)", srg(G39) == (112, 30, 2, 10), str(srg(G39)))
# it is the collinearity graph of a generalised quadrangle of order (3,9)
lines = [frozenset(c) for c in nx.find_cliques(G39)]
check("maximal cliques: 280 lines of 4 points", len(lines) == 280 and {len(l) for l in lines} == {4})
on = {p: [l for l in lines if p in l] for p in range(112)}
check("10 lines through each point", {len(v) for v in on.values()} == {10})
check("two lines meet in at most one point", all(len(a & b) <= 1 for a, b in itertools.combinations(lines, 2)))
check("GQ axiom: a point off a line is collinear with exactly one point of it",
      all(sum(1 for q in l if G39.has_edge(p, q)) == 1 for l in lines for p in range(112) if p not in l))
a39 = alpha(G39); print(f"       alpha(GQ(3,9)) = {a39}   (Lean proves alpha <= 16)")
check("alpha <= 16", a39 <= 16)
ev = np.linalg.eigvalsh(nx.to_numpy_array(G39))
check("adjacency spectrum 30, 2^90, (-10)^21", sorted(np.round(ev).astype(int).tolist()) == sorted([30] + [2] * 90 + [-10] * 21) and np.abs(ev - np.round(ev)).max() < 1e-8)

# ---------------------------------------------------------------- 1064 vertices
print("graph1064")
E = edges("g1064"); B = edges("bridges")
G = graph(1064, E)
pieces = graph(1064, E - B)
comps = list(nx.connected_components(pieces))
check("n = 1064", dump["n1064"] == "1064")
check("without the bridges: 29 components, 3 of 112 and 26 of 28 vertices", sorted(len(c) for c in comps) == [28] * 26 + [112] * 3)
check("the 3 large components are GQ(3,9)", all(nx.is_isomorphic(pieces.subgraph(c), G39) for c in comps if len(c) == 112))
check("the 26 small ones are K28", all(pieces.subgraph(c).number_of_edges() == 28 * 27 // 2 for c in comps if len(c) == 28))
check("28 bridges, none of them an edge of a piece", len(B) == 28 and B <= E and all(not pieces.has_edge(*e) for e in B))
centre = next(c for c in comps if all(any(v in c for v in e) for e in B))
ends = [(u, v) if u in centre else (v, u) for u, v in B]
check("the bridges start at the 28 different vertices of one K28", len(centre) == 28 and len({u for u, _ in ends}) == 28)
other = [next(i for i, c in enumerate(comps) if v in c) for _, v in ends]
check("and end in the 28 other components, one each", len(set(other)) == 28 and all(comps[i] is not centre for i in other))
check("connected, n - 1 + (m - n + 1): edges", nx.is_connected(G) and G.number_of_edges() == 3 * 112 * 30 // 2 + 26 * 378 + 28)
check("mean degree 28", 2 * G.number_of_edges() / 1064 == 28)
le, qe = energies(G)
a1064 = alpha(pieces)            # upper bound for alpha(G)
# alpha(G): every component keeps its alpha when one vertex is forbidden (K28: trivially; GQ(3,9): vertex-transitive), so alpha(G) = alpha(pieces)
lo = 0
I = set()
for c in comps:
    H = pieces.subgraph(c)
    forb = {v for _, v in ends if v in c} | ({u for u, _ in ends} - {next(iter(centre))} if c is centre else set())
    Hc = nx.complement(H.subgraph(set(c) - forb))
    best = max(nx.find_cliques(Hc), key=len) if Hc.number_of_nodes() else []
    I |= set(best)
check("an independent set of G of size alpha(pieces)", all(not G.has_edge(u, v) for u, v in itertools.combinations(I, 2)) and len(I) == a1064, f"alpha = {len(I)}")
tau = 1064 - len(I)
check("LE <= 1624, tau >= 990, LE < 1.641 tau", le <= 1624 and tau >= 990 and le < 1.641 * tau, f"LE = {le:.4f}, tau = {tau}, ratio = {le / tau:.5f}")
print(f"       README: 'an exact computation outside Lean gives the ratio 1.63672'; here {le / tau:.5f}")

# ---------------------------------------------------------------- the chordal example
print("chordal example")
sz = ast.literal_eval(dump["sz"])
check("sizes 900, 1140, 13, 1140, 900", sz == [900, 1140, 13, 1140, 900])
blk = ast.literal_eval(dump["poc_block"].replace("true", "True").replace("false", "False"))
check("Lean: cliques i, j completely joined iff |i - j| <= 1 (different vertices)", blk == [[abs(i - j) <= 1 for j in range(5)] for i in range(5)])
check("Lean: no loops", dump["poc_loops"] == "[false, false, false, false, false]")
n = 500 * sum(sz) + 48139 * 2000
deg = [sum(sz[j] for j in range(5) if abs(i - j) <= 1) - 1 for i in range(5)]
twom = 500 * sum(s * d for s, d in zip(sz, deg)) + 48139 * 2000 * 1999
check("n = 98324500, mean degree 2000", n == 98324500 and twom == 2000 * n)
alpha_path = 3          # cliques 0, 2, 4
tau = n - (500 * alpha_path + 48139)
check("tau = 98274861", tau == 98274861)
# spectrum of L of the path of cliques: deg_i + 1 with multiplicity sz_i - 1, and the quotient matrix
Qm = np.array([[(deg[i] - (sz[i] - 1) if i == j else (-sz[j] if abs(i - j) == 1 else 0)) for j in range(5)] for i in range(5)], dtype=float)
qev = np.linalg.eigvals(Qm).real
le_path = sum((sz[i] - 1) * abs(deg[i] + 1 - 2000) for i in range(5)) + np.abs(qev - 2000).sum()
le = 500 * le_path + 48139 * (2000 + 1999 * 0)      # K2000: eigenvalues 0 and 2000 (1999 times); |0 - 2000| = 2000
check("LE = 2 tau - 966.3", abs((2 * tau - le) - 966.3) < 0.05, f"2 tau - LE = {2 * tau - le:.3f},  2 - LE/tau = {2 - le / tau:.2e}")
# chordality of the same construction with small cliques, by networkx, and brute force check of the numbers on the small analogue
small = [3, 4, 2, 4, 3]; off = np.cumsum([0] + small)
S = nx.Graph(); S.add_nodes_from(range(off[-1]))
cl = [i for i in range(5) for _ in range(small[i])]
S.add_edges_from((u, v) for u in range(off[-1]) for v in range(u + 1, off[-1]) if abs(cl[u] - cl[v]) <= 1)
check("the same construction with small cliques is chordal, alpha = 3", nx.is_chordal(S) and alpha(S) == 3)

# ---------------------------------------------------------------- the cograph example
print("cograph example (r K2 join r K2)")
T = graph(12, edges("twoSides3"))
Mr = disjoint(K(2), K(2), K(2)); J = nx.complement(disjoint(nx.complement(Mr), nx.complement(Mr)))
check("twoSides 3 = (3 K2) join (3 K2) = K66 with a perfect matching in each side", nx.is_isomorphic(T, J))
def has_induced_P4(G):
    for a, b in G.edges():
        for x, y in ((a, b), (b, a)):
            for u in G[x]:
                if u == y or G.has_edge(u, y): continue
                for v in G[y]:
                    if v == x or v == u or G.has_edge(v, x) or G.has_edge(v, u): continue
                    return True
    return False
check("it has no induced P4", not has_induced_P4(T))
for r in (2, 5, 20):
    Mr = disjoint(*[K(2)] * r); H = nx.complement(disjoint(nx.complement(Mr), nx.complement(Mr)))
    G = disjoint(H, K(2 * r), K(2 * r)); le, qe = energies(G); tau = 8 * r - (r + 2)
    print(f"       r = {r}: LE = {le:.4f} (12 r = {12 * r}), tau = {tau}, ratio = {le / tau:.4f}  -> 12/7 = {12 / 7:.4f}")

# ---------------------------------------------------------------- lambda_2
print("lambda_2")
lam2 = (43 * math.sqrt(5) - 15) / 41
check("(43 sqrt 5 - 15)/41 = 1.9793", abs(lam2 - 1.9793) < 5e-5, f"{lam2:.6f}")
muC5 = np.linalg.eigvalsh(nx.laplacian_matrix(C5).toarray().astype(float))
def ratio_c5k2(x, y):
    c = (10 * x + 2 * y) / (5 * x + 2 * y)
    return (x * np.abs(muC5 - c).sum() + y * (abs(0 - c) + abs(2 - c))) / (3 * x + y)
check("formula for x C5 + y K2 agrees with the direct computation", abs(ratio_c5k2(3, 12) - energies(disjoint(*([C5] * 3 + [K(2)] * 12)))[0] / 21) < 1e-9)
best = min((ratio_c5k2(x, y), x, y) for x in range(1, 200) for y in range(0, 1000))
print(f"       smallest ratio among x C5 + y K2 (x < 200, y < 1000): {best[0]:.8f} at x = {best[1]}, y = {best[2]};  lambda_2 = {lam2:.8f}")
check("ratios of x C5 + y K2 stay above lambda_2 and come close", lam2 < best[0] < lam2 + 1e-6)

# ---------------------------------------------------------------- statements of the paper that are not in Lean (for the report)
print("claims of the paper without a Lean theorem")
A = nx.to_numpy_array(L27); ev = np.linalg.eigvalsh(A)
s = np.maximum(ev - 1, 0).sum() / 27
check("prop:cubic, equality for GQ(2,4), delta = 1", abs(10 * (1 - s) * (1 - 2 * s) - 1 * (1 + s) * (1 + 2 * s)) < 1e-9, f"s = {s:.6f}")
tp = np.maximum(np.linalg.eigvalsh(np.eye(27) - A), 0).sum()
check("Question 3, equality for GQ(2,4), P = I", abs(tp - (6 / 5 * 21 + 4 / 5 * 27 - 2 / 5 * 27)) < 1e-9, f"tr(I-A)^+ = {tp:.6f}")
check("Question 3, equality for K2, P = I", abs(2 - (6 / 5 + 8 / 5 - 4 / 5)) < 1e-12)
# Lemma lem:base, equality for disjoint edges with p = 1: tau = 1 per edge; n/6 + tr M/3 + 2 tr N with X = I - A: eigenvalues 0, 2
check("Lemma lem:base, equality for K2 with p = 1", abs(1 - (2 / 6 + 2 / 3 + 0)) < 1e-12)
wag = nx.circulant_graph(8, [1, 4])
best = min((energies(disjoint(*([K(3)] * x + [wag] * y)))[0] / (2 * x + (8 - alpha(wag)) * y), x, y) for x in range(0, 40) for y in range(1, 6))
print(f"       K3 and Wagner graph: smallest ratio found {best[0]:.5f} (x = {best[1]}, y = {best[2]}); 16 sqrt 15 - 60 = {16 * math.sqrt(15) - 60:.5f}")
c12 = nx.circulant_graph(12, [2, 3]); G = disjoint(c12, K(3), K(3), K(3), K(3)); le, _ = energies(G)
check("4 K3 + C12(2,3): ratio 15/8", abs(le / (24 - alpha(G)) - 15 / 8) < 1e-9, f"{le / (24 - alpha(G)):.6f}")

print("\nALL CHECKS PASSED" if OK else "\nSOME CHECKS FAILED")
