#!/usr/bin/env python3
"""Independent exact checker for the certificates of /home/claude/elem/PROOF.md (section 8).
Written from the text of PROOF.md only.  Exact arithmetic: Fractions and Python integers.
usage: refchk.py NAME [NAME ...]      (NAME without .txt/.tree)
       refchk.py --selftest NAME      (compare the Bernstein form with a direct evaluation of E')
"""
import sys, random
from fractions import Fraction as Fr
from math import comb, floor, gcd
import numpy as np

A_ = Fr(4, 5)
DEG = (5, 3, 3, 3)
ZU = 64
YU = 4096


class Reject(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise Reject(msg)


# ---------------------------------------------------------------- polynomials in (c, mu, mv, t)
class P:
    __slots__ = ("d",)

    def __init__(self, d=None):
        self.d = d or {}

    @staticmethod
    def const(x):
        x = Fr(x)
        return P({(0, 0, 0, 0): x} if x else {})

    @staticmethod
    def var(k):
        e = [0, 0, 0, 0]
        e[k] = 1
        return P({tuple(e): Fr(1)})

    def __add__(self, o):
        if not isinstance(o, P):
            o = P.const(o)
        r = dict(self.d)
        for k, v in o.d.items():
            w = r.get(k, 0) + v
            if w:
                r[k] = w
            else:
                r.pop(k, None)
        return P(r)

    __radd__ = __add__

    def __neg__(self):
        return P({k: -v for k, v in self.d.items()})

    def __sub__(self, o):
        if not isinstance(o, P):
            o = P.const(o)
        return self + (-o)

    def __rsub__(self, o):
        return (-self) + o

    def __mul__(self, o):
        if not isinstance(o, P):
            o = Fr(o)
            return P({k: v * o for k, v in self.d.items()} if o else {})
        r = {}
        for k1, v1 in self.d.items():
            for k2, v2 in o.d.items():
                k = (k1[0] + k2[0], k1[1] + k2[1], k1[2] + k2[2], k1[3] + k2[3])
                w = r.get(k, 0) + v1 * v2
                if w:
                    r[k] = w
                else:
                    r.pop(k, None)
        return P(r)

    __rmul__ = __mul__

    def ev(self, x):
        s = Fr(0)
        for k, v in self.d.items():
            s += v * x[0] ** k[0] * x[1] ** k[1] * x[2] ** k[2] * x[3] ** k[3]
        return s


C, MU, MV, T = P.var(0), P.var(1), P.var(2), P.var(3)


# ---------------------------------------------------------------- reading
def rd_txt(fn):
    tok = open(fn).read().split()
    pos = [0]

    def nx():
        need(pos[0] < len(tok), "txt: unexpected end")
        pos[0] += 1
        return tok[pos[0] - 1]

    def fr():
        s = nx()
        try:
            return Fr(s)
        except Exception:
            raise Reject("txt: bad rational " + s)

    def it():
        s = nx()
        try:
            return int(s)
        except Exception:
            raise Reject("txt: bad integer " + s)

    S = {}
    S["cl"], S["ch"], S["b"], S["Dbar"], S["s"] = fr(), fr(), fr(), fr(), fr()
    nj = it()
    need(nj >= 1, "empty J")
    J, Del = [], {}
    for _ in range(nj):
        j = it()
        J.append(j)
        Del[j] = fr()
    S["J"], S["Del"] = J, Del
    nw = it()
    need(nw >= 0, "NW")
    W = []
    for _ in range(nw):
        th = fr()
        W.append((th, [fr() for _ in J]))
    S["W"] = W
    nc = it()
    need(nc >= 1, "NC")
    cells = []
    for _ in range(nc):
        hand = it()
        j, d1, d2 = it(), it(), it()
        v = [fr() for _ in range(10)]
        cells.append(dict(hand=hand, j=j, d1=d1, d2=d2, m0=v[0], m1=v[1], k=(v[2], v[3]), l=(v[4], v[5]),
                          r=(v[6], v[7]), z=(v[8], v[9])))
    S["cells"] = cells
    need(pos[0] == len(tok), "txt: trailing tokens")
    return S


# ---------------------------------------------------------------- side conditions
def side(S):
    a = A_
    cl, ch, b, Dbar, J, Del = S["cl"], S["ch"], S["b"], S["Dbar"], S["J"], S["Del"]
    need(cl < ch, "cl < ch")
    n = floor(cl)
    need(ch <= n + 1, "integer inside the slice")
    S["n"] = n
    need(0 < b < 1, "0<b<1")
    need(all(J[i + 1] == J[i] + 1 for i in range(len(J) - 1)), "J not consecutive")
    need(J[0] >= 1, "J starts below 1")
    for j in J:
        need(0 <= Del[j] <= Dbar, "0 <= Delta_j <= Dbar")
    need(Dbar >= 0, "Dbar >= 0")
    for th, w in S["W"]:
        need(th >= 0, "th >= 0")
    # kernel
    K = {}
    for i, j in enumerate(J):
        for i2, j2 in enumerate(J):
            K[j, j2] = sum((th * w[i] * w[i2] for th, w in S["W"]), Fr(0))
    S["K"] = K
    # 3(ii): j above the list
    jt = J[-1] + 1
    need(jt >= n + 1, "list J ends below n (p of the first j above would be negative)")
    for c in (cl, ch):
        need((1 - b) * (jt - c) >= a + jt * Dbar, "3(ii) above the list fails")
    need(1 - b >= Dbar, "1-b >= Dbar")
    # below the list
    jb = J[0] - 1
    if jb >= 1:
        need(jb <= n, "list J starts above n+1")
        for c in (cl, ch):
            need(b * (c - jb) >= a + jb * Dbar, "3(ii) below the list fails")
    # range of t
    need((a + J[-1] * Dbar) ** 2 <= 8 * b * (1 - b), "range-of-t condition fails")

    def h(j, c):
        return b * (c - j) if j <= n else (1 - b) * (j - c)

    S["h"] = h
    for ce in S["cells"]:
        j, d1, d2, m0, m1 = ce["j"], ce["d1"], ce["d2"], ce["m0"], ce["m1"]
        need(ce["hand"] in (0, 1), "hand flag")
        need(j in Del, "cell with j outside J")
        need(1 <= d1 <= d2 <= j, "1 <= d1 <= d2 <= j")
        need(m0 <= m1, "m0 <= m1")
        need(m0 >= 0, "m0 >= 0")
        for m in (m0, m1):
            ka = ce["k"][0] + ce["k"][1] * m
            need(0 <= ka <= 1, "kappa in [0,1]")
            for nm in ("l", "r", "z"):
                need(ce[nm][0] + ce[nm][1] * m >= 0, nm + " >= 0")
        if j > n:
            need(ce["r"] == (0, 0), "r = 0 for j > n")
        if ce["hand"]:
            need(j <= n, "hand: j <= n")
            need((1 + Fr(1, d2)) * b >= a, "hand: (1+1/d2) b >= a")
            need(Del[j] == 0, "hand: Delta_j = 0")
            need(ce["k"] == (1, 0) and ce["l"] == (0, 0) and ce["r"] == (0, 0) and ce["z"] == (0, 0),
                 "hand: multipliers")
            need(K[j, j] == 0, "hand: K_jj = 0")
            need(m1 <= 1, "hand: m1 <= 1")
    # covering
    for j in J:
        for d in range(1, j + 1):
            top = max(a + d * Dbar - (j - d) * Del[j] - h(j, c) for c in (cl, ch))
            if top < 0:
                continue
            iv = sorted((ce["m0"], ce["m1"]) for ce in S["cells"] if ce["j"] == j and ce["d1"] <= d <= ce["d2"])
            reach = Fr(0)
            ok = False
            for lo, hi in iv:
                if lo > reach:
                    break
                reach = max(reach, hi)
            # need [0, top] covered
            if iv and iv[0][0] <= 0 and reach >= top:
                ok = True
            need(ok, "cells do not cover m-range for j=%d d=%d (need up to %s, reach %s)" % (j, d, top, reach))


# ---------------------------------------------------------------- the edge polynomial
def end_state(S, ce, mvar):
    """quantities at one end; mvar = MU or MV"""
    n, b = S["n"], S["b"]
    j = ce["j"]
    p = j - C
    if j <= n:
        ap = C - j
        mu, nu = mvar, mvar + ap
        D = nu
        hh = b * ap
    else:
        ap = j - C
        mu, nu = mvar + ap, mvar
        D = mu
        hh = (1 - b) * ap
    G = mvar + hh
    return dict(j=j, m=mvar, p=p, ap=ap, mu=mu, nu=nu, D=D, G=G,
                ka=ce["k"][0] + ce["k"][1] * mvar, la=ce["l"][0] + ce["l"][1] * mvar,
                r=ce["r"][0] + ce["r"][1] * mvar, ze=ce["z"][0] + ce["z"][1] * mvar,
                Kd=S["K"][j, j], Del=S["Del"][j])


def half(S, u, v, du):
    """e(u;v) = A + Bt/D_u + z*Z1 + z^2*Z2 ; returns (A, Bt, Z1, Z2) polynomials"""
    a, s = A_, S["s"]
    g = u["G"] + u["Del"] * (u["j"] - du)
    q = v["nu"] + v["p"] * Fr(1, du)
    A = (1 + Fr(1, du)) * g - a - (du - 1) * v["Del"]
    A = A - u["ka"] * u["m"] * Fr(1, du)
    A = A - u["la"] * q
    A = A - u["r"] * u["m"] * q
    A = A - u["ze"] * u["mu"]
    A = A - u["Kd"] * (u["mu"] * u["p"] * (u["mu"] + u["nu"]) * Fr(1, du) + u["nu"] * T * (1 - T))
    Bt = u["ka"] * T * (1 - T) + u["la"] * T * T + u["r"] * u["m"] * T * T + u["r"] * u["ap"] * (2 * s * T - s * s)
    Z1 = u["ze"] * 2 * T
    Z2 = -(u["ze"] * q)
    return A, Bt, Z1, Z2


def build(S, ci, cj, du, dv):
    """list of 11 polynomials: P0, P1(zu), P2(zu^2), P3(zv), P4(zv^2), C1, DD*C1, C2, DD*C2, Bu-Gu, Bv-Gv"""
    a, Dbar = A_, S["Dbar"]
    cu, cv = S["cells"][ci], S["cells"][cj]
    u, v = end_state(S, cu, MU), end_state(S, cv, MV)
    Au, Bu, Z1u, Z2u = half(S, u, v, du)
    Av, Bv, Z1v, Z2v = half(S, v, u, dv)
    DD = u["D"] * v["D"]
    P0 = DD * (Au + Av + 2 * S["K"][u["j"], v["j"]] * T * T * T) + v["D"] * Bu + u["D"] * Bv
    C1 = u["mu"] * v["mu"] - T * T
    C2 = u["nu"] * v["nu"] - (1 - T) * (1 - T)
    BGu = a + cu["d2"] * Dbar - (u["j"] - cu["d2"]) * u["Del"] - u["G"]
    BGv = a + cv["d2"] * Dbar - (v["j"] - cv["d2"]) * v["Del"] - v["G"]
    return [P0, DD * Z1u, DD * Z2u, DD * Z1v, DD * Z2v, C1, DD * C1, C2, DD * C2, BGu, BGv]


def bern_matrix(n, lo, hi):
    """matrix taking power coefficients in x (degree <= n) to Bernstein coefficients on [lo,hi]"""
    w = hi - lo
    # x^k = sum_i C(k,i) lo^(k-i) w^i X^i ;  X^i -> b_l = C(l,i)/C(n,i) for l >= i
    Tm = [[Fr(0)] * (n + 1) for _ in range(n + 1)]
    for k in range(n + 1):
        for i in range(k + 1):
            Tm[i][k] = comb(k, i) * lo ** (k - i) * w ** i
    Bm = [[Fr(comb(l, i), comb(n, i)) if i <= l else Fr(0) for i in range(n + 1)] for l in range(n + 1)]
    M = [[sum(Bm[l][i] * Tm[i][k] for i in range(n + 1)) for k in range(n + 1)] for l in range(n + 1)]
    return np.array(M, dtype=object)


def to_bern(pol, box):
    arr = np.empty((DEG[0] + 1, DEG[1] + 1, DEG[2] + 1, DEG[3] + 1), dtype=object)
    arr.fill(Fr(0))
    for k, v in pol.d.items():
        need(all(k[i] <= DEG[i] for i in range(4)), "degree exceeds (5,3,3,3): %s" % (k,))
        arr[k] = v
    for ax in range(4):
        M = bern_matrix(DEG[ax], box[ax][0], box[ax][1])
        arr = np.moveaxis(np.tensordot(M, arr, axes=([1], [ax])), 0, ax)
    return arr


def split_mats(n):
    L = np.zeros((n + 1, n + 1), dtype=object)
    R = np.zeros((n + 1, n + 1), dtype=object)
    for i in range(n + 1):
        for k in range(n + 1):
            L[i, k] = comb(i, k) * 2 ** (n - i) if k <= i else 0
            R[i, k] = comb(n - i, k - i) * 2 ** i if k >= i else 0
    return L, R


SPL = [split_mats(n) for n in DEG]


def halve(arr, k, which):
    """arr has a leading axis (polynomials); variable k is axis k+1.  Result is scaled by 2^DEG[k]."""
    M = SPL[k][which]
    return np.moveaxis(np.tensordot(M, arr, axes=([1], [k + 1])), 0, k + 1)


# ---------------------------------------------------------------- tree
def combos(cu, cv):
    du = [cu["d2"]] + ([cu["d1"]] if cu["d1"] != cu["d2"] else [])
    dv = [cv["d2"]] + ([cv["d1"]] if cv["d1"] != cv["d2"] else [])
    return [(x, y) for x in du for y in dv]


def root_arrays(S, i, j):
    cu, cv = S["cells"][i], S["cells"][j]
    box = [(S["cl"], S["ch"]), (cu["m0"], cu["m1"]), (cv["m0"], cv["m1"]), (Fr(-1), Fr(2))]
    out = []
    for (du, dv) in combos(cu, cv):
        pols = build(S, i, j, du, dv)
        arrs = [to_bern(p, box) for p in pols]
        den = 1
        for a_ in arrs:
            for x in a_.flat:
                dd = x.denominator
                if den % dd:
                    den = den * dd // gcd(den, dd)
        ints = np.empty((11,) + arrs[0].shape, dtype=object)
        for q, a_ in enumerate(arrs):
            for idx in np.ndindex(a_.shape):
                x = a_[idx] * den
                ints[(q,) + idx] = x.numerator
        out.append(ints)
    return out, box


def leaf_ok(arrs, zu, zv, ys):
    for q, A in enumerate(arrs):
        y1, y2, y3, y4, y5, y6 = ys[6 * q:6 * q + 6]
        F = (YU * A[0] + (ZU * zu) * A[1] + (zu * zu) * A[2] + (ZU * zv) * A[3] + (zv * zv) * A[4]
             - y1 * A[5] - y5 * A[6] - y2 * A[7] - y6 * A[8] - y3 * A[9] - y4 * A[10])
        if min(F.flat) < 0:
            return False, q
    return True, -1


def check(name, verbose=False):
    S = rd_txt(name + ".txt")
    side(S)
    cells = S["cells"]
    nc = len(cells)
    wanted = {(i, j) for i in range(nc) for j in range(i, nc) if not (cells[i]["hand"] and cells[j]["hand"])}
    seen = set()
    tok = open(name + ".tree").read().split()
    pos = 0
    nleaf = ntest = 0
    maxdepth = 0
    sys.setrecursionlimit(10000)
    while pos < len(tok):
        need(tok[pos] == "R", "tree: expected R at token %d" % pos)
        need(pos + 2 < len(tok), "tree: truncated R")
        try:
            i, j = int(tok[pos + 1]), int(tok[pos + 2])
        except ValueError:
            raise Reject("tree: bad R line")
        pos += 3
        need((i, j) in wanted, "tree: root %d %d not expected" % (i, j))
        need((i, j) not in seen, "tree: root %d %d twice" % (i, j))
        seen.add((i, j))
        arrs, box = root_arrays(S, i, j)
        ncomb = len(arrs)
        # iterative preorder
        stack = [(arrs, 0)]
        while stack:
            cur, depth = stack.pop()
            maxdepth = max(maxdepth, depth)
            need(pos < len(tok), "tree: truncated")
            if tok[pos] == "S":
                need(pos + 1 < len(tok), "tree: truncated S")
                k = tok[pos + 1]
                need(k in ("0", "1", "2", "3"), "tree: bad split variable")
                k = int(k)
                pos += 2
                lo = [halve(A, k, 0) for A in cur]
                hi = [halve(A, k, 1) for A in cur]
                stack.append((hi, depth + 1))
                stack.append((lo, depth + 1))   # popped first
            elif tok[pos] == "L":
                cnt = 2 + 6 * ncomb
                need(pos + 1 + cnt <= len(tok), "tree: truncated L")
                try:
                    vals = [int(x) for x in tok[pos + 1:pos + 1 + cnt]]
                except ValueError:
                    raise Reject("tree: non-integer in leaf")
                pos += 1 + cnt
                need(all(x >= 0 for x in vals), "tree: negative z or y")
                ok, q = leaf_ok(cur, vals[0], vals[1], vals[2:])
                need(ok, "leaf test FAILS: root %d %d, leaf #%d, combination %d" % (i, j, nleaf, q))
                nleaf += 1
                ntest += ncomb
            else:
                raise Reject("tree: bad token %r at %d" % (tok[pos], pos))
    need(seen == wanted, "tree: missing roots %s" % sorted(wanted - seen)[:5])
    return S, nleaf, ntest, maxdepth, len(wanted)


# ---------------------------------------------------------------- self-test: direct evaluation
def direct_F(S, i, j, du, dv, x, zu, zv, ys):
    """F evaluated straight from the formulas of sections 5 and 8 (no polynomial algebra)."""
    a, b, s, n, Dbar = A_, S["b"], S["s"], S["n"], S["Dbar"]
    c, m1, m2, t = x
    zuv, zvu = Fr(zu, ZU), Fr(zv, ZU)

    def st(ce, m):
        jj = ce["j"]
        p = jj - c
        if jj <= n:
            mu, nu = m, m + abs(p)
            assert p <= 0
            h = b * abs(p)
        else:
            mu, nu = m + p, m
            assert p >= 0
            h = (1 - b) * p
        return dict(j=jj, p=p, mu=mu, nu=nu, m=m, D=max(mu, nu), G=m + h, De=S["Del"][jj],
                    ka=ce["k"][0] + ce["k"][1] * m, la=ce["l"][0] + ce["l"][1] * m,
                    r=ce["r"][0] + ce["r"][1] * m, ze=ce["z"][0] + ce["z"][1] * m, d2=ce["d2"])

    u, v = st(S["cells"][i], m1), st(S["cells"][j], m2)

    def e(u, v, d, z):
        g = u["G"] + u["De"] * (u["j"] - d)
        Kuu = S["K"][u["j"], u["j"]]
        return ((1 + Fr(1, d)) * g - a - (d - 1) * v["De"]
                + u["ka"] * (t * (1 - t) / u["D"] - u["m"] / d)
                - u["la"] * (v["nu"] + v["p"] / d - t * t / u["D"])
                - u["r"] * (u["m"] * (v["nu"] + v["p"] / d) - u["m"] * t * t / u["D"] - abs(u["p"]) / u["D"] * (2 * s * t - s * s))
                - u["ze"] * (u["mu"] - 2 * z * t + z * z * (v["nu"] + v["p"] / d))
                - Kuu * (u["mu"] * u["p"] * (u["mu"] + u["nu"]) / d + u["nu"] * t * (1 - t)))

    E = e(u, v, du, zuv) + e(v, u, dv, zvu) + 2 * S["K"][u["j"], v["j"]] * t ** 3
    DD = u["D"] * v["D"]
    C1 = u["mu"] * v["mu"] - t * t
    C2 = u["nu"] * v["nu"] - (1 - t) ** 2
    Bu = a + u["d2"] * Dbar - (u["j"] - u["d2"]) * u["De"]
    Bv = a + v["d2"] * Dbar - (v["j"] - v["d2"]) * v["De"]
    y = [Fr(q, YU) for q in ys]
    return DD * E - (y[0] + y[4] * DD) * C1 - (y[1] + y[5] * DD) * C2 - y[2] * (Bu - u["G"]) - y[3] * (Bv - v["G"])


def selftest(name, reps=40, seed=1):
    rng = random.Random(seed)
    S = rd_txt(name + ".txt")
    side(S)
    nc = len(S["cells"])
    bad = 0
    for _ in range(reps):
        i = rng.randrange(nc)
        j = rng.randrange(i, nc)
        cu, cv = S["cells"][i], S["cells"][j]
        arrs, box = root_arrays(S, i, j)
        # random sub-box by a few halvings
        scale = Fr(1)
        for _h in range(rng.randrange(0, 5)):
            k = rng.randrange(4)
            w = rng.randrange(2)
            arrs = [halve(A, k, w) for A in arrs]
            lo, hi = box[k]
            mid = (lo + hi) / 2
            box[k] = (lo, mid) if w == 0 else (mid, hi)
        cb = combos(cu, cv)
        q = rng.randrange(len(cb))
        zu, zv = rng.randrange(0, 200), rng.randrange(0, 200)
        ys = [rng.randrange(0, 9000) for _ in range(6)]
        A = arrs[q]
        F = (YU * A[0] + (ZU * zu) * A[1] + (zu * zu) * A[2] + (ZU * zv) * A[3] + (zv * zv) * A[4]
             - ys[0] * A[5] - ys[4] * A[6] - ys[1] * A[7] - ys[5] * A[8] - ys[2] * A[9] - ys[3] * A[10])
        # evaluate Bernstein form at a random point of the box; compare ratios at two points with direct F
        pts, vals, dirs = [], [], []
        for _p in range(3):
            X = [Fr(rng.randrange(0, 17), 16) for _ in range(4)]
            val = Fr(0)
            for idx in np.ndindex(F.shape):
                w_ = Fr(F[idx])
                for ax in range(4):
                    nn = DEG[ax]
                    w_ *= comb(nn, idx[ax]) * X[ax] ** idx[ax] * (1 - X[ax]) ** (nn - idx[ax])
                val += w_
            x = [box[ax][0] + (box[ax][1] - box[ax][0]) * X[ax] for ax in range(4)]
            # avoid D = 0
            try:
                dv_ = direct_F(S, i, j, cb[q][0], cb[q][1], x, zu, zv, ys)
            except ZeroDivisionError:
                continue
            vals.append(val)
            dirs.append(dv_)
        # the integer arrays are the true coefficients times an unknown positive constant: compare ratios
        nz = [(v_, d_) for v_, d_ in zip(vals, dirs) if d_ != 0]
        if len(nz) >= 2:
            r0 = nz[0][0] / nz[0][1]
            if r0 <= 0 or any(v_ / d_ != r0 for v_, d_ in nz) or any((d_ == 0) != (v_ == 0) for v_, d_ in zip(vals, dirs)):
                bad += 1
                print("SELFTEST MISMATCH", i, j, cb[q], box)
    print("selftest", name, "reps", reps, "mismatches", bad)
    return bad


if __name__ == "__main__":
    args = sys.argv[1:]
    if args and args[0] == "--selftest":
        sys.exit(1 if any(selftest(nm) for nm in args[1:]) else 0)
    rc = 0
    import time
    for nm in args:
        if nm.endswith(".txt"):
            nm = nm[:-4]
        t0 = time.time()
        try:
            S, nleaf, ntest, md, nr = check(nm)
            print("%s ACCEPTED c in [%s, %s] b %s cells %d roots %d leaves %d tests %d depth %d  (%.0f s)" % (
                nm, S["cl"], S["ch"], S["b"], len(S["cells"]), nr, nleaf, ntest, md, time.time() - t0), flush=True)
        except Reject as e:
            rc = 1
            print("%s REJECTED: %s  (%.0f s)" % (nm, e, time.time() - t0), flush=True)
    sys.exit(rc)
