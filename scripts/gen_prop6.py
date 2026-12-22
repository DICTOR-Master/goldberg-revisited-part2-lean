#!/usr/bin/env python3
"""Data for the Proposition 6 modules of paper #134 (direct copies, chirality, Goldberg's edge counts).

Usage: python3 scripts/gen_prop6.py <hexahedra.json> <out-dir> [<Statement.lean>]

Writes three Lean data blocks to <out-dir>:

* `direct_certs.lean`: tiling certificates (GoldbergRevisited.Cert) for the representatives of the paper's Table 4 of
  the chiral entries 6-I, 6-III-1, 6-III-0, 6-IV-1, 6-IV-0, 6-X, 6-XVIII, 6-XIX, from the pieces and the lattice of
  the study's `certificate_data`, with every motion of determinant +1 (checked here; `Cert.properOK` in Lean). The
  corners are those of the Lean definitions at the representative, in the order of the definitions.
* `chiral.lean`: the search data of `Chiral` (constant polynomial corners `cp…`, extremality witnesses `w…`) for the
  ten chiral entries at the representatives (6-XV in the rational frame of `hexL`, Gram form gH).
* `faces.lean`: for each entry at its representative, the corners as rational points and, for every set of corner
  indices (an indicator list, in the order of `allBools`), a face certificate: `yes ν` (a linear functional and its largest value,
  taken exactly on the set) or `no λ` (weights, nonnegative off the set and positive somewhere off it, with sum 0 and
  weighted sum of the corners 0, so that no functional is largest exactly on the set); the empty and the full set get
  `skip`. Also the two point sets of Goldberg's text (1977 §4, §6) that the paper corrects.

The same Boolean checks as the Lean modules are run here in exact rational arithmetic.
"""
import itertools
import json
import os
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_certs as G  # noqa: E402
from hexa_certs import reduce_basis  # noqa: E402

H = F(1, 2)


def P3(*xs):
    return tuple(F(x) for x in xs)


# ---------------------------------------------------------------- corners of the Lean definitions at the representatives

def c6I(b1, c1, c2, d1, d2, e1, e2, e3):
    return [P3(0, 0, 0), P3(b1, 0, 0), P3(c1, c2, 0), P3(d1, d2, 0), P3(e1, e2, e3), P3(b1 + e1, e2, e3),
            P3(c1 + e1, c2 + e2, e3), P3(d1 + e1, d2 + e2, e3)]


def c6II0(p, q, s):
    return [P3(-p, 0, -(s * p)), P3(0, q, 0), P3(p, 0, s * p), P3(0, -q, 0), P3(-p, 0, 3 * s * p),
            P3(0, q, 2 * s * p), P3(0, -q, 2 * s * p)]


def c6II1(p, q, s, h):
    return [P3(-p, 0, -(s * p)), P3(0, q, 0), P3(p, 0, s * p), P3(0, -q, 0), P3(-p, 0, h + s * p), P3(0, q, h),
            P3(p, 0, h - s * p), P3(0, -q, h)]


def c6III1(X, x0, Hh, m, k):
    return [P3(k * m, m, 0), P3(-(k * m), -m, 0), P3(-(k * m), -m, Hh), P3(k * m, m, Hh), P3(x0, m, 0),
            P3(x0, -m, 0), P3(X, -m, Hh), P3(X, m, Hh)]


def c6III0(X, x0, Hh, m):
    return [P3(x0, m, 0), P3(-x0, -m, 0), P3(-x0, -m, Hh), P3(x0, m, Hh), P3(x0, -m, 0), P3(X, -m, Hh), P3(X, m, Hh)]


def c6IV1(a, b, t):
    return [P3(1, 1, a + b), P3(-1, 1, -a + b), P3(-1, -1, -a - b), P3(1, -1, a - b), P3(1, 1, a - b + t),
            P3(-1, 1, a + b + t), P3(-1, -1, -a + b + t), P3(1, -1, -a - b + t)]


def c6IV0(a, b):
    return [P3(1, 1, a + b), P3(-1, 1, -a + b), P3(-1, -1, -a - b), P3(1, -1, a - b), P3(1, 1, 3 * a - b),
            P3(-1, 1, 3 * a + b), P3(-1, -1, a + b)]


def c6V1(a, b, t):
    return [P3(1, 1, a + b), P3(-1, 1, -a + b), P3(-1, -1, -a - b), P3(1, -1, a - b), P3(1, 1, -a - b + 2 * t),
            P3(-1, 1, a - b + 2 * t), P3(-1, -1, a + b + 2 * t), P3(1, -1, -a + b + 2 * t)]


def c6V0(a, b):
    return [P3(1, 1, a + b), P3(-1, 1, -a + b), P3(-1, -1, -a - b), P3(1, -1, a - b), P3(-1, 1, 3 * a + b),
            P3(-1, -1, 3 * a + 3 * b), P3(1, -1, a + 3 * b)]


def c6XVIII(w, b, c, L, dx):
    return [P3(w, 0, 0), P3(dx + w, 0, L), P3(-w, 0, 0), P3(w, b, 0), P3(dx + w, b, L), P3(-w, b, 0),
            P3(0, b + c, 0), P3(dx / 2, b + c, L / 2)]


c6VI = [P3(1, 1, 1), P3(-1, 1, 1), P3(1, -1, 1), P3(1, 1, -1), P3(0, 0, 0)]


def c6VII(r, s):
    return [P3(0, 0, 0), P3(s, r, s), P3(r, s, s), P3(r + s / 2, r / 2 + s, 3 * s / 2), P3(r / 2 + s, r + s / 2, 3 * s / 2),
            P3(r + s / 2, r / 4 + 5 * s / 4, r / 4 + 5 * s / 4), P3(r / 4 + 5 * s / 4, r + s / 2, r / 4 + 5 * s / 4),
            P3(r / 2 + s, r / 2 + s, r / 2 + s)]


def c6X(r, s, a):
    return [P3(0, 0, 0), P3(s, r, s), P3(r + s, r + s, 2 * s),
            P3((a * r + 2 * a * s + 2 * r + s) / (a + 2), (2 * a * r + a * s + r + 2 * s) / (a + 2), 3 * s * (a + 1) / (a + 2)),
            P3(r + 2 * s, r + 2 * s, r + 2 * s),
            P3(3 * s * (a + 1) / (a + 2), (a * r + 2 * a * s + 2 * r + s) / (a + 2), (2 * a * r + a * s + r + 2 * s) / (a + 2))]


def c6VIII(r, s, a):
    u = (a * r / 2 + a * s + r + s / 2) / (a + 1)
    v = (a * r + a * s / 2 + r / 2 + s) / (a + 1)
    return [P3(0, 0, 0), P3(s, r, s), P3(r / 2 + s, r + s / 2, 3 * s / 2), P3(u, v, 3 * s / 2),
            P3(3 * s / 2, r + s / 2, r / 2 + s), P3(3 * s / 2, u, v), P3(r / 2 + s, r / 2 + s, r / 2 + s)]


c6IX = [P3(1, 1, 1), P3(1, 1, -1), P3(1, 0, 0), P3(0, 1, 0), P3(0, 0, 0)]


def c6XI(m):
    return [P3(1, 1, 0), P3(1, m, 0), P3(0, 0, 1), P3(0, 0, -1), P3(-m, 1, 0)]


c6XII = [P3(0, 0, 0), P3(0, 1, 2), P3(0, 0, 2), P3(1, 1, 1), P3(-1, 1, 1), P3(H, H, 2), P3(-H, H, 2), P3(0, F(3, 2), F(3, 2))]
c6XIII = [P3(H, F(3, 2), -H), P3(-H, F(3, 2), H), P3(1, 1, -H), P3(-H, 1, 1), P3(H, H, H), P3(1, 1, -1), P3(-1, 1, 1),
          P3(0, 0, 0)]


def c6XIV(a):
    return [P3(F(3, 2), H, -H), P3(F(3, 2), a + H, -a - H), P3(H, F(3, 2), -H), P3(-a - H, F(3, 2), a + H), P3(H, H, H),
            P3(1, 1, -1), P3(0, 0, 0)]


def c6XV(a, h, z):
    """in the frame (u, v, z) of hexL: the Lean corner (u + v/2, (√3/2) v, z)"""
    X = (3 * a + h) / (2 * z - a - h)
    p = (2 * a - z) / (4 * a + h - 2 * z)
    q = (2 * a + h - z) / (4 * a + h - 2 * z)
    return [P3(0, 0, 0), P3(0, 0, (3 * a + h) / 2), P3(0, 1, 2 * a), P3(0, 1, 2 * a + h), P3(0, X, X * (2 * z - 2 * a - h)),
            P3(X, 0, a * X), P3(p, q, a * (6 * a + 2 * h - 3 * z) / (4 * a + h - 2 * z)),
            P3(q, p, (a * (3 * a + h - z) + (a + h) * (3 * a + h - 2 * z)) / (4 * a + h - 2 * z))]


c6XVI = [P3(-1, 0, 0), P3(1, 0, 0), P3(0, 1, 1), P3(0, 0, H), P3(0, H, 0)]


def c6XVII(t):
    return [P3(1, 0, 0), P3(0, 0, 0), P3(t / (t + 2), 0, 1 / (t + 2)), P3(0, H, 0), P3(-t / (t + 2), 1 / (t + 2), 0),
            P3(0, 1, 1)]


def c6XIX(w, c, L, dx, e):
    return [P3(w, 0, 0), P3(dx + w, 0, L), P3(-e, 0, 0), P3(dx + e, 0, L), P3(0, c, 0), P3(dx / 2, c, L / 2),
            P3(dx + e, c * (w - e) / w, L), P3(-e, c * (w - e) / w, 0)]


c6XX = [P3(-1, 0, 0), P3(1, 0, 0), P3(0, 0, 1), P3(0, 1, 1), P3(0, H, 0)]


def c6XX0(lam):
    return [P3(-1, 0, 0), P3(1, 0, 0), P3(0, 0, 1), P3(0, lam, 1), P3(0, lam / 2, 0)]


def c6XXI(lam):
    return [P3(0, 0, 0), P3(2 * lam / 3 + F(4, 3), 2 * lam / 3 - F(2, 3), 2 * lam / 3 - F(2, 3)),
            P3(4 * lam / 3 + F(2, 3), 4 * lam / 3 + F(2, 3), 4 * lam / 3 - F(4, 3)),
            P3(2 * lam / 3 - F(2, 3), 2 * lam / 3 + F(4, 3), 2 * lam / 3 - F(2, 3)), P3(lam, lam, lam),
            P3(4 * lam / 3 + F(2, 3), 4 * lam / 3 - F(1, 3), 4 * lam / 3 - F(1, 3)),
            P3(5 * lam / 3 + F(1, 3), 5 * lam / 3 + F(1, 3), 5 * lam / 3 - F(2, 3)),
            P3(4 * lam / 3 - F(1, 3), 4 * lam / 3 + F(2, 3), 4 * lam / 3 - F(1, 3))]


Fr = F
REP = {  # entry: (Lean name, corners at the representative, hex frame)
    '6-I': ('6I', c6I(4, 5, 3, 1, 2, 1, 1, 3), False),
    '6-II-1': ('6II1', c6II1(2, 1, Fr(1, 4), 3), False),
    '6-II-0': ('6II0', c6II0(2, 1, Fr(1, 4)), False),
    '6-III-1': ('6III1', c6III1(3, 2, 2, 2, H), False),
    '6-III-0': ('6III0', c6III0(3, 2, 2, 2), False),
    '6-IV-1': ('6IV1', c6IV1(H, Fr(1, 4), 2), False),
    '6-IV-0': ('6IV0', c6IV0(H, Fr(1, 4)), False),
    '6-V-1': ('6V1', c6V1(H, Fr(1, 4), 2), False),
    '6-V-0': ('6V0', c6V0(H, Fr(1, 4)), False),
    '6-VI': ('6VI', c6VI, False),
    '6-VII': ('6VII', c6VII(3, 1), False),
    '6-VIII': ('6VIII', c6VIII(3, 1, 1), False),
    '6-IX': ('6IX', c6IX, False),
    '6-X': ('6X', c6X(2, 0, Fr(1, 3)), False),
    '6-XI': ('6XI', c6XI(Fr(1, 3)), False),
    '6-XII': ('6XII', c6XII, False),
    '6-XIII': ('6XIII', c6XIII, False),
    '6-XIV': ('6XIV', c6XIV(-H), False),
    '6-XV': ('6XV', c6XV(H, 1, 3), True),
    '6-XVI': ('6XVI', c6XVI, False),
    '6-XVII': ('6XVII', c6XVII(Fr(1)), False),
    '6-XVIII': ('6XVIII', c6XVIII(1, 1, 1, 3, 0), False),
    '6-XIX': ('6XIX', c6XIX(1, 2, 2, 0, H), False),
    '6-XX': ('6XX', c6XX, False),
    '6-XX-0': ('6XX0', c6XX0(2), False),
    '6-XXI': ('6XXI', c6XXI(1), False),
}
# Goldberg's text, 1977 §4 (face diagonals) and §6 (centre, vertex, face centres of the truncated octahedron of 6-XII)
# exact only: every corner coordinate is a Fraction (an int argument divided would give a float)
for _e, (_n, _P, _h) in REP.items():
    assert all(isinstance(x, (F, int)) for p in _P for x in p), _e
EXTRA = {
    # §4: the vertex (1,1,1) of the cube [-1,1]^3 and the three ends of its face diagonals (the centre, the fifth
    # point of the text, is their mean, so it is not a corner)
    'diag4': [P3(1, 1, 1), P3(-1, -1, 1), P3(-1, 1, -1), P3(1, -1, -1)],
    # §3: goldberg6IIIWide at X, x0, H, m = 3, 2, 2, 2 with k = X/m = 3/2 (corner 6 equals corner 2, left out) and k = 3
    'iiiA': [P3(2, -2, 0), P3(-2, -2, 0), P3(-3, -2, 2), P3(3, -2, 2), P3(2, Fr(4, 3), 0), P3(-2, Fr(-4, 3), 0),
             P3(3, 2, 2)],
    'iiiB': [P3(2, -2, 0), P3(-2, -2, 0), P3(-3, -2, 2), P3(3, -2, 2), P3(2, Fr(2, 3), 0), P3(-2, Fr(-2, 3), 0),
             P3(-3, -1, 2), P3(3, 1, 2)],
    'to6': [P3(0, 0, 0), P3(0, 1, 2), P3(0, 0, 2), P3(1, 1, 1), P3(-1, 1, 1)],
}
gE = [[F(1), F(0), F(0)], [F(0), F(1), F(0)], [F(0), F(0), F(1)]]
gH = [[F(1), H, F(0)], [H, F(1), F(0)], [F(0), F(0), F(1)]]


def sub(a, b): return tuple(x - y for x, y in zip(a, b))
def dot(a, b): return sum(x * y for x, y in zip(a, b))
def cross(a, b): return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])
def det3(a, b, c): return dot(a, cross(b, c))


def q(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator} / {x.denominator}"


def vec(v): return "![" + ", ".join(q(x) for x in v) + "]"


# ---------------------------------------------------------------- faces

def facets(P):
    """facets of conv P (P in general 3D position): list of (outward normal, frozenset of indices)"""
    n = len(P)
    out = []
    seen = set()
    for i, j, k in itertools.combinations(range(n), 3):
        nm = cross(sub(P[j], P[i]), sub(P[k], P[i]))
        if nm == (0, 0, 0):
            continue
        vals = [dot(nm, sub(P[l], P[i])) for l in range(n)]
        if all(v <= 0 for v in vals) or all(v >= 0 for v in vals):
            if all(v >= 0 for v in vals):
                nm = tuple(-x for x in nm)
            S = frozenset(l for l in range(n) if dot(nm, sub(P[l], P[i])) == 0)
            if S not in seen:
                seen.add(S)
                out.append((nm, S))
    return out


def solve(A, b):
    """one exact solution of A x = b (A: list of rows), or None"""
    m, n = len(A), len(A[0])
    M = [list(A[r]) + [b[r]] for r in range(m)]
    piv = []
    r = 0
    for c in range(n):
        p = next((i for i in range(r, m) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        M[r] = [x / M[r][c] for x in M[r]]
        for i in range(m):
            if i != r and M[i][c] != 0:
                M[i] = [x - M[i][c] * y for x, y in zip(M[i], M[r])]
        piv.append(c)
        r += 1
        if r == m:
            break
    for i in range(r, m):
        if M[i][n] != 0:
            return None
    x = [F(0)] * n
    for i, c in enumerate(piv):
        x[c] = M[i][n]
    return x


def no_cert(P, S):
    """weights lam: lam_i >= 0 off S, positive somewhere off S, sum 0, sum lam_i P_i = 0"""
    n = len(P)
    out = [i for i in range(n) if i not in S]
    ins = sorted(S)
    for size in range(1, 5):
        for T in itertools.combinations(out, size):
            for sizeB in range(1, min(4, len(ins)) + 1):
                for B in itertools.combinations(ins, sizeB):
                    cols = list(T) + list(B)
                    # sum_T l_k P_k - sum_B m_i P_i = 0, sum_T l = 1, sum_B m = 1
                    A = [[P[c][r] if c in T else -P[c][r] for c in cols] for r in range(3)]
                    A.append([F(1) if c in T else F(0) for c in cols])
                    A.append([F(0) if c in T else F(1) for c in cols])
                    x = solve(A, [F(0)] * 3 + [F(1), F(1)])
                    if x is None or any(x[i] < 0 for i in range(len(T))):
                        continue
                    lam = [F(0)] * n
                    for c, v in zip(cols, x):
                        lam[c] = v if c in T else -v
                    return lam
    return None


def bools(n):
    """the order of `allBools n` in Lean: allBools (n+1) = (allBools n).flatMap (fun l => [false :: l, true :: l])"""
    L = [[]]
    for _ in range(n):
        L = [b + l for l in L for b in ([False], [True])]
    return L


def face_data(P):
    n = len(P)
    F_ = facets(P)
    certs = []
    count = {}
    for key in bools(n):
        S = frozenset(i for i in range(n) if key[i])
        if len(S) == 0 or len(S) == n:
            certs.append(('skip',))
            continue
        cont = [(nm, T) for nm, T in F_ if S <= T]
        inter = frozenset(range(n))
        for nm, T in cont:
            inter &= T
        if cont and inter == S:
            nu = (sum(nm[0] for nm, _ in cont), sum(nm[1] for nm, _ in cont), sum(nm[2] for nm, _ in cont))
            i0 = min(S)
            c = dot(nu, P[i0])
            assert all((dot(nu, P[i]) == c) if i in S else (dot(nu, P[i]) < c) for i in range(n))
            certs.append(('yes', nu, c))
            count[len(S)] = count.get(len(S), 0) + 1
        else:
            lam = no_cert(P, S)
            assert lam is not None, (P, S)
            assert sum(lam) == 0 and all(sum(lam[i] * P[i][r] for i in range(n)) == 0 for r in range(3))
            assert all(lam[i] >= 0 for i in range(n) if i not in S) and any(lam[i] > 0 for i in range(n) if i not in S)
            certs.append(('no', lam))
    return certs, count


def lean_certs(certs, n):
    out = []
    for c in certs:
        if c[0] == 'skip':
            out.append(".skip")
        elif c[0] == 'yes':
            out.append(".yes " + vec(c[1]) + " (" + q(c[2]) + ")")
        else:
            out.append(".no ![" + ", ".join(q(x) for x in c[1]) + "]")
    return "[" + ",\n    ".join(out) + "]"


# ---------------------------------------------------------------- chirality search (as gen_chiral.py of Part I)

def chiral_check(Gm, P):
    n = len(P)
    def d(i, j):
        v = sub(P[i], P[j])
        return sum(Gm[a][b] * v[a] * v[b] for a in range(3) for b in range(3))
    def o(a, b, c, e): return det3(sub(P[b], P[a]), sub(P[c], P[a]), sub(P[e], P[a]))
    if o(0, 1, 2, 3) == 0:
        return False
    def rec(pref):
        k = len(pref)
        if k == 4 and o(*pref) + o(0, 1, 2, 3) != 0:
            return True
        if k == n:
            return False
        for x in range(n):
            if all(d(pref[i], x) == d(i, k) for i in range(k)):
                if not rec(pref + [x]):
                    return False
        return True
    return rec([])


def findw(P):
    n = len(P)
    W = []
    cands = sorted(itertools.product(range(-6, 7), repeat=3), key=lambda w: (sum(abs(x) for x in w), w))
    for i in range(n):
        for w in cands:
            if all(dot(w, P[i]) > dot(w, P[j]) for j in range(n) if j != i):
                W.append(w)
                break
        else:
            raise SystemExit(f'no witness for corner {i}')
    return W


def lpv(v): return "![" + ", ".join("[" + q(c) + "]" for c in v) + "]"


# ---------------------------------------------------------------- direct certificates

def motion_to_direct(src, dst):
    m = len(src)
    for quad in itertools.combinations(range(m), 4):
        a = src[quad[0]]
        if det3(sub(src[quad[1]], a), sub(src[quad[2]], a), sub(src[quad[3]], a)) != 0:
            break
    S = [sub(src[qq], src[quad[0]]) for qq in quad[1:]]
    Sd = det3(*S)
    c = [cross(S[1], S[2]), cross(S[2], S[0]), cross(S[0], S[1])]
    Sinv = [[c[i][j] / F(Sd) for j in range(3)] for i in range(3)]
    dset = set(dst)
    for img in itertools.permutations(range(len(dst)), 4):
        b = dst[img[0]]
        T = [sub(dst[qq], b) for qq in img[1:]]
        Tm = [[T[k][i] for k in range(3)] for i in range(3)]
        A = [[sum(Tm[i][k] * Sinv[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
        if not all(sum(A[r][i] * A[r][j] for r in range(3)) == (1 if i == j else 0) for i in range(3) for j in range(3)):
            continue
        if det3(tuple(A[0]), tuple(A[1]), tuple(A[2])) != 1:
            continue
        t = sub(b, tuple(sum(A[i][j] * src[quad[0]][j] for j in range(3)) for i in range(3)))
        imgs = {tuple(sum(A[i][j] * v[j] for j in range(3)) + t[i] for i in range(3)) for v in src}
        if imgs == dset:
            return (A, t)
    return None


# ---------------------------------------------------------------- the corners of the definitions, as Lean functions

def corner_functions(statement):
    """`c6… : Fin n → Space` with the corners of each `goldberg6…` definition of Statement.lean, in their order, and
    the hull lemma `g6…_hull` (`rw [range_n]; rfl`)"""
    import re
    src = open(statement).read()
    out = []
    for name in [REP[e][0] for e in REP]:
        m = re.search(r'^def goldberg' + name + r' (?:\(([^)]*) : ℝ\) )?: Set Space :=\n  convexHull ℝ \{(.*?)\}\n',
                      src, re.S | re.M)
        assert m, name
        args = m.group(1) or ''
        body = ' '.join(m.group(2).split())
        items = ['!₂[' + x.strip().rstrip(',').strip() for x in body.split('!₂[') if x.strip()]
        n = len(items)
        sig = f" ({args} : ℝ)" if args else ''
        call = f" {args}" if args else ''
        words = {5: 'five', 6: 'six', 7: 'seven', 8: 'eight'}
        out.append(f"/-- the corners of `goldberg{name}`, in the order of the definition -/\n"
                   f"noncomputable def c{name}{sig} : Fin {n} → Space :=\n  ![" + ",\n    ".join(items) + "]\n")
        out.append(f"theorem g{name}_hull{sig} : goldberg{name}{call} = convexHull ℝ (range (c{name}{call})) := by\n"
                   f"  rw [range_{words[n]}]; rfl\n")
    return "\n".join(out)


def main():
    data = json.load(open(sys.argv[1]))
    outd = sys.argv[2]
    os.makedirs(outd, exist_ok=True)
    # direct certificates
    L = []
    for entry in ['6-I', '6-III-1', '6-III-0', '6-IV-1', '6-IV-0', '6-X', '6-XVIII', '6-XIX']:
        name, corners, hexf = REP[entry]
        cd = data[entry]['certificate_data']
        js = [G.F3(v) for v in data[entry]['coordinates']]
        assert set(js) == set(corners), entry
        pieces = [[G.F3(v) for v in p] for p in cd['pieces']]
        basis = [G.F3(v) for v in cd['lattice']]
        if G.det3(*basis) < 0:
            basis = [basis[1], basis[0], basis[2]]
        sp, basis, pieces = reduce_basis(pieces, basis)
        mots = []
        for p in pieces:
            pd = []
            for v in p:
                if v not in pd:
                    pd.append(v)
            mt = motion_to_direct(corners, pd)
            if mt is None:
                raise SystemExit(f'{entry}: no proper orthogonal map onto a piece')
            mots.append(mt)
        c = G.build(corners, mots, basis)
        r = c.check()
        assert r['all'], entry
        print(f"-- {entry}: m = {c.m}, normals = {len(c.normals)}, tets = {len(c.tets)}, sep_ops = {r['sep_ops']}, "
              f"vol {r['volQ']} = delta {r['delta']}, proper", file=sys.stderr)
        L.append(G.lean('d' + name, c))
    open(os.path.join(outd, 'direct_certs.lean'), 'w').write("\n".join(L))
    # chirality
    L = []
    for entry in ['6-I', '6-III-1', '6-III-0', '6-IV-1', '6-IV-0', '6-X', '6-XV', '6-XVII', '6-XVIII', '6-XIX']:
        name, P0, hexf = REP[entry]
        # the search orients by corners 0, 1, 2, 3: put a non-coplanar quadruple first (`perm…` in Lean)
        quad = next(qd for qd in itertools.combinations(range(len(P0)), 4)
                    if det3(sub(P0[qd[1]], P0[qd[0]]), sub(P0[qd[2]], P0[qd[0]]), sub(P0[qd[3]], P0[qd[0]])) != 0)
        perm = list(quad) + [i for i in range(len(P0)) if i not in quad]
        P = [P0[i] for i in perm]
        ok = chiral_check(gH if hexf else gE, P)
        assert ok, entry
        W = findw(P)
        n = len(P)
        L.append(f"/-- the order of the corners in the search -/\ndef perm{name} : Fin {n} → Fin {n} := ![" +
                 ", ".join(str(i) for i in perm) + "]\n")
        L.append(f"/-- corners of {entry} at the representative -/\ndef cp{name} : Fin {n} → PV :=\n  ![" +
                 ",\n    ".join(lpv(v) for v in P) + "]\n")
        L.append(f"/-- extremality witnesses of {entry} -/\ndef w{name} : Fin {n} → PV :=\n  ![" +
                 ",\n    ".join(lpv(w) for w in W) + "]\n")
        print(f"-- chiral {entry}: search passed, n = {n}", file=sys.stderr)
    # achiral pieces: the search must fail (a control)
    for entry in ['6-II-1', '6-VI', '6-XIV']:
        name, P, hexf = REP[entry]
        assert not chiral_check(gE, P), entry
    open(os.path.join(outd, 'chiral.lean'), 'w').write("\n".join(L))
    # faces
    L = []
    allp = [(e, REP[e][0], REP[e][1]) for e in REP] + [(k, k, v) for k, v in EXTRA.items()]
    for entry, name, P in allp:
        certs, count = face_data(P)
        n = len(P)
        E = count.get(2, 0)
        nF = sum(v for k, v in count.items() if k >= 3)
        print(f"-- faces {entry}: V {count.get(1, 0)} of {n}, E {E}, F {nF}, by size {sorted(count.items())}",
              file=sys.stderr)
        L.append(f"/-- the corners of {entry} at the representative (rational{', frame of hexL' if entry == '6-XV' else ''}) -/\n"
                 f"def q{name} : Fin {n} → Q3 :=\n  ![" + ", ".join(vec(v) for v in P) + "]\n")
        L.append(f"/-- face certificates of {entry} -/\ndef f{name} : List (FCert {n}) :=\n  {lean_certs(certs, n)}\n")
    open(os.path.join(outd, 'faces.lean'), 'w').write("\n".join(L))
    if len(sys.argv) > 3:
        open(os.path.join(outd, 'corners.lean'), 'w').write(corner_functions(sys.argv[3]))


if __name__ == '__main__':
    main()
