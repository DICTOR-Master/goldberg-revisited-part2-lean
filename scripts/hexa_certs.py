#!/usr/bin/env python3
"""Lean tiling certificates (GoldbergRevisited.Cert) for the hexahedra of the study (data/hexahedra.json).

Usage: python3 hexa_certs.py <hexahedra.json> <entry> [<entry> ...]

Each entry: the study's representative corners and the pieces + lattice of its certificate_data, optionally carried
to a base member by a rational linear map T that commutes with the linear parts of the motions (the family route:
the Lean proof carries the base member back to every member). Lattice basis reduction, motions, normals and
tetrahedra as in gen_certs.py; the Boolean checks of Cert.check are simulated exactly; the commutation checks
(diagOK, circOK, yBlockOK) are printed.
"""
import itertools, json, math, sys
from fractions import Fraction as Fr
sys.path.insert(0, __import__('os').path.dirname(__file__))
from gen_certs import sub, add, dot, cross, det3, mv, motion_to, build, lean, F3


def inv3(M):
    c = [cross(M[1], M[2]), cross(M[2], M[0]), cross(M[0], M[1])]  # rows of M -> adjugate columns
    d = det3(*M)
    return [[c[j][i] / Fr(d) for j in range(3)] for i in range(3)]


def reduce_basis(pieces, basis):
    def reduce(basis):
        c_ = [cross(basis[1], basis[2]), cross(basis[2], basis[0]), cross(basis[0], basis[1])]
        dl = det3(*basis)
        co = [[0, 0, 0] for _ in pieces]
        spread = 0
        for r in range(3):
            lo = [min(dot(c_[r], v) for v in p) / dl for p in pieces]
            hi = [max(dot(c_[r], v) for v in p) / dl for p in pieces]
            bestr = None
            for t in lo:
                sh = [math.floor(l - t) for l in lo]
                span = max(h - s_ for h, s_ in zip(hi, sh)) - min(l - s_ for l, s_ in zip(lo, sh))
                if bestr is None or span < bestr[0]:
                    bestr = (span, sh)
            spread = max(spread, bestr[0])
            for k in range(len(pieces)):
                co[k][r] = bestr[1][k]
        red = []
        for p, cc in zip(pieces, co):
            sh = tuple(sum(cc[r] * basis[r][i] for r in range(3)) for i in range(3))
            red.append([sub(v, sh) for v in p])
        return spread, red
    best = None
    for U in itertools.product((-1, 0, 1), repeat=9):
        Um = [U[0:3], U[3:6], U[6:9]]
        if det3(*Um) != 1:
            continue
        B2 = [tuple(sum(Um[i][k] * basis[k][j] for k in range(3)) for j in range(3)) for i in range(3)]
        sp, red = reduce(B2)
        if best is None or sp < best[0]:
            best = (sp, B2, red)
    return best


def diagOK(A): return all(A[i][j] == 0 for i in range(3) for j in range(3) if i != j)
def circOK(A):
    rs = [sum(A[i]) for i in range(3)]; cs = [sum(A[i][j] for i in range(3)) for j in range(3)]
    return all(x == cs[0] for x in rs + cs)
def yBlockOK(A): return A[0][1] == 0 and A[2][1] == 0 and A[1][0] == 0 and A[1][2] == 0


def main():
    data = json.load(open(sys.argv[1]))
    # base-member maps (rows = matrix acting on column vectors): carried from the study representative
    T = {
        '6-II-0': [[Fr(1, 2), 0, 0], [0, 1, 0], [0, 0, 2]],          # rep p,q,s = 2,1,1/4 -> 1,1,1 (diag(p,q,sp)^-1)
        '6-VII': inv3([[3, 1, 1], [1, 3, 1], [1, 1, 3]]),            # rep r,s = 3,1 -> 1,0
        '6-XX-0': [[1, 0, 0], [0, Fr(1, 2), 0], [0, 0, 1]],           # rep lam = 2 -> 1
    }
    for entry in sys.argv[2:]:
        e = data[entry]
        cd = e['certificate_data']
        M = T.get(entry, [[1, 0, 0], [0, 1, 0], [0, 0, 1]])
        M = [[Fr(x) for x in r] for r in M]
        tr = lambda v: mv(M, F3(v))
        corners = []
        for v in e['coordinates']:
            if tr(v) not in corners:
                corners.append(tr(v))
        pieces = [[tr(v) for v in p] for p in cd['pieces']]
        basis = [tr(v) for v in cd['lattice']]
        if det3(*basis) < 0:
            basis = [basis[1], basis[0], basis[2]]
        sp, basis, pieces = reduce_basis(pieces, basis)
        mots = []
        for p in pieces:
            pd = []
            for v in p:
                if v not in pd:
                    pd.append(v)
            mt = motion_to(corners, pd)
            if mt is None:
                raise SystemExit(f'{entry}: no orthogonal map onto a piece')
            mots.append(mt)
        c = build(corners, mots, basis)
        r = c.check()
        com = {'diag': all(diagOK(A) for A, t in mots), 'circ': all(circOK(A) for A, t in mots),
               'yblock': all(yBlockOK(A) for A, t in mots)}
        print(f"-- {entry}: spread {sp}, m = {c.m}, normals = {len(c.normals)}, tets = {len(c.tets)}, "
              f"sep_ops = {r['sep_ops']}, all = {r['all']}, vol {r['volQ']} = delta {r['delta']}, commute {com}")
        print(lean('h' + entry[2:].replace('-', '_').lower(), c))


if __name__ == '__main__':
    main()
