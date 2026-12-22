#!/usr/bin/env python3
"""Tiling certificates by directly congruent copies (paper #129, Proposition 4), for the module GoldbergRevisited.Direct.

Usage: python3 gen_direct_certs.py <pentahedra.json>

* 5-I, 5-VIII-1, 5-VIII-0 at the representative parameters of the paper's Table 4: the pieces of one period and the
  lattice from the study data (`certificate_data`), as in gen_certs.py; every motion is chosen with determinant +1.
* The prisms with parallel ends over the equilateral column (5-XI to 5-XIV): in the rational frame in which the
  equilateral triangle O1 O2 O3 is the triangle (0, 0), (1, 0), (0, 1), the prism with heights u, u + T and its
  half-turn (x, y, z) -> (1 - x, 1 - y, z) about the vertical line through the midpoint of the edge (1, 0) (0, 1),
  with the lattice (1, 0, 0), (0, 1, 0), (0, 0, T). The half-turn has the linear part diag(-1, -1, 1), which commutes
  with the frame map (x, y, z) -> (x + y/2, (sqrt 3/2) y, z).

The script runs the same Boolean checks as `Cert.check` (gen_certs.Cert.check) and also checks that every motion has
determinant +1 (`Cert.properOK`), then prints the Lean definitions.
"""
import itertools
import json
import os
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_certs as G  # noqa: E402


def det(A):
    return G.det3(tuple(A[0]), tuple(A[1]), tuple(A[2]))


def motion_to_direct(src, dst):
    """an orthogonal affine map of determinant +1 sending the list src onto the set dst, or None"""
    m = len(src)
    for quad in itertools.combinations(range(m), 4):
        a = src[quad[0]]
        if G.det3(G.sub(src[quad[1]], a), G.sub(src[quad[2]], a), G.sub(src[quad[3]], a)) != 0:
            break
    S = [G.sub(src[q], src[quad[0]]) for q in quad[1:]]
    Sd = G.det3(*S)
    c = [G.cross(S[1], S[2]), G.cross(S[2], S[0]), G.cross(S[0], S[1])]
    Sinv = [[c[i][j] / Fr(Sd) for j in range(3)] for i in range(3)]
    dset = set(dst)
    for img in itertools.permutations(range(len(dst)), 4):
        b = dst[img[0]]
        T = [G.sub(dst[q], b) for q in img[1:]]
        Tm = [[T[k][i] for k in range(3)] for i in range(3)]
        A = [[sum(Tm[i][k] * Sinv[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
        if not all(sum(A[r][i] * A[r][j] for r in range(3)) == (1 if i == j else 0) for i in range(3) for j in range(3)):
            continue
        if det(A) != 1:
            continue
        t = G.sub(b, G.mv(A, a))
        imgs = [G.add(G.mv(A, p), t) for p in src]
        if set(imgs) == dset and len(set(imgs)) == len(src):
            return A, t
    return None


REPS = {
    '5-I': [(0, 0, 0), (4, 0, 0), (1, 3, 0), (1, 1, 3), (5, 1, 3), (2, 4, 3)],
    '5-VIII-1': [(0, 0, 0), (0, 1, 0), ('1/2', 0, 1), ('7/4', 0, 0), ('9/4', 1, 0), ('7/4', 0, 1)],
    '5-VIII-0': [(0, 0, 0), (0, 1, 0), ('1/2', 0, 1), ('1/2', 0, 0), (1, 1, 0)],
}


def data_cert(data, entry):
    G.REPS[entry] = REPS[entry]
    saved = G.motion_to
    G.motion_to = motion_to_direct
    try:
        corners, mots, basis = G.from_json(data, entry)
    finally:
        G.motion_to = saved
    return G.build(corners, mots, basis)


def hex_cert(u, T, reach=1):
    u = [Fr(x) for x in u]
    T = Fr(T)
    corners = [(0, 0, u[0]), (1, 0, u[1]), (0, 1, u[2]), (0, 0, u[0] + T), (1, 0, u[1] + T), (0, 1, u[2] + T)]
    corners = [tuple(Fr(x) for x in v) for v in corners]
    I = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    H = [[-1, 0, 0], [0, -1, 0], [0, 0, 1]]
    mots = [(I, (0, 0, 0)), (H, (1, 1, 0))]
    basis = [(1, 0, 0), (0, 1, 0), (0, 0, T)]
    return G.build(corners, mots, basis, reach=reach, tets=[(0, 1, 2, 3), (1, 2, 3, 4), (2, 3, 4, 5)])


if __name__ == '__main__':
    data = json.load(open(sys.argv[1]))
    out = []
    for entry, name in [('5-I', 'd5i'), ('5-VIII-1', 'd5viii1'), ('5-VIII-0', 'd5viii0')]:
        c = data_cert(data, entry)
        r = c.check()
        dets = [det(A) for A, t in c.mots]
        print(f"-- {entry}: m = {c.m}, normals = {len(c.normals)}, check = {r['all']}, dets = {dets}, ops = {r['sep_ops']}")
        out.append(G.lean(name, c))
    for (u, T, name) in [(('0', '1/2', '1'), '9/2', 'hexA'), (('0', '1/2', '1'), '3/2', 'hexB'),
                         (('0', '1/2', '3/2'), '11/2', 'hexC'), (('0', '1/2', '3/2'), '9/2', 'hexD')]:
        for reach in (1, 2, 3):
            c = hex_cert(u, T, reach)
            r = c.check()
            if r['all']:
                break
        print(f"-- prism {u} + {T}: reach = {c.reach}, normals = {len(c.normals)}, check = {r['all']}, ops = {r['sep_ops']}")
        out.append(G.lean(name, c))
    # negative controls: (1) the 5-I representative and its point reflection fill the parallelepiped spanned by
    # (4, 0, 0), (1, 3, 0), (1, 1, 3): a valid tiling certificate whose second motion has determinant -1;
    # (2) the mirror image (x -> -x) of the 5-I representative placed by the motions of d5iCert: the check fails
    corners = [tuple(Fr(x) for x in v) for v in REPS['5-I']]
    I = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    N = [[-1, 0, 0], [0, -1, 0], [0, 0, -1]]
    cp = G.build(corners, [(I, (0, 0, 0)), (N, (6, 4, 3))], [(4, 0, 0), (1, 3, 0), (1, 1, 3)])
    r = cp.check()
    print(f"-- control point reflection: check = {r['all']}, dets = {[det(A) for A, t in cp.mots]}")
    out.append(G.lean('d5iPoint', cp))
    d5 = data_cert(data, '5-I')
    mirror = [(-v[0], v[1], v[2]) for v in corners]
    cm = G.Cert(mirror, d5.mots, d5.basis, d5.reach, d5.normals, d5.tets)
    r = cm.check()
    print(f"-- control mirror piece: check = {r['all']}, sep = {r['sep']}, vol = {r['vol']}")
    print("\n".join(out))
