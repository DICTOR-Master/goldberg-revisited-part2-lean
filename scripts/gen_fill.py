#!/usr/bin/env python3
"""Fraction certificates for Goldberg's "1/n of" (paper #134, Table 4, "Region checked"), Lean module HexaFillCerts.

For each entry whose parent is a convex solid, the study's certificate gives Goldberg's n copies of the piece (the
first n pieces of the entry's certificate in hexahedra.json). Here each copy is a rational orthogonal motion of the
corners of the piece in the Lean statement (`q6…` of HexaFaceData), the parent is the hull of the copies, given by
its corners, its mean and its faces (normal, level, cyclic corners, the face across each edge with its factor), with
separating normals and a tetrahedral split of the piece. The checks below repeat those of `FracCert.check` in Lean.

Usage: gen_fill.py hexahedra.json HexaFaceData.lean OUTDIR. Writes OUTDIR/HexaFillCerts.body.lean and
OUTDIR/parents.lean.txt (the parents list for Statement and Challenge). Prints FINAL ok when every certificate passes.
"""
import sys, os, re, json, itertools, math
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import gen_certs as G

# entry: (Lean piece term, parent name in the docstring)
ENTRIES = [
    ('6-II-1', 'goldberg6II1 2 1 (1 / 4) 3', 'the rhombic prism with parallel ends (a parallelepiped)'),
    ('6-II-0', 'goldberg6II0 2 1 (1 / 4)', 'the rhombic prism with parallel ends (a parallelepiped)'),
    ('6-III-1', 'goldberg6III1 3 2 2 2 (1 / 2)', 'the isosceles trapezoidal prism'),
    ('6-III-0', 'goldberg6III0 3 2 2 2', 'the isosceles trapezoidal prism'),
    ('6-IV-1', 'goldberg6IV1 (1 / 2) (1 / 4) 2', 'the square prism segment between a cut and its image four twists on'),
    ('6-IV-0', 'goldberg6IV0 (1 / 2) (1 / 4)', 'the square prism segment between a cut and its image four twists on'),
    ('6-V-1', 'goldberg6V1 (1 / 2) (1 / 4) 2', 'the square prism segment between a cut and its image two twists on'),
    ('6-V-0', 'goldberg6V0 (1 / 2) (1 / 4)', 'the square prism segment between a cut and its image two twists on'),
    ('6-VI', 'goldberg6VI', 'the cube'),
    ('6-VII', 'goldberg6VII 3 1', 'the rhombohedron'),
    ('6-VIII', 'goldberg6VIII 3 1 1', 'the rhombohedron'),
    ('6-IX', 'goldberg6IX', 'the cube'),
    ('6-X', 'goldberg6X 2 0 (1 / 3)', 'the cube'),
    ('6-XI', 'goldberg6XI (1 / 3)', 'the double pyramid of two cube pyramids (the space-filling octahedron)'),
    ('6-XII', 'goldberg6XII', 'the truncated octahedron'),
    ('6-XIII', 'goldberg6XIII', 'the sixteen-faced space-filler'),
    ('6-XIV', 'goldberg6XIV (-1 / 2)', 'the sixteen-faced space-filler'),
    ('6-XVIII', 'goldberg6XVIII 1 1 1 3 0', 'the pentagonal prism'),
    ('6-XIX', 'goldberg6XIX 1 2 2 0 (1 / 2)', 'the prism of isosceles triangular section'),
    ('6-XX', 'goldberg6XX', 'the diamond-seven'),
]

sub, add, dot, cross, det3 = G.sub, G.add, G.dot, G.cross, G.det3
def sc(k, a): return tuple(k * x for x in a)
def mv(A, v): return tuple(sum(A[i][j] * v[j] for j in range(3)) for i in range(3))


def q(x):
    x = Fr(x)
    if x.denominator == 1:
        return str(x.numerator) if x >= 0 else '(%d)' % x.numerator
    return '(%d / %d)' % (x.numerator, x.denominator)
def vec(v): return '![%s]' % ', '.join(q(x) for x in v)
def mat(A): return '![%s]' % ', '.join(vec(r) for r in A)
def lit(x):
    x = Fr(x)
    if x.denominator == 1: return str(x.numerator)
    return ('%d / %d' % (x.numerator, x.denominator)) if x > 0 else ('-(%d / %d)' % (-x.numerator, x.denominator))
def euc(v): return '!₂[%s]' % ', '.join(lit(x) for x in v)
def hullset(V, ind='    '):
    items = [euc(v) for v in V]
    lines, cur = [], ''
    for it in items:
        if cur and len(cur) + len(it) + 2 > 100:
            lines.append(cur + ','); cur = it
        else:
            cur = it if not cur else cur + ', ' + it
    lines.append(cur)
    return 'convexHull ℝ {' + ('\n' + ind + '  ').join(lines) + '}'
def regterm(V, o, faces, fe):
    rc = ', '.join(vec(v) for v in V)
    fa = ', '.join(vec(f[0]) for f in faces)
    fb = ', '.join(q(f[1]) for f in faces)
    fl = ', '.join('[%s]' % ', '.join(str(k) for k in f[2]) for f in faces)
    fes = ', '.join('[%s]' % ', '.join('(%d, %s)' % (i, q(mu)) for i, mu in row) for row in fe)
    return f'⟨[{rc}],\n    {vec(o)},\n    [{fa}],\n    [{fb}],\n    [{fl}],\n    [{fes}]⟩'


def prim(n):
    den = 1
    for x in n: den = den * x.denominator // math.gcd(den, x.denominator)
    m = [int(x * den) for x in n]
    g = 0
    for x in m: g = math.gcd(g, abs(x))
    return tuple(Fr(x // g) for x in m)


def parse_q(src, name):
    m = re.search(r'^def q' + name + r' : Fin (\d+) → Q3 :=\n  !\[(.*?)\]\n\n', src, re.S | re.M)
    assert m, name
    body = ' '.join(m.group(2).split())
    pts = re.findall(r'!\[([^\[\]]*)\]', body)
    out = []
    for p in pts:
        out.append(tuple(Fr(x.strip().replace(' ', '')) for x in p.split(',')))
    assert len(out) == int(m.group(1)), name
    return out


def rank3(ns):
    for a, b, c in itertools.combinations(ns, 3):
        if det3(a, b, c) != 0: return True
    return False


def hull_vertices(pts):
    pts = list(dict.fromkeys(pts))
    fs = G.facets(pts)
    return [p for i, p in enumerate(pts) if rank3([nm for nm, cyc in fs if i in cyc])]


def hiLo(n, U):
    vals = [dot(n, p) for p in U]
    return max(vals), min(vals)
def sepN(n, U, W):
    hu, lu = hiLo(n, U); hw, lw = hiLo(n, W)
    return hu <= lw or hw <= lu
def candidates(U, W):
    axes = []
    for P_ in (U, W):
        V = hull_vertices(P_)
        if len(V) >= 4 and rank3([sub(v, V[0]) for v in V[1:]]):
            axes += [nm for nm, cyc in G.facets(V)]
    def edirs(P_):
        V = list(dict.fromkeys(P_))
        return [sub(V[j], V[i]) for i, j in itertools.combinations(range(len(V)), 2)]
    for e1 in edirs(U):
        for e2 in edirs(W):
            ax = cross(e1, e2)
            if ax != (0, 0, 0): axes.append(ax)
    return axes
def find_sep(normals, U, W):
    for n in normals:
        if sepN(n, U, W): return
    for a in candidates(U, W):
        if sepN(a, U, W):
            normals.append(prim(a)); return
    raise ValueError('not separated')


def tetvol(a, b, d, e): return abs(det3(sub(b, a), sub(d, b), sub(e, d))) / 6


def piece_tets(corners):
    """a fan split of the piece from its first vertex, indices into the corner list"""
    uniq = list(dict.fromkeys(corners))
    V = hull_vertices(uniq)
    idx = [corners.index(v) for v in V]
    fs = G.facets(V)
    tets = []
    for nm, cyc in fs:
        if 0 in cyc: continue
        for x, y in zip(cyc[1:-1], cyc[2:]):
            tets.append((idx[0], idx[cyc[0]], idx[x], idx[y]))
    return tets


def parent_cert(pts):
    V = hull_vertices(pts)
    V.sort()
    n = len(V)
    o = tuple(sum(p[i] for p in V) / n for i in range(3))
    fs = G.facets(V)
    faces = []
    for nm, cyc in fs:
        a = prim(nm)
        b = dot(a, sub(V[cyc[0]], o))
        assert b > 0
        rel = [sub(V[k], o) for k in cyc]
        if det3(rel[0], rel[1], rel[2]) < 0:
            cyc = [cyc[0]] + cyc[1:][::-1]
        faces.append((a, b, cyc))
    fe = []
    for j, (a, b, cyc) in enumerate(faces):
        row = []
        m = len(cyc)
        for k in range(m):
            p, r = cyc[k], cyc[(k + 1) % m]
            partner = [i for i, f in enumerate(faces) if i != j and p in f[2] and r in f[2]]
            assert len(partner) == 1
            i = partner[0]
            ai, bi = faces[i][0], faces[i][1]
            w = sub(sc(bi, a), sc(b, ai))
            cr = cross(sub(V[p], o), sub(V[r], o))
            # cr = mu * w
            kk = next(t for t in range(3) if w[t] != 0)
            mu = cr[kk] / w[kk]
            assert sc(mu, w) == cr and mu > 0
            row.append((i, mu))
        fe.append(row)
    return V, o, faces, fe


def check_parent(V, o, faces, fe):
    """the Lean PCert.check"""
    nF = len(faces)
    def Vr(j, k):
        cyc = faces[j][2]
        return sub(V[cyc[k % len(cyc)]], o)
    ok = nF > 0
    for j, (a, b, cyc) in enumerate(faces):
        m = len(cyc)
        ok &= b > 0 and m >= 3
        for k in range(m):
            ok &= dot(a, Vr(j, k)) == b
            ok &= all(dot(faces[i][0], Vr(j, k)) <= faces[i][1] for i in range(nF))
            g, mu = fe[j][k]
            ok &= g < nF and mu > 0
            w = sub(sc(faces[g][1], a), sc(b, faces[g][0]))
            ok &= cross(Vr(j, k), Vr(j, k + 1)) == sc(mu, w)
            if 1 <= k and k + 1 < m: ok &= det3(Vr(j, 0), Vr(j, k), Vr(j, k + 1)) > 0
            for l in range(m):
                if 1 <= k < l: ok &= det3(Vr(j, 0), Vr(j, k), Vr(j, l)) >= 0
        for jj in range(nF):
            if jj != j: ok &= sub(sc(faces[jj][1], a), sc(b, faces[jj][0])) != (0, 0, 0)
    ok &= all(dot(a, sub(z, o)) <= b for z in V for (a, b, cyc) in faces)
    ok &= sc(Fr(len(V)), o) == tuple(sum(p[i] for p in V) for i in range(3))
    vol = sum(det3(Vr(j, 0), Vr(j, k), Vr(j, k + 1)) / 6 for j in range(nF) for k in range(1, len(faces[j][2]) - 1))
    return ok, vol


def main():
    data = json.load(open(sys.argv[1]))
    qsrc = open(sys.argv[2]).read()
    outd = sys.argv[3]
    os.makedirs(outd, exist_ok=True)
    allok = True
    lib, plist = [], []
    for entry, piece, pname in ENTRIES:
        name = 'g' + entry.replace('-', '')[1:] if False else entry.replace('-', '')
        lname = name  # e.g. 6II1
        corners = parse_q(qsrc, lname)
        e = data[entry]
        cont = e['certificate']['containers'][0]
        n = cont['goldberg_count']
        pieces = [[G.F3(v) for v in p] for p in e['certificate_data']['pieces'][:n]]
        assert set(map(tuple, corners)) == set(G.F3(v) for v in e['coordinates']), entry
        uniq = list(dict.fromkeys(corners))
        mots = []
        for p in pieces:
            pd = list(dict.fromkeys(p))
            mt = G.motion_to(uniq, pd)
            assert mt is not None, entry
            mots.append(mt)
        copyL = [[add(mv(A, c), t) for c in corners] for (A, t) in mots]
        allpts = [z for cl in copyL for z in cl]
        V, o, faces, fe = parent_cert(allpts)
        pok, pvol = check_parent(V, o, faces, fe)
        inside = all(dot(a, sub(z, o)) <= b for z in allpts for (a, b, cyc) in faces)
        tets = piece_tets(corners)
        pv = sum(tetvol(*[corners[i] for i in t]) for t in tets)
        normals = []
        for i, j in itertools.combinations(range(len(copyL)), 2):
            find_sep(normals, copyL[i], copyL[j])
        for cl in copyL:
            tl = [[cl[i] for i in t] for t in tets]
            for x, y in itertools.combinations(range(len(tets)), 2):
                find_sep(normals, tl[x], tl[y])
        volQ = sum(tetvol(*[cl[i] for i in t]) for cl in copyL for t in tets)
        ok = pok and inside and volQ == pvol and all(any(x != 0 for x in nn) for nn in normals)
        allok &= ok
        print(f'-- {entry}: n = {n}, parent corners {len(V)}, faces {len(faces)}, volume {pvol}, piece {pv}, '
              f'normals {len(normals)}, tets {len(tets)}: {"ok" if ok else "FAIL"}')
        cn = 'fc' + lname
        mt = ',\n    '.join('⟨%s, %s⟩' % (mat(A), vec(t)) for A, t in mots)
        if entry == '6-XII':
            tov = V
            parent, ppf = 'truncOct', f'{cn}_parent'
        else:
            parent, ppf = hullset(V, '    '), f'(by fill_parent {cn})'
        lib.append(
            f'/-- {entry}: {n} copies fill {pname} -/\n'
            f'def {cn} : FracCert where\n'
            f'  reg := {regterm(V, o, faces, fe)}\n'
            f'  corners := List.ofFn q{lname}\n'
            f'  mots := [{mt}]\n'
            f'  normals := [{", ".join(vec(x) for x in normals)}]\n'
            f'  tets := [{", ".join("(%d, %d, %d, %d)" % t for t in tets)}]\n\n'
            f'theorem {cn}_check : {cn}.check = true := by decide +kernel\n\n'
            + (f'theorem {cn}_parent : hullL {cn}.reg.rc = truncOct := by rw [truncOct]; fill_parent {cn}\n\n'
               if entry == '6-XII' else '') +
            f'theorem {cn}_fill : FilledBy ({piece}) {n}\n    ({parent}) :=\n'
            f'  {cn}.filledBy {cn}_check (by fill_piece g{lname}_hull, c{lname}, q{lname}) {ppf}\n')
        plist.append(f'  -- {entry}: {pname}\n  ("{entry}", {piece}, {n},\n    {parent})')
    # the §6 text's five points (Table 3) and the truncated octahedron, for the negative control
    import gen_prop6 as GP
    to6 = [tuple(Fr(x) for x in p) for p in GP.EXTRA['to6']]
    V6, o6, f6, e6 = parent_cert(to6)
    ok6, vol6 = check_parent(V6, o6, f6, e6)
    allok &= ok6 and vol6 == 1
    print(f'-- §6 five points: corners {len(V6)}, faces {len(f6)}, volume {vol6}: {"ok" if ok6 else "FAIL"}')
    lib.append(f'/-- the five points of the text of §6 (Table 3): volume `1` -/\ndef pcTO6 : PCert := {regterm(V6, o6, f6, e6)}\n\n'
               f'theorem pcTO6_check : pcTO6.check = true := by decide +kernel\n\n'
               f'theorem pcTO6_hull : hullL pcTO6.rc = truncOctPart := by rw [truncOctPart]; fill_parent_pc pcTO6\n')
    # 6-XXI at λ = 1: three copies in the cube [0, 2]³ with the corner cube [1, 2]³ left out (the seven-cube cluster)
    corners = parse_q(qsrc, '6XXI')
    e = data['6-XXI']
    pieces = [[G.F3(v) for v in p] for p in e['certificate_data']['pieces'][:3]]
    uniq = list(dict.fromkeys(corners))
    mots = [G.motion_to(uniq, list(dict.fromkeys(p))) for p in pieces]
    assert all(m is not None for m in mots)
    copyL = [[add(mv(A, c), t) for c in corners] for (A, t) in mots]
    box = [tuple(Fr(x) for x in (a, b, c)) for a in (0, 2) for b in (0, 2) for c in (0, 2)]
    V, o, faces, fe = parent_cert(box)
    pok, pvol = check_parent(V, o, faces, fe)
    inbox = all(dot(a, sub(z, o)) <= b for cl in copyL for z in cl for (a, b, cyc) in faces)
    ix = []
    for cl in copyL:
        good = [i for i in range(3) if all(z[i] <= 1 for z in cl)]
        assert good; ix.append(good[0])
    tets = piece_tets(corners)
    normals = []
    for i, j in itertools.combinations(range(3), 2):
        find_sep(normals, copyL[i], copyL[j])
    for cl in copyL:
        tl = [[cl[i] for i in t] for t in tets]
        for x, y in itertools.combinations(range(len(tets)), 2):
            find_sep(normals, tl[x], tl[y])
    volQ = sum(tetvol(*[cl[i] for i in t]) for cl in copyL for t in tets)
    ok = pok and inbox and volQ == 7 and pvol == 8
    allok &= ok
    print(f'-- 6-XXI: n = 3, cube volume {pvol}, copies {volQ}, half-spaces {ix}, normals {len(normals)}: {"ok" if ok else "FAIL"}')
    mt = ',\n    '.join('⟨%s, %s⟩' % (mat(A), vec(t)) for A, t in mots)
    lib.append(
        f'/-- 6-XXI at `λ = 1`: three copies in the cube `[0, 2]³`, each on one side of a plane `xᵢ = 1` -/\n'
        f'def fc6XXI : FracCert where\n'
        f'  reg := {regterm(V, o, faces, fe)}\n'
        f'  corners := List.ofFn q6XXI\n'
        f'  mots := [{mt}]\n'
        f'  normals := [{", ".join(vec(x) for x in normals)}]\n'
        f'  tets := [{", ".join("(%d, %d, %d, %d)" % t for t in tets)}]\n\n'
        f'theorem fc6XXI_check0 : fc6XXI.check0 = true := by decide +kernel\n\n'
        f'theorem fc6XXI_volQ : fc6XXI.volQ = 7 := by decide +kernel\n\n'
        f'theorem fc6XXI_side : ∀ k, fc6XXI.C k ⊆ sevenCubeCluster := by\n'
        f'  intro k; fin_cases k\n'
        + ''.join(f'  · exact hullL_sub_cluster {i} (by decide +kernel)\n' for i in ix))
    open(os.path.join(outd, 'truncOct.lean.txt'), 'w').write(
        '/-- the truncated octahedron: the permutations of `(0, ±1, ±2)` -/\ndef truncOct : Set Space :=\n  ' + hullset(tov, '  ') + '\n')
    open(os.path.join(outd, 'HexaFillCerts.body.lean'), 'w').write('\n'.join(lib))
    open(os.path.join(outd, 'parents.lean.txt'), 'w').write(',\n'.join(plist) + '\n')
    print('FINAL ok' if allok else 'FINAL FAIL')


if __name__ == '__main__':
    main()
