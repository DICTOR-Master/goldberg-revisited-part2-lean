module

public import Mathlib

@[expose] public section

/-!
# Goldberg Revisited: the definitions of the statements (copied from Challenge.lean)

All the definitions of `Challenge.lean`, copied word for word, in the same order and context, in this one
module: Lean names the auxiliary proof terms of a file after the first definition that needs one and reuses them,
so the comparator accepts the library only when the whole definitions block is one verbatim copy
(`scripts/compare_statements.py` checks this).

A solid `P` in Euclidean 3-space *fills space* (`FillsSpace P`) when some family of isometries of space
(rotations, reflections and translations), indexed by a countable type, carries `P` to copies that form a tiling
(`IsTiling`): `P` is a convex body (compact, convex, non-empty interior), and the copies cover space, have pairwise
disjoint interiors, and are locally finite (every bounded set meets only finitely many copies).

The first piece: the centre pyramid of the unit cube, with square base the face `z = 0` and apex the centre
`(1/2, 1/2, 1/2)`. Six of them make the cube: M. Goldberg, "The space-filling pentahedra", J. Combin. Theory A 13
(1972) 437–443, p. 441, "exploding a cube from its center into six square pyramids".

## The families 5-II-0, 5-III, 5-IV, 5-V, 5-VI-0, 5-VII and the TRD trapezoid pyramid

Two of Goldberg's families of space-filling pentahedra (M. Goldberg, "The space-filling pentahedra",
J. Combin. Theory A 13 (1972) 437–443, Table II), each as a set of corners depending on real parameters.

* `goldberg5II0 p q s` (Goldberg's 5-II-0, trapezoidal pyramid): the right prism over the rhombus with half-diagonals
  `p` (along `x`) and `q` (along `y`), cut by the planes `z = s x` and `z = 2 s p - s x` (the second the image of the
  first under the half-turn about the line `y = 0, z = s p`), is halved by its diagonal plane `y = 0`; this is
  Goldberg's 5-II-1 with the height chosen so that the two cuts meet on the edge `x = p`, which makes the piece a
  pyramid: apex `C = (p, 0, s p)` over the trapezoid `A, B, E, D` with parallel sides `AD = 4 s p` and `BE = 2 s p`.
  Corners `A (-p, 0, -s p)`, `B (0, q, 0)`, `C (p, 0, s p)`, `D (-p, 0, 3 s p)`, `E (0, q, 2 s p)`. Goldberg's range:
  every rhombus and every slope, `p, q, s > 0`. The rhombus angle at `A` is `2 arctan (q / p)`.
* `goldberg5III r s` (Goldberg's 5-III, rhombic pyramid): the rhombohedron with edge vectors `u = (r, s, s)`,
  `v = (s, r, s)`, `w = (s, s, r)` at the origin, exploded from its centre into six face pyramids; the piece is the
  pyramid with apex the centre `(u + v + w) / 2` over the face `0, u, u + v, v`. The edges have equal lengths and
  equal pairwise dot products `2 r s + s²`, so the rhombohedron has threefold symmetry about its body diagonal
  `x = y = z` (a trigonal rhombohedron); every trigonal rhombohedron is similar to one of these, and it is
  non-degenerate exactly when `r ≠ s` and `r + 2 s ≠ 0` (the determinant is `(r - s)² (r + 2 s)`).
  `r = 1, s = 0` is the centre pyramid of the unit cube.
* `trdTrapezoidPyramid`: the trapezoid pyramid of the trapezo-rhombic dodecahedron (TRD), half of the TRD study's
  shape (c) by its mirror plane through `A, F, G`. Its corners in the TRD frame are `A (0, 0, 0)`, `B (1, -2, -1)`,
  `C (1, -2, 1)`, `F (2, -1, -2)`, `G (2, -1, 2)`, with Gram matrix `e₁·e₁ = e₂·e₂ = 1/9`, `e₁·e₂ = 1/18`,
  `e₃·e₃ = 1/24`, `e₃ ⟂ e₁, e₂`; with `e₁ = (1/3, 0, 0)`, `e₂ = (1/6, √3/6, 0)`, `e₃ = (0, 0, √6/12)` (this Gram
  matrix) the corners are as below.
* `goldberg5IV r s` (Goldberg's 5-IV, rhombic pyramid, one third of a rhombohedron): the trigonal rhombohedron with
  edge vectors `u = (r, s, s)`, `v = (s, r, s)`, `w = (s, s, r)` cut into three pyramids from its 3-fold vertex `0`
  to the three faces at the opposite vertex `u + v + w`; the piece is the pyramid with apex `E = 0` over the face
  `A = u + v + w`, `B = w + u`, `C = w`, `D = w + v`. Non-degenerate exactly when `r ≠ s` and `r + 2 s ≠ 0`.
  `r = 1, s = 0`: one third of the unit cube.
* `goldberg5V` (Goldberg's 5-V, truncated prism): half of the regular sphenoid (Sommerville No. 1) with corners
  `(-1, 0, 0)`, `(1, 0, 0)`, `(0, -1, 1)`, `(0, 1, 1)` (two opposite edges of length 2, four of length `√3`), cut by
  the plane `z = 1/2` midway between the two edges of length 2: corners `A (-1, 0, 0)`, `B (-1/2, 1/2, 1/2)`,
  `C (-1/2, -1/2, 1/2)`, `D (1, 0, 0)`, `E (1/2, 1/2, 1/2)`, `F (1/2, -1/2, 1/2)`.
* `goldberg5VI0` (Goldberg's 5-VI-0, pyramid): `goldberg5V` cut by the plane `x = y` through its 2-fold axis:
  corners `A (-1, 0, 0)`, `B (-1/2, 1/2, 1/2)`, `C (-1/2, -1/2, 1/2)`, `D (0, 0, 0)`, `E (1/2, 1/2, 1/2)`.
* `goldberg5VII` (Goldberg's 5-VII, truncated prism): `goldberg5V` cut by its mirror plane `y = 0`: corners
  `A (-1, 0, 0)`, `B (-1/2, 0, 1/2)`, `C (-1/2, 1/2, 1/2)`, `D (1, 0, 0)`, `E (1/2, 0, 1/2)`, `F (1/2, 1/2, 1/2)`.

## The remaining pentahedra

The pieces of M. Goldberg, "The space-filling pentahedra", J. Combin. Theory A 13 (1972) 437–443, Table II
(5-I to 5-X) and "The space-filling pentahedra II", J. Combin. Theory A 17 (1974) 375–378, Table II part 3
(5-XI to 5-XIV), each the convex hull of its corners, with Goldberg's free parameters as real variables (the
constructions and letters of the study `2026-12-05-goldberg-revisited`, `scripts/pentahedra.py`).

* `goldberg5I b₁ c₁ c₂ d₁ d₂ d₃` (5-I, triangular prism): base `0, (b₁, 0, 0), (c₁, c₂, 0)`, lateral edge
  `(d₁, d₂, d₃)`; every triangular prism is congruent to one of these.
* `goldberg5II1 p q s h₀` (5-II-1, truncated prism): the right prism over the rhombus with half-diagonals `p`
  (along `x`) and `q` (along `y`), cut by the planes `z = s x` and `z = 2 h₀ - s x` and halved by the diagonal plane
  `y = 0`; `h₀ = s p` gives 5-II-0.
* `goldberg5VI1 k` (5-VI-1, truncated prism): 5-V cut by the plane `x = k y` through its 2-fold axis (`k = 1` gives
  5-VI-0).
* `goldberg5VIII1 h c W`, `goldberg5VIII0 h c` (5-VIII-1, 5-VIII-0; Goldberg 1972, Fig. 1): a quarter of the prism
  over the isosceles trapezoid `0 ≤ z ≤ h`, `c z ≤ x ≤ W - c z` (`c = cot θ`, `θ` the base angle) between `y = 0` and
  `y = h` (square end view): the vertical cut `x - c y = W/2 - h c/2` through the centre, then the diagonal plane
  `y + z = h` of the end square. `W = 3 h c` gives 5-VIII-0.
* `goldberg5IX a` (5-IX, trapezoidal pyramid): the centre pyramid of the cube `[-1, 1]³` over the face `z = -1`,
  cut by the vertical plane through its apex and the points `(-1, 1 - a, -1)`, `(1, a - 1, -1)`.
* `goldberg5X t` (5-X, trapezoidal pyramid): the pyramid with apex `0` over the face `w + span(u, v)` of the
  rhombohedron `u, v, w = (-1, 1, 1), (1, -1, 1), (1, 1, -1)` (5-IV with `r, s = -1, 1`), cut through its apex and
  altitude by the plane through `(1 - t, 1 + t, 1 - t)` and `(1 + t, 1 - t, t - 1)`.
* The 1974 pieces lie in the column over the equilateral triangle `O₁ = (0, 0)`, `O₂ = (1, 0)`,
  `O₃ = (1/2, √3/2)` (edge `e = 1`); a point `(O, z)` is written `(x, y, z)`.
  `goldberg5XII a h` (5-XII, truncated prism): corners at heights `0, a, 2a` and `3a + h, a + h, 2a + h` over
  `O₁, O₂, O₃` (Goldberg's family-1 tetrahedron `A D C' D'` with `AD'` lengthened by `h`, and `BE'`, `CF'` of length
  `h`). `goldberg5XIII1 a h k`, `goldberg5XIII0 a h` (5-XIII-1, 5-XIII-0): 5-XII halved through its 2-fold axis by
  the plane meeting `BE'` at height `a + h - k` and `CF'` at height `2a + k`. `goldberg5XIV1 p q f`,
  `goldberg5XIV0 p q` (5-XIV-1, 5-XIV-0): corners at heights `0, p, p + q` and `2p + q + f, 2p + 2q + f, p + q + f`.
  `goldberg5XI a l` (5-XI, truncated pyramid): the family-1 tetrahedron `A (O₁, 0)`, `D (O₂, a)`, `C' (O₃, 2a)`,
  `D' (O₁, 3a)` cut through its 2-fold axis by the plane through `B` on `AC'` with `C'B = l · C'A`.

## Part II: the hexahedra

Michael Goldberg tabulated the convex space-filling hexahedra in "On the space-filling hexahedra", Geom. Dedicata 6
(1977) 99–108 (table pp. 100–103, constructions §§3–10), with three entries first in "Several new space-filling
polyhedra", Geom. Dedicata 5 (1976) 517–523, and added 6-XXI in "Some overlooked convex polyhedral space-fillers",
Geom. Dedicata 9 (1980) 375–379. Each piece below is the convex hull of its corners, as rebuilt exactly from his
constructions in the study `2026-12-05-goldberg-revisited` (`scripts/hexahedra.py`, `data/hexahedra.json`; the
corners in the order of that study). `FillsSpace` is the definition of Part I (`Statement.lean`): a convex body
whose countably many isometric copies cover space, have pairwise disjoint interiors and are locally finite.

* `goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃` (6-I, quadrilateral prism, 12 edges; 1977 §3): the prism over the convex
  quadrilateral `0, (b₁, 0), (c₁, c₂), (d₁, d₂)` (counterclockwise) with lateral edge `(e₁, e₂, e₃)`; every
  quadrilateral prism is congruent to one of these.
* `goldberg6II0 p q s` (6-II-0, truncated rhombic prism, 11 edges, 1/2 of a rhombic prism; 1977 §3): the right
  prism over the rhombus `(±p, 0)`, `(0, ±q)` between the planes `z = s x` and `z = 2 s p - s x`, the lateral edge at
  `(p, 0)` reduced to zero (`h = 2 s p`); seven corners.
* `goldberg6II1 p q s h` (6-II-1, truncated rhombic prism, 12 edges, 1/2 of a rhombic prism; 1977 §3): the right
  prism over the rhombus `(±p, 0)`, `(0, ±q)` between the planes `z = s x` and `z = h - s x` (`h > 2 s p`).
* `goldberg6III1 X x₀ H m k` (6-III-1, truncated prism, 12 edges, 1/2 of an isosceles trapezoidal prism; 1977 §3):
  the prism along `y` (`-m ≤ y ≤ m`) over the isosceles trapezoid in the `xz`-plane with half-widths `x₀` at `z = 0`
  and `X` at `z = H`, cut through its axis (the `z`-axis) by the plane `x = k y` (`0 ≤ k`, `k m < x₀`): the part
  `x ≥ k y`. `goldberg6III0 X x₀ H m` (6-III-0, 11 edges): the same with `k = x₀ / m`, the plane through the diagonal
  of the narrow face.
* `goldberg6IV1 α β t` (6-IV-1, truncated square prism, 12 edges, 1/4 of a square prism; 1977 §3): the square prism
  over `[-1, 1]²` between the plane `z = α x + β y` and its image under the twist (the quarter-turn about the
  `z`-axis with advance `t`), `t > |α + β| + |α - β|`. `goldberg6IV0 α β` (6-IV-0, 11 edges): `t = 2 α`,
  `α > β > 0`, the shortest lateral edge reduced to zero.
* `goldberg6V1 α β t` (6-V-1, truncated square prism, 12 edges, 1/2 of a square prism; 1977 §3): the same prism
  between the plane and its image two twists later, `t > |α| + |β|`. `goldberg6V0 α β` (6-V-0, 11 edges):
  `t = α + β`, `α, β > 0`.
* `goldberg6XVIII w b c L dx` (6-XVIII, truncated pentagonal prism, 12 edges, 1/2 of a prism; 1977 §4): the prism
  with lateral vector `(dx, 0, L)` (right for `dx = 0`, inclined along the base edge otherwise) over the house pentagon
  `(w, 0)`, `(w, b)`, `(0, b + c)`, `(-w, b)`, `(-w, 0)`, halved through its 2-fold axis (the line `x = dx / 2`, `z = L / 2`) by the plane through
  the wall edge `x = -w` of the bottom pentagon and the wall edge `x = dx + w` of the top pentagon, the part containing the
  bottom pentagon (the only plane through the axis giving hexahedra; study finding 8).
* `goldberg6VI` (6-VI, double triangular pyramid, 1/4 of the cube `[-1, 1]³`): a cube vertex, its three
  neighbours, the centre (the drawing; the 1977 text p. 104 gives this division under the symbol 6-X).
* `goldberg6VII r s` (6-VII, ungulated quadrilateral prism, 1/6 of a rhombohedron; 1977 §4): the trigonal
  rhombohedron with edge vectors `(r, s, s)`, `(s, r, s)`, `(s, s, r)` at the 3-fold vertex `0`, halved by the plane
  through its centre perpendicular to the 3-fold axis, the half cut by the three half-planes through the axis and
  the edges at the 3-fold vertex; one of the three parts.
* `goldberg6VIII r s a` (6-VIII, ungulated quadrilateral pyramid, 11 edges, 1/6 of a rhombohedron; 1977 §4): the
  half (cut by the plane through the centre perpendicular to the 3-fold axis) of the rhombohedron with edge vectors
  `(r, s, s)`, `(s, r, s)`, `(s, s, r)`, cut by three half-planes about the axis, the first through
  `d = (1, a, -1 - a)`, `a > 0` (the half-planes do not cut the small triangles).
* `goldberg6IX` (6-IX, double triangular pyramid, 1/12 of the cube; 1977 §4): the two ends of a cube edge, the
  centres of the two faces at it, and the centre of the cube.
* `goldberg6X r s a` (6-X, ungulated quadrilateral pyramid, 10 edges; the drawing, the text p. 104 gives this
  division under 6-VI; the table's "1/4" is 1/3, study finding 2): the rhombohedron with edge vectors `(r, s, s)`,
  `(s, r, s)`, `(s, s, r)` (the cube for `r, s = 1, 0`) cut into three parts by half-planes at 120 degrees about its
  3-fold axis, the first through the direction `(1, a, -1 - a)`, `-1/2 < a < 1` (the half-planes meet the faces at
  the far 3-fold vertex).
* `goldberg6XI m` (6-XI, double triangular pyramid, 1/4 of the space-filling octahedron; 1977 §5): the double
  pyramid of two cube pyramids (square `[-1, 1]²`, apexes `(0, 0, ±1)`) cut by two perpendicular planes through its
  axis, directions `(1, m)` and `(-m, 1)`, `0 ≤ m < 1` (`m = 0` is congruent to 6-IX).
* `goldberg6XII` (6-XII, truncated quadrilateral pyramid, 1/24 of the truncated octahedron with vertices the
  permutations of `(0, ±1, ±2)`; 1977 §6): the centre, the vertex `(0, 1, 2)`, the centres of its three faces and the
  midpoints of its three edges.
* `goldberg6XIII` (6-XIII, ungulated quadrilateral pyramid, 1/12 of the 16-faced space-filler; 1977 §7): the
  16-faced cell (the Voronoi cell of the diamond structure), its seven-faced part over one hexagon, cut by the
  half-planes through the cap apexes.
* `goldberg6XIV a` (6-XIV, ungulated quadrilateral pyramid, 11 edges, 1/12 of the 16-faced space-filler; 1977 §7;
  11 edges, not 12: study finding 5): the seven-faced part of the 16-faced cell (half of the rhombohedron
  `(-1, 1, 1)`, `(1, -1, 1)`, `(1, 1, -1)`) cut by three half-planes about its axis, the first from
  `d = (-1, 1 + a, -a)` (in the parent's edge basis, before the swap of `y` and `z`), `-1 < a < 0`.
* `goldberg6XV a h ζ` (6-XV, doubly truncated prism, 1/2 of 5-XII; 1977 §8): 5-XII (`goldberg5XII a h`) cut through
  its axis Y-Y by the plane meeting the line of `CF` at height `ζ > 2a + h` (of the three lateral edges `AD`, `BE`, `CF` it cuts only `AD`, at its midpoint; it also
  crosses `AB`, `BC`, `DF` and `EF`; the part containing `A`, `C` and `F`); the corners are
  given in the equilateral-prism frame `(u, v, z) ↦ (u + v/2, √3/2 · v, z)`.
* `goldberg6XVI` (6-XVI, double triangular pyramid, the clam: two Sommerville No. 4 tetrahedra joined; 1977 §9,
  1976 §2).
* `goldberg6XVII t` (6-XVII, ungulated quadrilateral pyramid, 1/2 of the clam; 1977 §9, 1976 §3): the clam cut by the
  plane through its axis `x = 0, y = z` with normal `(1, t, -t)`, `t > 0`; the part on the side of `(1, 0, 0)`.
* `goldberg6XIX w c L dx e` (6-XIX, ungulated triangular prism, 1/2 of a prism; 1977 §4): the prism with lateral
  vector `(dx, 0, L)` over the isosceles triangle `(±w, 0)`, `(0, c)`, cut through its axis (the line `x = dx/2`,
  `z = L/2`) by the plane through `(-e, 0, 0)` and `(dx + e, 0, L)` parallel to `y`, `0 < e < w`.
* `goldberg6XX` (6-XX, double triangular pyramid, 1/2 of the diamond-seven; 1977 §10, 1976 §5): the diamond-seven
  halved by the plane through the long diagonal of its rhombus face.
* `goldberg6XX0 lam`: 6-XX-0, rebuilt from the drawing and caption (the 1977 text gives no construction for it):
  6-XX scaled by `lam` along its right-angle edge (the `y` direction); `lam = 1` is 6-XX; it is the end member
  `a = H` of 6-XX-1 up to a similarity of ratio `√2`.
* `goldberg6XXI lam` (6-XXI, frustum of a rhombic pyramid; 1980, Fig. 4): the cube of edge 2 less a corner cube
  (seven unit cubes), compressed or expanded by the factor `lam` along its 3-fold axis `x = y = z`, cut by three
  half-planes through the axis and edges; one of the three parts.
* Version 2, the members reached by mirror arguments (paper, Section 3), each the same cut as its parent definition
  with the corners it has in its range: `goldberg6VIIIneg r s a` (6-VIII, `a < -1`), `goldberg6XA r s a`,
  `goldberg6XB r s a`, `goldberg6XC r s a` (6-X in the arcs `a > 1`, `a < -2`, `-2 < a < -1/2`),
  `goldberg6XVIIneg t` (6-XVII, `t < 0`); and `goldberg6IIIWide X x₀ H m k`, the cut `x = k y` of the trapezoidal
  prism of 6-III beyond its wide face (`k m ≥ X`; 1977 §3, named in the text, not drawn in the table).
-/

namespace GoldbergRevisited

open Set

/-- Euclidean 3-space -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- `P` is a convex body: compact, convex, with non-empty interior -/
def IsConvexBody (P : Set Space) : Prop :=
  IsCompact P ∧ Convex ℝ P ∧ (interior P).Nonempty

/-- **the isometric copies `g i '' P` tile space**: (d) `P` is a convex body (compact, convex, non-empty
interior), the index type is countable, and the copies (a) cover space, (b) have pairwise disjoint interiors, and
(c) are locally finite: every bounded set meets only finitely many of them -/
def IsTiling {ι : Type} (P : Set Space) (g : ι → Space ≃ᵃⁱ[ℝ] Space) : Prop :=
  IsConvexBody P ∧ Countable ι ∧ (⋃ i, g i '' P) = univ ∧
    (Pairwise fun i j => Disjoint (interior (g i '' P)) (interior (g j '' P))) ∧
    ∀ B : Set Space, Bornology.IsBounded B → {i | (g i '' P ∩ B).Nonempty}.Finite

/-- **`P` fills space**: some family of isometric copies of `P` (rotations, reflections, translations) is a
tiling in the sense of `IsTiling` -/
def FillsSpace (P : Set Space) : Prop :=
  ∃ (ι : Type) (g : ι → Space ≃ᵃⁱ[ℝ] Space), IsTiling P g

/-- **`P` fills space by directly congruent copies**: some tiling `IsTiling P g` in which every isometry `g i` is
proper, that is, the linear part of `g i` has determinant `1` (rotations and translations and their compositions;
no reflections, so every copy `g i '' P` is directly congruent to `P`) -/
def FillsSpaceDirect (P : Set Space) : Prop :=
  ∃ (ι : Type) (g : ι → Space ≃ᵃⁱ[ℝ] Space), IsTiling P g ∧
    ∀ i, LinearMap.det ((g i).linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = 1

/-- **`P` is achiral**: some isometry of determinant `-1` (a reflection, possibly composed with a motion) maps `P`
onto itself; a piece that is not achiral is chiral -/
def Achiral (P : Set Space) : Prop :=
  ∃ σ : Space ≃ᵃⁱ[ℝ] Space, LinearMap.det (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧ σ '' P = P

/-- **`n` copies of `P` fill `R`**: `n` isometric copies of `P` with pairwise disjoint interiors whose union is exactly
`R` (Goldberg's "`P` is 1/n of `R`") -/
def FilledBy (P : Set Space) (n : ℕ) (R : Set Space) : Prop :=
  ∃ g : Fin n → Space ≃ᵃⁱ[ℝ] Space, (⋃ i, g i '' P) = R ∧
    Pairwise fun i j => Disjoint (interior (g i '' P)) (interior (g j '' P))

/-- the translation of space by the integer vector `x` -/
noncomputable def intShift (x : Fin 3 → ℤ) : Space ≃ᵃⁱ[ℝ] Space :=
  AffineIsometryEquiv.constVAdd ℝ Space (WithLp.toLp 2 fun i => (x i : ℝ))

/-- the centre pyramid of the unit cube: the convex hull of the face `z = 0` of `[0,1]³` and the centre -/
def cubePyramid : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, 0], !₂[1, 1, 0], !₂[0, 1, 0], !₂[1 / 2, 1 / 2, 1 / 2]}

/-- Goldberg's 5-II-0 (trapezoidal pyramid) with rhombus half-diagonals `p`, `q` and slope `s` -/
def goldberg5II0 (p q s : ℝ) : Set Space :=
  convexHull ℝ {!₂[-p, 0, -(s * p)], !₂[0, q, 0], !₂[p, 0, s * p], !₂[-p, 0, 3 * (s * p)], !₂[0, q, 2 * (s * p)]}

/-- Goldberg's 5-III (rhombic pyramid): the centre pyramid on one face of the rhombohedron with edge vectors
`(r, s, s)`, `(s, r, s)`, `(s, s, r)` -/
def goldberg5III (r s : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[r, s, s], !₂[r + s, r + s, 2 * s], !₂[s, r, s],
    !₂[(r + 2 * s) / 2, (r + 2 * s) / 2, (r + 2 * s) / 2]}

/-- the TRD trapezoid pyramid, in Euclidean coordinates -/
def trdTrapezoidPyramid : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, -(√3 / 3), -(√6 / 12)], !₂[0, -(√3 / 3), √6 / 12],
    !₂[1 / 2, -(√3 / 6), -(√6 / 6)], !₂[1 / 2, -(√3 / 6), √6 / 6]}

/-- Goldberg's 5-IV (rhombic pyramid, one third of a rhombohedron): apex the 3-fold vertex `0` of the rhombohedron
with edge vectors `(r, s, s)`, `(s, r, s)`, `(s, s, r)`, over the face at the opposite vertex spanned from `(s, s, r)` -/
def goldberg5IV (r s : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[r + 2 * s, r + 2 * s, r + 2 * s], !₂[r + s, 2 * s, r + s], !₂[s, s, r],
    !₂[2 * s, r + s, r + s]}

/-- Goldberg's 5-V (truncated prism): half of the regular sphenoid Sommerville No. 1 -/
def goldberg5V : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[-1 / 2, 1 / 2, 1 / 2], !₂[-1 / 2, -1 / 2, 1 / 2], !₂[1, 0, 0],
    !₂[1 / 2, 1 / 2, 1 / 2], !₂[1 / 2, -1 / 2, 1 / 2]}

/-- Goldberg's 5-VI-0 (pyramid): half of 5-V, cut by the plane `x = y` through its 2-fold axis -/
def goldberg5VI0 : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[-1 / 2, 1 / 2, 1 / 2], !₂[-1 / 2, -1 / 2, 1 / 2], !₂[0, 0, 0],
    !₂[1 / 2, 1 / 2, 1 / 2]}

/-- Goldberg's 5-VII (truncated prism): half of 5-V, cut by its mirror plane `y = 0` -/
def goldberg5VII : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[-1 / 2, 0, 1 / 2], !₂[-1 / 2, 1 / 2, 1 / 2], !₂[1, 0, 0],
    !₂[1 / 2, 0, 1 / 2], !₂[1 / 2, 1 / 2, 1 / 2]}

/-- Goldberg's 5-I (triangular prism) with base `0, (b₁, 0, 0), (c₁, c₂, 0)` and lateral edge `(d₁, d₂, d₃)` -/
def goldberg5I (b₁ c₁ c₂ d₁ d₂ d₃ : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[b₁, 0, 0], !₂[c₁, c₂, 0], !₂[d₁, d₂, d₃], !₂[b₁ + d₁, d₂, d₃],
    !₂[c₁ + d₁, c₂ + d₂, d₃]}

/-- Goldberg's 5-II-1 (truncated prism): half of the rhombic prism with half-diagonals `p`, `q` between the planes
`z = s x` and `z = 2 h₀ - s x` -/
def goldberg5II1 (p q s h₀ : ℝ) : Set Space :=
  convexHull ℝ {!₂[-p, 0, -(s * p)], !₂[0, q, 0], !₂[p, 0, s * p], !₂[-p, 0, 2 * h₀ + s * p], !₂[0, q, 2 * h₀],
    !₂[p, 0, 2 * h₀ - s * p]}

/-- Goldberg's 5-VI-1 (truncated prism): 5-V cut by the plane `x = k y` through its 2-fold axis -/
def goldberg5VI1 (k : ℝ) : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[-1 / 2, 1 / 2, 1 / 2], !₂[-1 / 2, -1 / 2, 1 / 2], !₂[0, 0, 0],
    !₂[k / 2, 1 / 2, 1 / 2], !₂[-(k / 2), -1 / 2, 1 / 2]}

/-- Goldberg's 5-VIII-1 (truncated prism, a quarter of a trapezoidal prism); `c = cot θ` -/
def goldberg5VIII1 (h c W : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, h, 0], !₂[h * c, 0, h], !₂[W / 2 - h * c / 2, 0, 0],
    !₂[W / 2 + h * c / 2, h, 0], !₂[W / 2 - h * c / 2, 0, h]}

/-- Goldberg's 5-VIII-0 (trapezoidal pyramid): 5-VIII-1 with `W = 3 h c` -/
def goldberg5VIII0 (h c : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, h, 0], !₂[h * c, 0, h], !₂[h * c, 0, 0], !₂[2 * (h * c), h, 0]}

/-- Goldberg's 5-IX (trapezoidal pyramid): half of the centre pyramid of a cube -/
def goldberg5IX (a : ℝ) : Set Space :=
  convexHull ℝ {!₂[-1, 1 - a, -1], !₂[1, a - 1, -1], !₂[0, 0, 0], !₂[-1, -1, -1], !₂[1, -1, -1]}

/-- Goldberg's 5-X (trapezoidal pyramid): half of a special 5-IV -/
def goldberg5X (t : ℝ) : Set Space :=
  convexHull ℝ {!₂[1 - t, 1 + t, 1 - t], !₂[1 + t, 1 - t, t - 1], !₂[0, 0, 0], !₂[0, 2, 0], !₂[1, 1, -1]}

/-- Goldberg's 5-XI (truncated pyramid): half of the family-1 tetrahedron -/
def goldberg5XI (a l : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[(1 - l) / 2, (1 - l) * √3 / 2, 2 * a * (1 - l)], !₂[0, 0, 3 * a / 2],
    !₂[1, 0, a], !₂[3 / 4, √3 / 4, 3 * a / 2], !₂[1 - l, 0, a + 2 * a * l]}

/-- Goldberg's 5-XII (truncated prism): the augmented family-1 tetrahedron -/
def goldberg5XII (a h : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, a], !₂[1 / 2, √3 / 2, 2 * a], !₂[0, 0, 3 * a + h], !₂[1, 0, a + h],
    !₂[1 / 2, √3 / 2, 2 * a + h]}

/-- Goldberg's 5-XIII-1 (truncated prism): half of 5-XII -/
def goldberg5XIII1 (a h k : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, a], !₂[1 / 2, √3 / 2, 2 * a], !₂[0, 0, (3 * a + h) / 2],
    !₂[1, 0, a + h - k], !₂[1 / 2, √3 / 2, 2 * a + k]}

/-- Goldberg's 5-XIII-0 (trapezoidal pyramid): 5-XIII-1 with `k = 0` -/
def goldberg5XIII0 (a h : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, a], !₂[1 / 2, √3 / 2, 2 * a], !₂[0, 0, (3 * a + h) / 2], !₂[1, 0, a + h]}

/-- Goldberg's 5-XIV-1 (truncated prism): three per 120-degree screw period of an equilateral prism -/
def goldberg5XIV1 (p q f : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, p], !₂[1 / 2, √3 / 2, p + q], !₂[0, 0, 2 * p + q + f],
    !₂[1, 0, 2 * p + 2 * q + f], !₂[1 / 2, √3 / 2, p + q + f]}

/-- Goldberg's 5-XIV-0 (trapezoidal pyramid): 5-XIV-1 with `f = 0` -/
def goldberg5XIV0 (p q : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, p], !₂[1 / 2, √3 / 2, p + q], !₂[0, 0, 2 * p + q], !₂[1, 0, 2 * p + 2 * q]}

/-- Goldberg's 6-I (quadrilateral prism): base `0, (b₁, 0, 0), (c₁, c₂, 0), (d₁, d₂, 0)`, lateral edge `(e₁, e₂, e₃)` -/
def goldberg6I (b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃ : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[b₁, 0, 0], !₂[c₁, c₂, 0], !₂[d₁, d₂, 0], !₂[e₁, e₂, e₃], !₂[b₁ + e₁, e₂, e₃],
    !₂[c₁ + e₁, c₂ + e₂, e₃], !₂[d₁ + e₁, d₂ + e₂, e₃]}

/-- Goldberg's 6-II-0 (truncated rhombic prism, 11 edges): rhombus half-diagonals `p`, `q`, slope `s` -/
def goldberg6II0 (p q s : ℝ) : Set Space :=
  convexHull ℝ {!₂[-p, 0, -(s * p)], !₂[0, q, 0], !₂[p, 0, s * p], !₂[0, -q, 0], !₂[-p, 0, 3 * (s * p)],
    !₂[0, q, 2 * (s * p)], !₂[0, -q, 2 * (s * p)]}

/-- Goldberg's 6-II-1 (truncated rhombic prism, 12 edges): rhombus half-diagonals `p`, `q`, slope `s`, height `h` -/
def goldberg6II1 (p q s h : ℝ) : Set Space :=
  convexHull ℝ {!₂[-p, 0, -(s * p)], !₂[0, q, 0], !₂[p, 0, s * p], !₂[0, -q, 0], !₂[-p, 0, h + s * p],
    !₂[0, q, h], !₂[p, 0, h - s * p], !₂[0, -q, h]}

/-- Goldberg's 6-III-1 (truncated prism, 12 edges): half of the isosceles trapezoidal prism with half-widths `x₀`
(at `z = 0`) and `X` (at `z = H`) and depth `2 m`, cut by the plane `x = k y` -/
def goldberg6III1 (X x₀ H m k : ℝ) : Set Space :=
  convexHull ℝ {!₂[k * m, m, 0], !₂[-(k * m), -m, 0], !₂[-(k * m), -m, H], !₂[k * m, m, H], !₂[x₀, m, 0],
    !₂[x₀, -m, 0], !₂[X, -m, H], !₂[X, m, H]}

/-- Goldberg's 6-III-0 (truncated prism, 11 edges): 6-III-1 with `k = x₀ / m`, the cutting plane through the diagonal of
the narrow face `z = 0` -/
def goldberg6III0 (X x₀ H m : ℝ) : Set Space :=
  convexHull ℝ {!₂[x₀, m, 0], !₂[-x₀, -m, 0], !₂[-x₀, -m, H], !₂[x₀, m, H], !₂[x₀, -m, 0], !₂[X, -m, H],
    !₂[X, m, H]}

/-- Goldberg's 6-IV-1 (truncated square prism, 12 edges): one twist segment -/
def goldberg6IV1 (α β t : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 1, α + β], !₂[-1, 1, -α + β], !₂[-1, -1, -α - β], !₂[1, -1, α - β], !₂[1, 1, α - β + t],
    !₂[-1, 1, α + β + t], !₂[-1, -1, -α + β + t], !₂[1, -1, -α - β + t]}

/-- Goldberg's 6-IV-0 (truncated square prism, 11 edges): one twist segment with `t = 2 α` -/
def goldberg6IV0 (α β : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 1, α + β], !₂[-1, 1, -α + β], !₂[-1, -1, -α - β], !₂[1, -1, α - β], !₂[1, 1, 3 * α - β],
    !₂[-1, 1, 3 * α + β], !₂[-1, -1, α + β]}

/-- Goldberg's 6-V-1 (truncated square prism, 12 edges): two twist segments -/
def goldberg6V1 (α β t : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 1, α + β], !₂[-1, 1, -α + β], !₂[-1, -1, -α - β], !₂[1, -1, α - β],
    !₂[1, 1, -α - β + 2 * t], !₂[-1, 1, α - β + 2 * t], !₂[-1, -1, α + β + 2 * t], !₂[1, -1, -α + β + 2 * t]}

/-- Goldberg's 6-V-0 (truncated square prism, 11 edges): two twist segments with `t = α + β` -/
def goldberg6V0 (α β : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 1, α + β], !₂[-1, 1, -α + β], !₂[-1, -1, -α - β], !₂[1, -1, α - β],
    !₂[-1, 1, 3 * α + β], !₂[-1, -1, 3 * α + 3 * β], !₂[1, -1, α + 3 * β]}

/-- Goldberg's 6-XVIII (truncated pentagonal prism, 12 edges, 1/2 of a prism): the prism with lateral vector
`(dx, 0, L)` over the house pentagon `(w, 0)`, `(w, b)`, `(0, b + c)`, `(-w, b)`, `(-w, 0)`, halved through its 2-fold axis (the
line `x = dx / 2`, `z = L / 2`) by the plane through the wall edge `x = -w` of the bottom pentagon and the wall edge
`x = dx + w` of the top pentagon; the part containing the bottom pentagon -/
def goldberg6XVIII (w b c L dx : ℝ) : Set Space :=
  convexHull ℝ {!₂[w, 0, 0], !₂[dx + w, 0, L], !₂[-w, 0, 0], !₂[w, b, 0], !₂[dx + w, b, L], !₂[-w, b, 0],
    !₂[0, b + c, 0], !₂[dx / 2, b + c, L / 2]}

/-- Goldberg's 6-VI (double triangular pyramid, 1/4 of a cube) -/
def goldberg6VI : Set Space :=
  convexHull ℝ {!₂[1, 1, 1], !₂[-1, 1, 1], !₂[1, -1, 1], !₂[1, 1, -1], !₂[0, 0, 0]}

/-- Goldberg's 6-VII (ungulated quadrilateral prism, 1/6 of the rhombohedron with edge vectors `(r, s, s)`,
`(s, r, s)`, `(s, s, r)`) -/
def goldberg6VII (r s : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[s, r, s], !₂[r, s, s], !₂[r + s / 2, r / 2 + s, 3 * s / 2],
    !₂[r / 2 + s, r + s / 2, 3 * s / 2], !₂[r + s / 2, r / 4 + 5 * s / 4, r / 4 + 5 * s / 4],
    !₂[r / 4 + 5 * s / 4, r + s / 2, r / 4 + 5 * s / 4], !₂[r / 2 + s, r / 2 + s, r / 2 + s]}

/-- Goldberg's 6-X (ungulated quadrilateral pyramid, 1/3 of a rhombohedron): the rhombohedron with edge vectors
`(r, s, s)`, `(s, r, s)`, `(s, s, r)` cut by three half-planes at 120 degrees about its 3-fold axis, the first through
the direction `d = (1, a, -1 - a)` (coefficients in the parent's edge basis `(r, s, s)`, `(s, r, s)`, `(s, s, r)`; in ambient coordinates the half-plane
runs along `(r - s) (1, a, -1 - a)`) -/
def goldberg6X (r s a : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[s, r, s], !₂[r + s, r + s, 2 * s],
    !₂[(a * r + 2 * a * s + 2 * r + s) / (a + 2), (2 * a * r + a * s + r + 2 * s) / (a + 2), 3 * s * (a + 1) / (a + 2)],
    !₂[r + 2 * s, r + 2 * s, r + 2 * s],
    !₂[3 * s * (a + 1) / (a + 2), (a * r + 2 * a * s + 2 * r + s) / (a + 2), (2 * a * r + a * s + r + 2 * s) / (a + 2)]}

/-- Goldberg's 6-VIII (ungulated quadrilateral pyramid, 1/6 of a rhombohedron): the half of the rhombohedron with edge
vectors `(r, s, s)`, `(s, r, s)`, `(s, s, r)` at its 3-fold vertex `0` cut by three half-planes about the axis, the
first through `d = (1, a, -1 - a)` (coefficients in the parent's edge basis `(r, s, s)`, `(s, r, s)`, `(s, s, r)`; in ambient coordinates the half-plane
runs along `(r - s) (1, a, -1 - a)`) -/
def goldberg6VIII (r s a : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[s, r, s], !₂[r / 2 + s, r + s / 2, 3 * s / 2],
    !₂[(a * r / 2 + a * s + r + s / 2) / (a + 1), (a * r + a * s / 2 + r / 2 + s) / (a + 1), 3 * s / 2],
    !₂[3 * s / 2, r + s / 2, r / 2 + s],
    !₂[3 * s / 2, (a * r / 2 + a * s + r + s / 2) / (a + 1), (a * r + a * s / 2 + r / 2 + s) / (a + 1)],
    !₂[r / 2 + s, r / 2 + s, r / 2 + s]}

/-- Goldberg's 6-IX (double triangular pyramid, 1/12 of a cube) -/
def goldberg6IX : Set Space :=
  convexHull ℝ {!₂[1, 1, 1], !₂[1, 1, -1], !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 0]}

/-- Goldberg's 6-XI (double triangular pyramid, 1/4 of the space-filling octahedron): the double pyramid over the
square `[-1, 1]²` with apexes `(0, 0, ±1)` cut by the two perpendicular planes through its axis with directions
`(1, m)` and `(-m, 1)` -/
def goldberg6XI (m : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 1, 0], !₂[1, m, 0], !₂[0, 0, 1], !₂[0, 0, -1], !₂[-m, 1, 0]}

/-- Goldberg's 6-XII (truncated quadrilateral pyramid, 1/24 of a truncated octahedron) -/
def goldberg6XII : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, 1, 2], !₂[0, 0, 2], !₂[1, 1, 1], !₂[-1, 1, 1], !₂[1 / 2, 1 / 2, 2],
    !₂[-1 / 2, 1 / 2, 2], !₂[0, 3 / 2, 3 / 2]}

/-- Goldberg's 6-XIII as his text names it (ungulated quadrilateral pyramid, 1/12 of the 16-faced space-filler; the
piece whose half-planes cut the small triangles, 12 edges); his drawings (1977, p. 102) give this symbol to the 11-edge
piece and 6-XIV to this one -/
def goldberg6XIII : Set Space :=
  convexHull ℝ {!₂[1 / 2, 3 / 2, -1 / 2], !₂[-1 / 2, 3 / 2, 1 / 2], !₂[1, 1, -1 / 2], !₂[-1 / 2, 1, 1],
    !₂[1 / 2, 1 / 2, 1 / 2], !₂[1, 1, -1], !₂[-1, 1, 1], !₂[0, 0, 0]}

/-- Goldberg's 6-XIV as his text names it (ungulated quadrilateral pyramid, 11 edges, 1/12 of the 16-faced
space-filler; his drawings, 1977 p. 102, give this symbol to the 12-edge piece and 6-XIII to this one): the seven-faced
part over one hexagon cut by half-planes from `d = (-1, 1 + a, -a)` not cutting the small triangles (`d` in the
edge basis of the parent rhombohedron `(-1, 1, 1)`, `(1, -1, 1)`, `(1, 1, -1)`, before the swap of `y` and `z`; in the
coordinates below the first half-plane passes through the corner `(3/2, a + 1/2, -a - 1/2)`) -/
def goldberg6XIV (a : ℝ) : Set Space :=
  convexHull ℝ {!₂[3 / 2, 1 / 2, -1 / 2], !₂[3 / 2, a + 1 / 2, -a - 1 / 2], !₂[1 / 2, 3 / 2, -1 / 2],
    !₂[-a - 1 / 2, 3 / 2, a + 1 / 2], !₂[1 / 2, 1 / 2, 1 / 2], !₂[1, 1, -1], !₂[0, 0, 0]}

/-- Goldberg's 6-XV (doubly truncated prism, 1/2 of 5-XII): 5-XII cut through its axis Y-Y by the plane meeting the
line of `CF` at height `ζ` (`A = (0, 0, 0)`, `B = (1, 0, a)`, `C = (1/2, √3/2, 2a)` the lower corners of `goldberg5XII a h`
and `D, E, F` the corners above them; Y-Y the 2-fold axis through the midpoint of `AD`; the part containing `A`, `C`, `F`); each corner `(u, v, z)` of the equilateral-prism frame is written as
`(u + v/2, √3/2 · v, z)` -/
def goldberg6XV (a h ζ : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, 0, (3 * a + h) / 2], !₂[1 / 2, √3 / 2, 2 * a], !₂[1 / 2, √3 / 2, 2 * a + h],
    !₂[(3 * a + h) / (2 * ζ - a - h) / 2, √3 / 2 * ((3 * a + h) / (2 * ζ - a - h)),
      (3 * a + h) / (2 * ζ - a - h) * (2 * ζ - 2 * a - h)],
    !₂[(3 * a + h) / (2 * ζ - a - h), 0, a * ((3 * a + h) / (2 * ζ - a - h))],
    !₂[(2 * a - ζ) / (4 * a + h - 2 * ζ) + (2 * a + h - ζ) / (4 * a + h - 2 * ζ) / 2,
      √3 / 2 * ((2 * a + h - ζ) / (4 * a + h - 2 * ζ)), a * (6 * a + 2 * h - 3 * ζ) / (4 * a + h - 2 * ζ)],
    !₂[(2 * a + h - ζ) / (4 * a + h - 2 * ζ) + (2 * a - ζ) / (4 * a + h - 2 * ζ) / 2,
      √3 / 2 * ((2 * a - ζ) / (4 * a + h - 2 * ζ)),
      (a * (3 * a + h - ζ) + (a + h) * (3 * a + h - 2 * ζ)) / (4 * a + h - 2 * ζ)]}

/-- Goldberg's 6-XVI (double triangular pyramid, the clam) -/
def goldberg6XVI : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[1, 0, 0], !₂[0, 1, 1], !₂[0, 0, 1 / 2], !₂[0, 1 / 2, 0]}

/-- Goldberg's 6-XVII (ungulated quadrilateral pyramid, 1/2 of the clam): the clam cut through its axis by the plane
with normal `(1, t, -t)` -/
def goldberg6XVII (t : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 0, 0], !₂[0, 0, 0], !₂[t / (t + 2), 0, 1 / (t + 2)], !₂[0, 1 / 2, 0],
    !₂[-t / (t + 2), 1 / (t + 2), 0], !₂[0, 1, 1]}

/-- Goldberg's 6-XIX (ungulated triangular prism, 1/2 of a prism): the prism with lateral vector `(dx, 0, L)` over the
isosceles triangle `(±w, 0)`, `(0, c)`, cut through its axis by the plane meeting the ends at `x = -e` and `x = dx + e` -/
def goldberg6XIX (w c L dx e : ℝ) : Set Space :=
  convexHull ℝ {!₂[w, 0, 0], !₂[dx + w, 0, L], !₂[-e, 0, 0], !₂[dx + e, 0, L], !₂[0, c, 0], !₂[dx / 2, c, L / 2],
    !₂[dx + e, c * (w - e) / w, L], !₂[-e, c * (w - e) / w, 0]}

/-- Goldberg's 6-XX (double triangular pyramid, 1/2 of the diamond-seven) -/
def goldberg6XX : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[1, 0, 0], !₂[0, 0, 1], !₂[0, 1, 1], !₂[0, 1 / 2, 0]}

/-- 6-XX-0, rebuilt from the drawing and caption (no construction in Goldberg's text): 6-XX scaled by `lam` along `y`
(`lam = 1` is 6-XX); the end member `a = H` of 6-XX-1 (`goldberg6XX0_eq_image`) -/
def goldberg6XX0 (lam : ℝ) : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[1, 0, 0], !₂[0, 0, 1], !₂[0, lam, 1], !₂[0, lam / 2, 0]}

/-- Goldberg's 6-XXI (1980; frustum of a rhombic pyramid): one third of the seven-cube cluster, scaled by `lam`
along `x = y = z` -/
def goldberg6XXI (lam : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[2 * lam / 3 + 4 / 3, 2 * lam / 3 - 2 / 3, 2 * lam / 3 - 2 / 3],
    !₂[4 * lam / 3 + 2 / 3, 4 * lam / 3 + 2 / 3, 4 * lam / 3 - 4 / 3],
    !₂[2 * lam / 3 - 2 / 3, 2 * lam / 3 + 4 / 3, 2 * lam / 3 - 2 / 3], !₂[lam, lam, lam],
    !₂[4 * lam / 3 + 2 / 3, 4 * lam / 3 - 1 / 3, 4 * lam / 3 - 1 / 3],
    !₂[5 * lam / 3 + 1 / 3, 5 * lam / 3 + 1 / 3, 5 * lam / 3 - 2 / 3],
    !₂[4 * lam / 3 - 1 / 3, 4 * lam / 3 + 2 / 3, 4 * lam / 3 - 1 / 3]}

/-- Goldberg's 6-III cut beyond the wide face (1977 §3, named in the text, not in the table): the trapezoidal prism
of `goldberg6III1` cut through its axis by the plane `x = k y` with `k m ≥ X`, the part `x ≥ k y` (12 edges for
`k m > X`; for `k m = X` the plane passes through the diagonal of the wide face, two corners coincide and the piece
has 11 edges) -/
def goldberg6IIIWide (X x₀ H m k : ℝ) : Set Space :=
  convexHull ℝ {!₂[x₀, -m, 0], !₂[-x₀, -m, 0], !₂[-X, -m, H], !₂[X, -m, H], !₂[x₀, x₀ / k, 0], !₂[-x₀, -(x₀ / k), 0],
    !₂[-X, -(X / k), H], !₂[X, X / k, H]}

/-- Goldberg's 6-VIII for `a < -1`: the same cut as `goldberg6VIII r s a` (first half-plane through
`d = (1, a, -1 - a)`, the part from it to its turn by 120 degrees); for `a < -1` the half-planes meet other faces, and
the corners are these (the corner formula of `goldberg6VIII` holds for `a > 0` only) -/
def goldberg6VIIIneg (r s a : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[r, s, s], !₂[r + s / 2, r / 2 + s, 3 * s / 2],
    !₂[(a * r + a * s / 2 + r / 2 - s / 2) / a, (a * r / 2 + a * s - r / 2 + s / 2) / a, 3 * s / 2],
    !₂[r + s / 2, 3 * s / 2, r / 2 + s],
    !₂[(a * r / 2 + a * s - r / 2 + s / 2) / a, 3 * s / 2, (a * r + a * s / 2 + r / 2 - s / 2) / a],
    !₂[r / 2 + s, r / 2 + s, r / 2 + s]}

/-- Goldberg's 6-X in the arc `a > 1`: the same cut as `goldberg6X r s a` (first half-plane through
`d = (1, a, -1 - a)`, the part from it to its turn by 120 degrees), with the corners it has for `a > 1` -/
def goldberg6XA (r s a : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[s, r, s], !₂[2 * s, r + s, r + s],
    !₂[3 * s * (1 + a) / (1 + 2 * a), (2 * r + s + a * r + 2 * a * s) / (1 + 2 * a),
      (r + 2 * s + 2 * a * r + a * s) / (1 + 2 * a)],
    !₂[r + 2 * s, r + 2 * s, r + 2 * s],
    !₂[(2 * r + s + a * r + 2 * a * s) / (1 + 2 * a), (r + 2 * s + 2 * a * r + a * s) / (1 + 2 * a),
      3 * s * (1 + a) / (1 + 2 * a)]}

/-- Goldberg's 6-X in the arc `a < -2`: the same cut as `goldberg6X r s a`, with the corners it has for `a < -2` -/
def goldberg6XB (r s a : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[r, s, s], !₂[r + s, 2 * s, r + s],
    !₂[(-r + s + a * r + 2 * a * s) / (1 + 2 * a), 3 * a * s / (1 + 2 * a),
      (r - s + 2 * a * r + a * s) / (1 + 2 * a)],
    !₂[r + 2 * s, r + 2 * s, r + 2 * s],
    !₂[(r - s + 2 * a * r + a * s) / (1 + 2 * a), (-r + s + a * r + 2 * a * s) / (1 + 2 * a),
      3 * a * s / (1 + 2 * a)]}

/-- Goldberg's 6-X in the arc `-2 < a < -1/2`: the same cut as `goldberg6X r s a`, with the corners it has there -/
def goldberg6XC (r s a : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[r, s, s], !₂[r + s, r + s, 2 * s],
    !₂[(-r + s - 2 * a * r - a * s) / (1 - a), (r - s - a * r - 2 * a * s) / (1 - a), -(3 * a * s) / (1 - a)],
    !₂[r + 2 * s, r + 2 * s, r + 2 * s],
    !₂[(r - s - a * r - 2 * a * s) / (1 - a), -(3 * a * s) / (1 - a), (-r + s - 2 * a * r - a * s) / (1 - a)]}

/-- Goldberg's 6-XVII for `t < 0`: the clam cut through its axis by the plane with normal `(1, t, -t)`, the part on
the side of `(1, 0, 0)` (for `t < 0` the plane crosses the other two edges, and the corners are these) -/
def goldberg6XVIIneg (t : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 0, 0], !₂[0, 0, 0], !₂[-t / (2 - t), 1 / (2 - t), 0], !₂[0, 0, 1 / 2],
    !₂[t / (2 - t), 0, 1 / (2 - t)], !₂[0, 1, 1]}

/-! ## Faces, and the printed cells of Goldberg's table (paper #134, Theorem 2 and Proposition 6)

`faceNum P k` counts the proper faces of a convex set with exactly `k` extreme points; for a convex polyhedron,
`faceNum P 2` is its number of edges, `faceNum P k` (`k ≥ 3`) its number of faces with `k` corners, and
`(P.extremePoints ℝ).ncard` its number of vertices. `HexaCell` records one entry of Goldberg's 1977 table at the
representative member of the paper's Table 4, with the printed number of edges and the face type fixed by the printed
name; `hexaTable` holds the twenty-six rebuilt entries as printed (6-XXI from 1980). -/

/-- **the number of proper faces of `P` with exactly `k` corners**: the exposed subsets `F` of `P` (the points of `P`
where some continuous linear functional takes its largest value over `P`), other than `P`, that contain exactly `k`
extreme points of `P` -/
noncomputable def faceNum (P : Set Space) (k : ℕ) : ℕ :=
  {F : Set Space | IsExposed ℝ P F ∧ F ≠ P ∧ (F ∩ P.extremePoints ℝ).ncard = k}.ncard

/-- **one entry of Goldberg's table**: the symbol, the piece (at the representative member), the printed number of
edges, and the face type of the printed name (`4`: "quadrilateral prism", six quadrilaterals; `3`: "double triangular
pyramid", six triangles; `0`: the name fixes no type) -/
structure HexaCell where
  sym : String
  piece : Set Space
  edges : ℕ
  faceType : ℕ

/-- **what the cells of an entry say**: the piece has the printed number of edges, four fewer vertices (1977, p. 99:
"the number of vertices is always four less than the number of edges"), six faces, and six faces of the type of the
name -/
def HexaCell.holds (c : HexaCell) : Prop :=
  faceNum c.piece 2 = c.edges ∧ (c.piece.extremePoints ℝ).ncard + 4 = c.edges ∧
    ∑ k ∈ Finset.Icc 3 8, faceNum c.piece k = 6 ∧ (c.faceType = 0 ∨ faceNum c.piece c.faceType = 6)

/-- **Goldberg's table as printed** (1977, pp. 100–103; 6-XXI: 1980), at the representatives of the paper's Table 4;
6-XX-0 rebuilt from the drawing, with Goldberg's caption -/
def hexaTable : List HexaCell :=
  [⟨"6-I", goldberg6I 4 5 3 1 2 1 1 3, 12, 4⟩, ⟨"6-II-1", goldberg6II1 2 1 (1 / 4) 3, 12, 0⟩,
    ⟨"6-II-0", goldberg6II0 2 1 (1 / 4), 11, 0⟩, ⟨"6-III-1", goldberg6III1 3 2 2 2 (1 / 2), 12, 0⟩,
    ⟨"6-III-0", goldberg6III0 3 2 2 2, 11, 0⟩, ⟨"6-IV-1", goldberg6IV1 (1 / 2) (1 / 4) 2, 12, 0⟩,
    ⟨"6-IV-0", goldberg6IV0 (1 / 2) (1 / 4), 11, 0⟩, ⟨"6-V-1", goldberg6V1 (1 / 2) (1 / 4) 2, 12, 0⟩,
    ⟨"6-V-0", goldberg6V0 (1 / 2) (1 / 4), 11, 0⟩, ⟨"6-VI", goldberg6VI, 9, 3⟩, ⟨"6-VII", goldberg6VII 3 1, 12, 0⟩,
    ⟨"6-VIII", goldberg6VIII 3 1 1, 11, 0⟩, ⟨"6-IX", goldberg6IX, 9, 3⟩, ⟨"6-X", goldberg6X 2 0 (1 / 3), 10, 0⟩,
    ⟨"6-XI", goldberg6XI (1 / 3), 9, 3⟩, ⟨"6-XII", goldberg6XII, 12, 0⟩, ⟨"6-XIII", goldberg6XIII, 12, 0⟩,
    ⟨"6-XIV", goldberg6XIV (-1 / 2), 12, 0⟩, ⟨"6-XV", goldberg6XV (1 / 2) 1 3, 12, 0⟩, ⟨"6-XVI", goldberg6XVI, 9, 3⟩,
    ⟨"6-XVII", goldberg6XVII 1, 10, 0⟩, ⟨"6-XVIII", goldberg6XVIII 1 1 1 3 0, 12, 0⟩,
    ⟨"6-XIX", goldberg6XIX 1 2 2 0 (1 / 2), 12, 0⟩, ⟨"6-XX", goldberg6XX, 9, 3⟩, ⟨"6-XX-0", goldberg6XX0 2, 9, 3⟩,
    ⟨"6-XXI", goldberg6XXI 1, 12, 0⟩]


/-- **the part of the cube in Goldberg's §4 (1977, p. 104)**, as written: "a vertex of the cube, the three vertices
at the other ends of the face diagonals, and the center of the cube" (the cube `[-1, 1]³`, the vertex `(1, 1, 1)`) -/
def cubeDiagonalPart : Set Space :=
  convexHull ℝ {!₂[1, 1, 1], !₂[-1, -1, 1], !₂[-1, 1, -1], !₂[1, -1, -1], !₂[0, 0, 0]}

/-- **the part of the truncated octahedron in Goldberg's §6 (1977, p. 105)**, as written: "the center and a vertex
of the truncated octahedron, and the centers of the faces adjacent to this vertex" (the truncated octahedron with the
corners `(0, ±1, ±2)` and their permutations, the vertex `(0, 1, 2)`) -/
def truncOctPart : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, 1, 2], !₂[0, 0, 2], !₂[1, 1, 1], !₂[-1, 1, 1]}

/-- the truncated octahedron: the permutations of `(0, ±1, ±2)` -/
def truncOct : Set Space :=
  convexHull ℝ {!₂[-2, -1, 0], !₂[-2, 0, -1], !₂[-2, 0, 1], !₂[-2, 1, 0], !₂[-1, -2, 0], !₂[-1, 0, -2], !₂[-1, 0, 2],
    !₂[-1, 2, 0], !₂[0, -2, -1], !₂[0, -2, 1], !₂[0, -1, -2], !₂[0, -1, 2], !₂[0, 1, -2], !₂[0, 1, 2],
    !₂[0, 2, -1], !₂[0, 2, 1], !₂[1, -2, 0], !₂[1, 0, -2], !₂[1, 0, 2], !₂[1, 2, 0], !₂[2, -1, 0],
    !₂[2, 0, -1], !₂[2, 0, 1], !₂[2, 1, 0]}

/-- **Goldberg's fractions at the representatives of Table 4**: the entry, the piece, his count `n` and the parent of
which the piece is `1/n` (1977, pp. 100–103), for the entries whose parent is a convex solid other than 5-XII and the
clam (6-XV and 6-XVII are halves for every member). Each parent is given by its corners, as placed by the study's
certificate -/
def hexaParents : List (String × Set Space × ℕ × Set Space) := [
  -- 6-II-1: the rhombic prism with parallel ends (a parallelepiped)
  ("6-II-1", goldberg6II1 2 1 (1 / 4) 3, 2,
    convexHull ℝ {!₂[-2, 0, -(1 / 2)], !₂[-2, 0, 11 / 2], !₂[0, -1, 0], !₂[0, -1, 6], !₂[0, 1, 0], !₂[0, 1, 6],
      !₂[2, 0, 1 / 2], !₂[2, 0, 13 / 2]}),
  -- 6-II-0: the rhombic prism with parallel ends (a parallelepiped)
  ("6-II-0", goldberg6II0 2 1 (1 / 4), 2,
    convexHull ℝ {!₂[-2, 0, -(1 / 2)], !₂[-2, 0, 3 / 2], !₂[0, -1, 0], !₂[0, -1, 2], !₂[0, 1, 0], !₂[0, 1, 2],
      !₂[2, 0, 1 / 2], !₂[2, 0, 5 / 2]}),
  -- 6-III-1: the isosceles trapezoidal prism
  ("6-III-1", goldberg6III1 3 2 2 2 (1 / 2), 2,
    convexHull ℝ {!₂[-3, -2, 2], !₂[-3, 2, 2], !₂[-2, -2, 0], !₂[-2, 2, 0], !₂[2, -2, 0], !₂[2, 2, 0], !₂[3, -2, 2],
      !₂[3, 2, 2]}),
  -- 6-III-0: the isosceles trapezoidal prism
  ("6-III-0", goldberg6III0 3 2 2 2, 2,
    convexHull ℝ {!₂[-3, -2, 2], !₂[-3, 2, 2], !₂[-2, -2, 0], !₂[-2, 2, 0], !₂[2, -2, 0], !₂[2, 2, 0], !₂[3, -2, 2],
      !₂[3, 2, 2]}),
  -- 6-IV-1: the square prism segment between a cut and its image four twists on
  ("6-IV-1", goldberg6IV1 (1 / 2) (1 / 4) 2, 4,
    convexHull ℝ {!₂[-1, -1, -(3 / 4)], !₂[-1, -1, 29 / 4], !₂[-1, 1, -(1 / 4)], !₂[-1, 1, 31 / 4], !₂[1, -1, 1 / 4],
      !₂[1, -1, 33 / 4], !₂[1, 1, 3 / 4], !₂[1, 1, 35 / 4]}),
  -- 6-IV-0: the square prism segment between a cut and its image four twists on
  ("6-IV-0", goldberg6IV0 (1 / 2) (1 / 4), 4,
    convexHull ℝ {!₂[-1, -1, -(3 / 4)], !₂[-1, -1, 13 / 4], !₂[-1, 1, -(1 / 4)], !₂[-1, 1, 15 / 4], !₂[1, -1, 1 / 4],
      !₂[1, -1, 17 / 4], !₂[1, 1, 3 / 4], !₂[1, 1, 19 / 4]}),
  -- 6-V-1: the square prism segment between a cut and its image two twists on
  ("6-V-1", goldberg6V1 (1 / 2) (1 / 4) 2, 2,
    convexHull ℝ {!₂[-1, -1, -(3 / 4)], !₂[-1, -1, 29 / 4], !₂[-1, 1, -(1 / 4)], !₂[-1, 1, 31 / 4], !₂[1, -1, 1 / 4],
      !₂[1, -1, 33 / 4], !₂[1, 1, 3 / 4], !₂[1, 1, 35 / 4]}),
  -- 6-V-0: the square prism segment between a cut and its image two twists on
  ("6-V-0", goldberg6V0 (1 / 2) (1 / 4), 2,
    convexHull ℝ {!₂[-1, -1, -(3 / 4)], !₂[-1, -1, 9 / 4], !₂[-1, 1, -(1 / 4)], !₂[-1, 1, 11 / 4], !₂[1, -1, 1 / 4],
      !₂[1, -1, 13 / 4], !₂[1, 1, 3 / 4], !₂[1, 1, 15 / 4]}),
  -- 6-VI: the cube
  ("6-VI", goldberg6VI, 4,
    convexHull ℝ {!₂[-1, -1, -1], !₂[-1, -1, 1], !₂[-1, 1, -1], !₂[-1, 1, 1], !₂[1, -1, -1], !₂[1, -1, 1],
      !₂[1, 1, -1], !₂[1, 1, 1]}),
  -- 6-VII: the rhombohedron
  ("6-VII", goldberg6VII 3 1, 6,
    convexHull ℝ {!₂[0, 0, 0], !₂[1, 1, 3], !₂[1, 3, 1], !₂[2, 4, 4], !₂[3, 1, 1], !₂[4, 2, 4], !₂[4, 4, 2],
      !₂[5, 5, 5]}),
  -- 6-VIII: the rhombohedron
  ("6-VIII", goldberg6VIII 3 1 1, 6,
    convexHull ℝ {!₂[0, 0, 0], !₂[1, 1, 3], !₂[1, 3, 1], !₂[2, 4, 4], !₂[3, 1, 1], !₂[4, 2, 4], !₂[4, 4, 2],
      !₂[5, 5, 5]}),
  -- 6-IX: the cube
  ("6-IX", goldberg6IX, 12,
    convexHull ℝ {!₂[-1, -1, -1], !₂[-1, -1, 1], !₂[-1, 1, -1], !₂[-1, 1, 1], !₂[1, -1, -1], !₂[1, -1, 1],
      !₂[1, 1, -1], !₂[1, 1, 1]}),
  -- 6-X: the cube
  ("6-X", goldberg6X 2 0 (1 / 3), 3,
    convexHull ℝ {!₂[0, 0, 0], !₂[0, 0, 2], !₂[0, 2, 0], !₂[0, 2, 2], !₂[2, 0, 0], !₂[2, 0, 2], !₂[2, 2, 0],
      !₂[2, 2, 2]}),
  -- 6-XI: the double pyramid of two cube pyramids (the space-filling octahedron)
  ("6-XI", goldberg6XI (1 / 3), 4,
    convexHull ℝ {!₂[-1, -1, 0], !₂[-1, 1, 0], !₂[0, 0, -1], !₂[0, 0, 1], !₂[1, -1, 0], !₂[1, 1, 0]}),
  -- 6-XII: the truncated octahedron
  ("6-XII", goldberg6XII, 24,
    truncOct),
  -- 6-XIII: the sixteen-faced space-filler
  ("6-XIII", goldberg6XIII, 12,
    convexHull ℝ {!₂[-(3 / 2), -(1 / 2), -(1 / 2)], !₂[-(3 / 2), 1 / 2, 1 / 2], !₂[-1, -1, -1], !₂[-1, 1, 1],
      !₂[-(1 / 2), -(3 / 2), -(1 / 2)], !₂[-(1 / 2), -(1 / 2), -(3 / 2)], !₂[-(1 / 2), 1 / 2, 3 / 2],
      !₂[-(1 / 2), 3 / 2, 1 / 2], !₂[1 / 2, -(3 / 2), 1 / 2], !₂[1 / 2, -(1 / 2), 3 / 2],
      !₂[1 / 2, 1 / 2, -(3 / 2)], !₂[1 / 2, 3 / 2, -(1 / 2)], !₂[1, -1, 1], !₂[1, 1, -1],
      !₂[3 / 2, -(1 / 2), 1 / 2], !₂[3 / 2, 1 / 2, -(1 / 2)]}),
  -- 6-XIV: the sixteen-faced space-filler
  ("6-XIV", goldberg6XIV (-1 / 2), 12,
    convexHull ℝ {!₂[-(3 / 2), -(1 / 2), -(1 / 2)], !₂[-(3 / 2), 1 / 2, 1 / 2], !₂[-1, -1, -1], !₂[-1, 1, 1],
      !₂[-(1 / 2), -(3 / 2), -(1 / 2)], !₂[-(1 / 2), -(1 / 2), -(3 / 2)], !₂[-(1 / 2), 1 / 2, 3 / 2],
      !₂[-(1 / 2), 3 / 2, 1 / 2], !₂[1 / 2, -(3 / 2), 1 / 2], !₂[1 / 2, -(1 / 2), 3 / 2],
      !₂[1 / 2, 1 / 2, -(3 / 2)], !₂[1 / 2, 3 / 2, -(1 / 2)], !₂[1, -1, 1], !₂[1, 1, -1],
      !₂[3 / 2, -(1 / 2), 1 / 2], !₂[3 / 2, 1 / 2, -(1 / 2)]}),
  -- 6-XVIII: the pentagonal prism
  ("6-XVIII", goldberg6XVIII 1 1 1 3 0, 2,
    convexHull ℝ {!₂[-1, 0, 0], !₂[-1, 0, 3], !₂[-1, 1, 0], !₂[-1, 1, 3], !₂[0, 2, 0], !₂[0, 2, 3], !₂[1, 0, 0],
      !₂[1, 0, 3], !₂[1, 1, 0], !₂[1, 1, 3]}),
  -- 6-XIX: the prism of isosceles triangular section
  ("6-XIX", goldberg6XIX 1 2 2 0 (1 / 2), 2,
    convexHull ℝ {!₂[-1, 0, 0], !₂[-1, 0, 2], !₂[0, 2, 0], !₂[0, 2, 2], !₂[1, 0, 0], !₂[1, 0, 2]}),
  -- 6-XX: the diamond-seven
  ("6-XX", goldberg6XX, 2,
    convexHull ℝ {!₂[1, 2, 0], !₂[2, 1, 1], !₂[2, 3 / 2, 0], !₂[2, 5 / 2, 0], !₂[2, 3, 1], !₂[3, 2, 0]})
]

/-- **Goldberg's seven-cube cluster** (1980, p. 377): "a cube of edge 2 less one corner cube", here the cube
`[0, 2]³` less the corner cube at `(2, 2, 2)` (the points with all three coordinates greater than `1` left out) -/
def sevenCubeCluster : Set Space :=
  {z | (∀ i, 0 ≤ z i ∧ z i ≤ 2) ∧ (z 0 ≤ 1 ∨ z 1 ≤ 1 ∨ z 2 ≤ 1)}

/-- Goldberg's 6-XX-1 (1977 p. 103), rebuilt from the drawing and caption (no construction in the text): in the
square prism `[0,1]² × [0,H]`, corners `(0,0,H)`, `(1,0,H)`, `(0,1,H)`, `(0,0,H-a)`, `(1,0,a)`, `(0,1,a)` and the centre
`(1/2,1/2,H/2)`; range `H > 0`, `H/2 ≤ a ≤ H` -/
def goldberg6XX1 (a H : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, H], !₂[1, 0, H], !₂[0, 1, H], !₂[0, 0, H - a], !₂[1, 0, a], !₂[0, 1, a],
    !₂[1 / 2, 1 / 2, H / 2]}

/-- Goldberg's 6-XX-2 (1977 p. 103), rebuilt from the drawing and caption (no construction in the text): corners
`B = (0,0,0)`, `L = (1,0,-k)`, `R = (0,1,k)`, `A = (0,0,k+h)`, `L' = (1,0,k)`, `D = (1/2,1/2,k+h/2)`; range `k, h > 0` -/
def goldberg6XX2 (k h : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, -k], !₂[0, 1, k], !₂[0, 0, h + k], !₂[1, 0, k], !₂[1 / 2, 1 / 2, h / 2 + k]}

/-- the functional `p ↦ n · p` -/
def ndot (n : Fin 3 → ℝ) (p : Space) : ℝ := n 0 * p 0 + n 1 * p 1 + n 2 * p 2

/-- `P` is the intersection of `k` closed half-spaces (trivial ones allowed): a convex polyhedron with exactly `k`
faces is `IsInter k` and not `IsInter (k - 1)` -/
def IsInter (k : ℕ) (P : Set Space) : Prop :=
  ∃ (n : Fin k → Fin 3 → ℝ) (c : Fin k → ℝ), P = {p | ∀ i, ndot (n i) p ≤ c i}

/-- the cuts of 6-VII/6-VIII and 6-XIII/6-XIV (Goldberg 1977 §4, §7), in the edge basis of the rhombohedron: the half
cube `0 ≤ x, y, z ≤ 1`, `x + y + z ≤ 3/2` between the half-plane through the axis `x = y = z` along `d = (1, a, -1 - a)`
and its turn by 120 degrees -/
def cutPiece (a : ℝ) : Set Space :=
  {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ p 0 ≤ 1 ∧ p 1 ≤ 1 ∧ p 2 ≤ 1 ∧ p 0 + p 1 + p 2 ≤ 3 / 2 ∧
    0 ≤ (-1 - 2 * a) * p 0 + (2 + a) * p 1 + (a - 1) * p 2 ∧
    (a - 1) * p 0 + (-1 - 2 * a) * p 1 + (2 + a) * p 2 ≤ 0}

/-- the same cut in the rhombohedron with edge vectors `(r, s, s)`, `(s, r, s)`, `(s, s, r)` -/
def rhombCut (r s a : ℝ) : Set Space :=
  (fun p : Space => !₂[r * p 0 + s * p 1 + s * p 2, s * p 0 + r * p 1 + s * p 2, s * p 0 + s * p 1 + r * p 2]) ''
    cutPiece a

end GoldbergRevisited
/-! ## The Dehn invariant (paper #134, Proposition 6): `DehnCanon.dehnSet P`, in `ℝ ⊗[ℚ] (ℝ / ℚπ)`, the sum over the angle
classes `θ` of (length of the set of edge points of `P` with dihedral angle class `θ`) `⊗ θ`. Definitions of DICTO's entry on
Hilbert's third problem (dehn-canon-lean, PALOMAR-2026-11-20-000003), each copied unchanged; there `dehnSet_eq_edge_sum`
proves that for a convex polytope with interior points this is the sum over the edges of length `⊗` dihedral angle. -/
namespace DehnCanon
section
open Real TensorProduct
/-- The rational multiples of π, a ℚ-subspace of ℝ. -/ noncomputable def ratPi : Submodule ℚ ℝ := Submodule.span ℚ {π}
/-- Angles modulo rational multiples of π. -/ abbrev Angle := ℝ ⧸ ratPi
/-- Where Dehn invariants live. -/ abbrev DehnSpace := ℝ ⊗[ℚ] Angle
end
section
open scoped RealInnerProductSpace
open Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- The solution set of a system of linear inequalities `⟪a i, x⟫ ≤ b i`. -/ def sol {ι : Type} (a : ι → E) (b : ι → ℝ) : Set E := {x | ∀ i, ⟪a i, x⟫ ≤ b i}
/-- A convex polytope: a bounded intersection of finitely many closed half-spaces. -/ def IsPoly (P : Set E) : Prop :=
  Bornology.IsBounded P ∧ ∃ (ι : Type) (_ : Fintype ι) (a : ι → E) (b : ι → ℝ), P = sol a b
end
section
open scoped RealInnerProductSpace
open Set MeasureTheory Module TensorProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
/-- The cone of directions that stay in `P` near the point `x` of `P` (empty when `x ∉ P`). -/ def tcone (P : Set E) (x : E) : Set E := {v | x ∈ P ∧ ∃ t : ℝ, 0 < t ∧ x + t • v ∈ P}
/-- The span of the directions `v` of a cone for which `-v` is in the cone too. -/ def linSpace (T : Set E) : Submodule ℝ E := Submodule.span ℝ {v | v ∈ T ∧ -v ∈ T}
/-- The part of the cone `T` inside the open unit disc of the space perpendicular to `K`. -/ def wedgeSet (T : Set E) (K : Submodule ℝ E) : Set Kᗮ := {w | (w : E) ∈ T ∧ ‖w‖ < 1}
/-- The angle of the cone `T` around the line `K`: 2π × area(T ∩ unit disc of Kᗮ) / area(unit disc of Kᗮ). -/ noncomputable def wedgeAngle (T : Set E) (K : Submodule ℝ E) : ℝ :=
  2 * Real.pi * ((volume (wedgeSet T K)).toReal / (volume (Metric.ball (0 : Kᗮ) 1)).toReal)
/-- The angle class in ℝ/ℚπ of a cone: its angle around `linSpace` when that is a line, else 0. -/ noncomputable def theta (T : Set E) : Angle :=
  if finrank ℝ (linSpace T) = 1 then Submodule.Quotient.mk (wedgeAngle T (linSpace T)) else 0
/-- The dihedral angle class of the set `P` at the point `x` (0 unless `x` is an edge point). -/ noncomputable def edgeAngle (P : Set E) (x : E) : Angle := theta (tcone P x)
/-- **The Dehn invariant of a set**, in ℝ ⊗[ℚ] (ℝ/ℚπ): Σ over angle classes θ of length{edge points with class θ} ⊗ θ. -/ noncomputable def dehnSet (P : Set E) : DehnSpace :=
  ∑ᶠ θ : Angle, (μH[1] {x | edgeAngle P x = θ}).toReal ⊗ₜ[ℚ] θ
end
end DehnCanon
namespace GoldbergRevisited
open Set

end GoldbergRevisited
