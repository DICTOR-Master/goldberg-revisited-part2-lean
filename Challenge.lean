module

public import Mathlib

@[expose] public section

/-!
# Goldberg Revisited, Part II: all of Goldberg's space-filling hexahedra that can be rebuilt fill space, for all parameters in the stated ranges

**What "fills space" means here** (as in Part I). `IsTiling P g` (for a family `g : ι → Space ≃ᵃⁱ[ℝ] Space` of
isometries of Euclidean 3-space) says: `P` is a convex body (compact, convex, with non-empty interior); the index type
is countable; the copies `g i '' P` cover space; they have pairwise disjoint interiors; and they are locally finite.
`FillsSpace P` says that some such family exists.

**The pieces.** M. Goldberg, "On the space-filling hexahedra", Geom. Dedicata 6 (1977) 99–108 (table pp. 100–103), with
three entries from "Several new space-filling polyhedra", Geom. Dedicata 5 (1976) 517–523, and 6-XXI from "Some
overlooked convex polyhedral space-fillers", Geom. Dedicata 9 (1980) 375–379. Each piece is the convex hull of its
corners, rebuilt from Goldberg's constructions, each family with its free parameters (descriptions in the definitions
below and in `GoldbergRevisited/Statement.lean`). The text gives no construction for 6-XX-0, 6-XX-1 and 6-XX-2;
they are rebuilt from Goldberg's drawings and captions (Version 2): 6-XX-0 is the end member `a = H` of 6-XX-1, up to
a similarity (`goldberg6XX0_eq_image`, `goldberg6XX0_map_dist`). The definitions block also contains the Part I
definitions (the pentahedra), unchanged, because the Part II proofs use the Part I library (5-XII is the parent of
6-XV).

**Version 2: the members reached by mirror arguments** (paper, Section 3). `goldberg6VIIIneg` (6-VIII with `a < -1`),
`goldberg6XA`, `goldberg6XB`, `goldberg6XC` (6-X in the arcs `a > 1`, `a < -2`, `-2 < a < -1/2`) and `goldberg6XVIIneg`
(6-XVII with `t < 0`) are the same cuts as their parent definitions, with the corners they have in those ranges; 6-XI
with `m < 0` and 6-III-1 with `k < 0` keep their definitions. `goldberg6IIIWide` is the cut of the trapezoidal prism of
6-III beyond its wide face (`k m ≥ X`). `fillsSpace_isometry_image` is the one lemma the mirror arguments use.

**Version 3: Proposition 6, the counts and the fractions of Theorem 2.** `FillsSpaceDirect P`: some tiling by `P` in
which every isometry has determinant `1`; `Achiral P`: some isometry of determinant `-1` maps `P` onto itself.
`faceNum P k` counts the faces of `P` with `k` corners (edges for `k = 2`), and `hexaTable` lists Goldberg's printed cells (edges, face
type) at the representatives of Table 4. `FilledBy P n R`: `n` isometric copies of `P` with pairwise disjoint
interiors whose union is exactly `R` (Goldberg's "`P` is 1/n of `R`"); `hexaParents` lists the entries with their
counts and parents (each parent the hull of its corners), `sevenCubeCluster` is the seven-cube cluster of 6-XXI and
`truncOct` the truncated octahedron.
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
-- END DEFINITIONS


namespace Hexahedra

/-- **6-I: every prism over a convex quadrilateral fills space** -/
theorem goldberg6I_fillsSpace (b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃ : ℝ) (hb : 0 < b₁) (hc : 0 < c₂) (hd : 0 < d₂)
    (hC : 0 < (c₁ - b₁) * (d₂ - c₂) - c₂ * (d₁ - c₁)) (hD : 0 < c₁ * d₂ - c₂ * d₁) (he : e₃ ≠ 0) :
    FillsSpace (goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃) := by sorry
/-- **6-II-1 fills space** -/
theorem goldberg6II1_fillsSpace (p q s h : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (hh : 2 * (s * p) < h) :
    FillsSpace (goldberg6II1 p q s h) := by sorry
/-- **6-II-0 fills space** -/
theorem goldberg6II0_fillsSpace (p q s : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    FillsSpace (goldberg6II0 p q s) := by sorry
/-- **6-III-1 fills space** -/
theorem goldberg6III1_fillsSpace (X x₀ H m k : ℝ) (hx : 0 < x₀) (hX : x₀ < X) (hH : 0 < H) (hm : 0 < m) (hk : 0 ≤ k)
    (hkm : k * m < x₀) :
    FillsSpace (goldberg6III1 X x₀ H m k) := by sorry
/-- **6-III-0 fills space** -/
theorem goldberg6III0_fillsSpace (X x₀ H m : ℝ) (hx : 0 < x₀) (hX : x₀ < X) (hH : 0 < H) (hm : 0 < m) :
    FillsSpace (goldberg6III0 X x₀ H m) := by sorry
/-- **6-IV-1 fills space** -/
theorem goldberg6IV1_fillsSpace (α β t : ℝ) (ht : |α + β| + |α - β| < t) :
    FillsSpace (goldberg6IV1 α β t) := by sorry
/-- **6-IV-0 fills space** -/
theorem goldberg6IV0_fillsSpace (α β : ℝ) (hβ : 0 < β) (hαβ : β < α) :
    FillsSpace (goldberg6IV0 α β) := by sorry
/-- **6-V-1 fills space** -/
theorem goldberg6V1_fillsSpace (α β t : ℝ) (ht : |α| + |β| < t) :
    FillsSpace (goldberg6V1 α β t) := by sorry
/-- **6-V-0 fills space** -/
theorem goldberg6V0_fillsSpace (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    FillsSpace (goldberg6V0 α β) := by sorry
/-- **6-VI fills space** -/
theorem goldberg6VI_fillsSpace :
    FillsSpace (goldberg6VI) := by sorry
/-- **6-VII: for every nondegenerate trigonal rhombohedron (`r ≠ s`, `r + 2 s ≠ 0`), its specified one-sixth piece
`goldberg6VII r s` fills space** -/
theorem goldberg6VII_fillsSpace (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    FillsSpace (goldberg6VII r s) := by sorry
/-- **6-VIII fills space** -/
theorem goldberg6VIII_fillsSpace (r s a : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (ha : 0 < a) :
    FillsSpace (goldberg6VIII r s a) := by sorry
/-- **6-IX fills space** -/
theorem goldberg6IX_fillsSpace :
    FillsSpace (goldberg6IX) := by sorry
/-- **6-X fills space** -/
theorem goldberg6X_fillsSpace (r s a : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (ha0 : -1 / 2 < a) (ha1 : a < 1) :
    FillsSpace (goldberg6X r s a) := by sorry
/-- **6-XI fills space** -/
theorem goldberg6XI_fillsSpace (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m < 1) :
    FillsSpace (goldberg6XI m) := by sorry
/-- **6-XII fills space** -/
theorem goldberg6XII_fillsSpace :
    FillsSpace (goldberg6XII) := by sorry
/-- **6-XIII fills space** -/
theorem goldberg6XIII_fillsSpace :
    FillsSpace (goldberg6XIII) := by sorry
/-- **6-XIV fills space** -/
theorem goldberg6XIV_fillsSpace (a : ℝ) (ha0 : -1 < a) (ha1 : a < 0) :
    FillsSpace (goldberg6XIV a) := by sorry
/-- **6-XV fills space** -/
theorem goldberg6XV_fillsSpace (a h ζ : ℝ) (ha : 0 < a) (hh : 0 < h) (hζ : 2 * a + h < ζ) :
    FillsSpace (goldberg6XV a h ζ) := by sorry
/-- **6-XVI (the clam) fills space** -/
theorem goldberg6XVI_fillsSpace :
    FillsSpace (goldberg6XVI) := by sorry
/-- **6-XVII fills space** -/
theorem goldberg6XVII_fillsSpace (t : ℝ) (ht : 0 < t) :
    FillsSpace (goldberg6XVII t) := by sorry
/-- **6-XVIII fills space** -/
theorem goldberg6XVIII_fillsSpace (w b c L dx : ℝ) (hw : 0 < w) (hb : 0 < b) (hc : 0 < c) (hL : 0 < L) :
    FillsSpace (goldberg6XVIII w b c L dx) := by sorry
/-- **6-XIX fills space** -/
theorem goldberg6XIX_fillsSpace (w c L dx e : ℝ) (hw : 0 < w) (hc : 0 < c) (hL : 0 < L) (he : 0 < e) (hew : e < w) :
    FillsSpace (goldberg6XIX w c L dx e) := by sorry
/-- **6-XX fills space** -/
theorem goldberg6XX_fillsSpace :
    FillsSpace (goldberg6XX) := by sorry
/-- **6-XX-0 fills space** (rebuilt from the drawing and caption) -/
theorem goldberg6XX0_fillsSpace (lam : ℝ) (hl : 0 < lam) :
    FillsSpace (goldberg6XX0 lam) := by sorry
/-- **6-XXI (1980) fills space** -/
theorem goldberg6XXI_fillsSpace (lam : ℝ) (hl : 0 < lam) :
    FillsSpace (goldberg6XXI lam) := by sorry
/-- **the one lemma of the mirror arguments**: an isometric image (mirrors included) of a space-filler fills space -/
theorem fillsSpace_isometry_image (g : Space ≃ᵃⁱ[ℝ] Space) (P : Set Space) (hP : FillsSpace P) :
    FillsSpace (g '' P) := by sorry
/-- **6-III-1 with `k < 0` fills space** (the mirror image of the member `-k`) -/
theorem goldberg6III1_fillsSpace_neg (X x₀ H m k : ℝ) (hx : 0 < x₀) (hX : x₀ < X) (hH : 0 < H) (hm : 0 < m)
    (hk : k < 0) (hkm : -x₀ < k * m) :
    FillsSpace (goldberg6III1 X x₀ H m k) := by sorry
/-- **the cuts of 6-III beyond the wide face (`k m ≥ X`) fill space** -/
theorem goldberg6IIIWide_fillsSpace (X x₀ H m k : ℝ) (hx : 0 < x₀) (hX : x₀ < X) (hH : 0 < H) (hm : 0 < m)
    (hk : X ≤ k * m) :
    FillsSpace (goldberg6IIIWide X x₀ H m k) := by sorry
/-- **6-VIII with `a < -1` fills space** (the mirror image of the member `-1 - a`) -/
theorem goldberg6VIIIneg_fillsSpace (r s a : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (ha : a < -1) :
    FillsSpace (goldberg6VIIIneg r s a) := by sorry
/-- **6-X with `a > 1` fills space** (the mirror image of the member `1 / a`) -/
theorem goldberg6XA_fillsSpace (r s a : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (ha : 1 < a) :
    FillsSpace (goldberg6XA r s a) := by sorry
/-- **6-X with `a < -2` fills space** (a turn of the member `-1 / (1 + a)` about the 3-fold axis) -/
theorem goldberg6XB_fillsSpace (r s a : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (ha : a < -2) :
    FillsSpace (goldberg6XB r s a) := by sorry
/-- **6-X with `-2 < a < -1/2` fills space** (the mirror image of the member `-1 - a`) -/
theorem goldberg6XC_fillsSpace (r s a : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (ha0 : -2 < a) (ha1 : a < -1 / 2) :
    FillsSpace (goldberg6XC r s a) := by sorry
/-- **6-XI with `-1 < m < 0` fills space** (the mirror image of the member `-m`) -/
theorem goldberg6XI_fillsSpace_neg (m : ℝ) (hm0 : -1 < m) (hm1 : m < 0) :
    FillsSpace (goldberg6XI m) := by sorry
/-- **6-XVII with `t < 0` fills space** (the mirror image of the member `-t`) -/
theorem goldberg6XVIIneg_fillsSpace (t : ℝ) (ht : t < 0) :
    FillsSpace (goldberg6XVIIneg t) := by sorry

/-! ## Proposition 6: chirality and directly congruent copies; Theorem 2: Goldberg's table -/

/-- **6-I is chiral, and fills space by directly congruent copies** (the representative of Table 4) -/
theorem goldberg6I_direct :
    ¬ Achiral (goldberg6I 4 5 3 1 2 1 1 3) ∧ FillsSpaceDirect (goldberg6I 4 5 3 1 2 1 1 3) := by sorry
/-- **6-III-1 is chiral, and fills space by directly congruent copies** (the representative of Table 4) -/
theorem goldberg6III1_direct :
    ¬ Achiral (goldberg6III1 3 2 2 2 (1 / 2)) ∧ FillsSpaceDirect (goldberg6III1 3 2 2 2 (1 / 2)) := by sorry
/-- **6-III-0 is chiral, and fills space by directly congruent copies** (the representative of Table 4) -/
theorem goldberg6III0_direct :
    ¬ Achiral (goldberg6III0 3 2 2 2) ∧ FillsSpaceDirect (goldberg6III0 3 2 2 2) := by sorry
/-- **6-IV-1 is chiral, and fills space by directly congruent copies** (the representative of Table 4) -/
theorem goldberg6IV1_direct :
    ¬ Achiral (goldberg6IV1 (1 / 2) (1 / 4) 2) ∧ FillsSpaceDirect (goldberg6IV1 (1 / 2) (1 / 4) 2) := by sorry
/-- **6-IV-0 is chiral, and fills space by directly congruent copies** (the representative of Table 4) -/
theorem goldberg6IV0_direct :
    ¬ Achiral (goldberg6IV0 (1 / 2) (1 / 4)) ∧ FillsSpaceDirect (goldberg6IV0 (1 / 2) (1 / 4)) := by sorry
/-- **6-X is chiral, and fills space by directly congruent copies** (the representative of Table 4) -/
theorem goldberg6X_direct :
    ¬ Achiral (goldberg6X 2 0 (1 / 3)) ∧ FillsSpaceDirect (goldberg6X 2 0 (1 / 3)) := by sorry
/-- **6-XV is chiral, and fills space by directly congruent copies** (the representative of Table 4) -/
theorem goldberg6XV_direct :
    ¬ Achiral (goldberg6XV (1 / 2) 1 3) ∧ FillsSpaceDirect (goldberg6XV (1 / 2) 1 3) := by sorry
/-- **6-XVIII is chiral, and fills space by directly congruent copies** (the representative of Table 4) -/
theorem goldberg6XVIII_direct :
    ¬ Achiral (goldberg6XVIII 1 1 1 3 0) ∧ FillsSpaceDirect (goldberg6XVIII 1 1 1 3 0) := by sorry
/-- **6-XIX is chiral, and fills space by directly congruent copies** (the representative of Table 4) -/
theorem goldberg6XIX_direct :
    ¬ Achiral (goldberg6XIX 1 2 2 0 (1 / 2)) ∧ FillsSpaceDirect (goldberg6XIX 1 2 2 0 (1 / 2)) := by sorry
/-- **6-XVII is chiral (at `t = 1`), and every member fills space by directly congruent copies** -/
theorem goldberg6XVII_direct :
    ¬ Achiral (goldberg6XVII 1) ∧ ∀ t : ℝ, 0 < t → FillsSpaceDirect (goldberg6XVII t) := by sorry
/-- **6-II-1 is achiral, and fills space by directly congruent copies** -/
theorem goldberg6II1_direct (p q s h : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (hh : 2 * (s * p) < h) :
    Achiral (goldberg6II1 p q s h) ∧ FillsSpaceDirect (goldberg6II1 p q s h) := by sorry
/-- **6-II-0 is achiral, and fills space by directly congruent copies** -/
theorem goldberg6II0_direct (p q s : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    Achiral (goldberg6II0 p q s) ∧ FillsSpaceDirect (goldberg6II0 p q s) := by sorry
/-- **6-V-1 is achiral, and fills space by directly congruent copies** -/
theorem goldberg6V1_direct (α β t : ℝ) (ht : |α| + |β| < t) :
    Achiral (goldberg6V1 α β t) ∧ FillsSpaceDirect (goldberg6V1 α β t) := by sorry
/-- **6-V-0 is achiral, and fills space by directly congruent copies** -/
theorem goldberg6V0_direct (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    Achiral (goldberg6V0 α β) ∧ FillsSpaceDirect (goldberg6V0 α β) := by sorry
/-- **6-VI is achiral, and fills space by directly congruent copies** -/
theorem goldberg6VI_direct :
    Achiral (goldberg6VI) ∧ FillsSpaceDirect (goldberg6VI) := by sorry
/-- **6-VII is achiral, and fills space by directly congruent copies** -/
theorem goldberg6VII_direct (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    Achiral (goldberg6VII r s) ∧ FillsSpaceDirect (goldberg6VII r s) := by sorry
/-- **6-VIII is achiral, and fills space by directly congruent copies** (`a = 1`) -/
theorem goldberg6VIII_direct (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    Achiral (goldberg6VIII r s 1) ∧ FillsSpaceDirect (goldberg6VIII r s 1) := by sorry
/-- **6-IX is achiral, and fills space by directly congruent copies** -/
theorem goldberg6IX_direct :
    Achiral (goldberg6IX) ∧ FillsSpaceDirect (goldberg6IX) := by sorry
/-- **6-XI is achiral, and fills space by directly congruent copies** -/
theorem goldberg6XI_direct (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m < 1) :
    Achiral (goldberg6XI m) ∧ FillsSpaceDirect (goldberg6XI m) := by sorry
/-- **6-XII is achiral, and fills space by directly congruent copies** -/
theorem goldberg6XII_direct :
    Achiral (goldberg6XII) ∧ FillsSpaceDirect (goldberg6XII) := by sorry
/-- **6-XIII is achiral, and fills space by directly congruent copies** -/
theorem goldberg6XIII_direct :
    Achiral (goldberg6XIII) ∧ FillsSpaceDirect (goldberg6XIII) := by sorry
/-- **6-XIV is achiral, and fills space by directly congruent copies** (`a = -1/2`) -/
theorem goldberg6XIV_direct :
    Achiral (goldberg6XIV (-1 / 2)) ∧ FillsSpaceDirect (goldberg6XIV (-1 / 2)) := by sorry
/-- **6-XVI is achiral, and fills space by directly congruent copies** -/
theorem goldberg6XVI_direct :
    Achiral (goldberg6XVI) ∧ FillsSpaceDirect (goldberg6XVI) := by sorry
/-- **6-XX is achiral, and fills space by directly congruent copies** -/
theorem goldberg6XX_direct :
    Achiral (goldberg6XX) ∧ FillsSpaceDirect (goldberg6XX) := by sorry
/-- **6-XX-0 is achiral, and fills space by directly congruent copies** -/
theorem goldberg6XX0_direct (lam : ℝ) (hl : 0 < lam) :
    Achiral (goldberg6XX0 lam) ∧ FillsSpaceDirect (goldberg6XX0 lam) := by sorry
/-- **6-XXI is achiral, and fills space by directly congruent copies** -/
theorem goldberg6XXI_direct (lam : ℝ) (hl : 0 < lam) :
    Achiral (goldberg6XXI lam) ∧ FillsSpaceDirect (goldberg6XXI lam) := by sorry
/-- **Theorem 2, Goldberg's table**: every cell of every entry holds at the representative of Table 4 (the printed number of edges, four fewer vertices, six faces, the face type of the name), except the edge count of 6-XIV -/
theorem goldberg_table :
    ∀ c ∈ hexaTable, c.sym ≠ "6-XIV" → c.holds := by sorry
/-- **the correction of 6-XIV**: 11 edges and 7 vertices; the printed 12 fails -/
theorem goldberg6XIV_edges :
    HexaCell.holds ⟨"6-XIV", goldberg6XIV (-1 / 2), 11, 0⟩ ∧
      ∀ c ∈ hexaTable, c.sym = "6-XIV" → ¬ c.holds := by sorry
/-- **§3: the other two cases of the cut of the trapezoidal prism** (`k = X/m`: 11 edges; `k > X/m`: 12 edges) -/
theorem goldberg6III_cases :
    HexaCell.holds ⟨"6-III, k = X/m", goldberg6IIIWide 3 2 2 2 (3 / 2), 11, 0⟩ ∧
      HexaCell.holds ⟨"6-III, k > X/m", goldberg6IIIWide 3 2 2 2 3, 12, 0⟩ := by sorry
/-- **§4: the five points span a tetrahedron**: 4 corners, 6 edges, 4 faces -/
theorem cubeDiagonalPart_faces :
    (cubeDiagonalPart.extremePoints ℝ).ncard = 4 ∧ faceNum cubeDiagonalPart 2 = 6 ∧
      ∑ k ∈ Finset.Icc 3 8, faceNum cubeDiagonalPart k = 4 := by sorry
/-- **§6: the five points span a hexahedron with 9 edges**, not the 12 of the caption it is given for -/
theorem truncOctPart_edges :
    HexaCell.holds ⟨"§6", truncOctPart, 9, 0⟩ ∧ ¬ HexaCell.holds ⟨"§6", truncOctPart, 12, 0⟩ := by sorry
/-- **Goldberg's fractions** (Theorem 2): at the representatives of Table 4, `n` copies of each piece fill its parent,
for every row of `hexaParents` -/
theorem goldberg_fractions : ∀ r ∈ hexaParents, FilledBy r.2.1 r.2.2.1 r.2.2.2 := by sorry
/-- **6-XV is half of 5-XII**, for every member -/
theorem goldberg6XV_half {a h ζ : ℝ} (ha : 0 < a) (hh : 0 < h) (hζ : 2 * a + h < ζ) :
    FilledBy (goldberg6XV a h ζ) 2 (goldberg5XII a h) := by sorry
/-- **6-XVII is half of the clam 6-XVI**, for every member -/
theorem goldberg6XVII_half {t : ℝ} (ht : 0 < t) : FilledBy (goldberg6XVII t) 2 goldberg6XVI := by sorry
/-- **6-XXI is a third of the seven-cube cluster** (1980; at `λ = 1`) -/
theorem goldberg6XXI_third : FilledBy (goldberg6XXI 1) 3 sevenCubeCluster := by sorry
/-- **§6: the five points are not 1/24 of the truncated octahedron** (their solid has volume `1`, not `32/24`) -/
theorem truncOctPart_not_fraction : ¬ FilledBy truncOctPart 24 truncOct := by sorry
/-- **6-XI with `m` and `-m`**: `goldberg6XI m` is the mirror `x ↔ y` of `goldberg6XI (-m)` -/
theorem goldberg6XI_neg_image (m : ℝ) :
    goldberg6XI m = (fun p : Space => !₂[p 1, p 0, p 2]) '' goldberg6XI (-m) := by sorry
/-- **6-XVII with `t < 0` as an image**: `goldberg6XVIIneg t` is the mirror `y ↔ z` of `goldberg6XVII (-t)` -/
theorem goldberg6XVIIneg_image (t : ℝ) :
    goldberg6XVIIneg t = (fun p : Space => !₂[p 0, p 2, p 1]) '' goldberg6XVII (-t) := by sorry
/-- **6-III-1 with `k` and `-k`**: `goldberg6III1 X x₀ H m k` is the mirror `y ↦ -y` of the cut with `-k` -/
theorem goldberg6III1_neg_image (X x₀ H m k : ℝ) :
    goldberg6III1 X x₀ H m k = (fun p : Space => !₂[p 0, -p 1, p 2]) '' goldberg6III1 X x₀ H m (-k) := by sorry
/-- **6-VIII with `a < -1` as an image**: `goldberg6VIIIneg r s a` is the mirror `x ↔ y` of the member `-1 - a` -/
theorem goldberg6VIIIneg_image (r s a : ℝ) (ha : a ≠ 0) :
    goldberg6VIIIneg r s a = (fun p : Space => !₂[p 1, p 0, p 2]) '' goldberg6VIII r s (-1 - a) := by sorry
/-- **6-X with `a > 1` as an image**: `goldberg6XA r s a` is the mirror `x ↔ z` of the member `1 / a` -/
theorem goldberg6XA_image (r s a : ℝ) (ha : 1 < a) :
    goldberg6XA r s a = (fun p : Space => !₂[p 2, p 1, p 0]) '' goldberg6X r s (1 / a) := by sorry
/-- **6-X with `a < -2` as an image**: `goldberg6XB r s a` is the turn `(x, y, z) ↦ (y, z, x)` of the member
`-1 / (1 + a)` -/
theorem goldberg6XB_image (r s a : ℝ) (ha : a < -2) :
    goldberg6XB r s a = (fun p : Space => !₂[p 1, p 2, p 0]) '' goldberg6X r s (-1 / (1 + a)) := by sorry
/-- **6-X with `-2 < a < -1/2` as an image**: `goldberg6XC r s a` is the mirror `x ↔ y` of the member `-1 - a` -/
theorem goldberg6XC_image (r s a : ℝ) (ha0 : -2 < a) (ha1 : a < -1 / 2) :
    goldberg6XC r s a = (fun p : Space => !₂[p 1, p 0, p 2]) '' goldberg6X r s (-1 - a) := by sorry
/-- **6-XX-1 (rebuilt from the drawing) fills space**, every member `H > 0`, `H/2 ≤ a ≤ H` -/
theorem goldberg6XX1_fillsSpace (a H : ℝ) (hH : 0 < H) (h1 : H ≤ 2 * a) (h2 : a ≤ H) :
    FillsSpace (goldberg6XX1 a H) := by sorry
/-- **6-XX-2 (rebuilt from the drawing) fills space**, every member `k, h > 0` -/
theorem goldberg6XX2_fillsSpace (k h : ℝ) (hk : 0 < k) (hh : 0 < h) :
    FillsSpace (goldberg6XX2 k h) := by sorry
/-- **6-XX-1 is achiral, and fills space by directly congruent copies**, every member -/
theorem goldberg6XX1_direct (a H : ℝ) (hH : 0 < H) (h1 : H ≤ 2 * a) (h2 : a ≤ H) :
    Achiral (goldberg6XX1 a H) ∧ FillsSpaceDirect (goldberg6XX1 a H) := by sorry
/-- **6-XX-2 fills space by directly congruent copies** (its tiling uses proper motions only), every member -/
theorem goldberg6XX2_direct (k h : ℝ) (hk : 0 < k) (hh : 0 < h) : FillsSpaceDirect (goldberg6XX2 k h) := by sorry
/-- **6-XX-0 is the end member `a = H` of 6-XX-1**: 6-XX-0 with stretch `√2 H` is the image of 6-XX-1 with `a = H`
under the point map `x ↦ (-x₀ + x₁, √2 H - √2 x₂, 1 - x₀ - x₁)` -/
theorem goldberg6XX0_eq_image (H : ℝ) :
    goldberg6XX0 (Real.sqrt 2 * H) = (fun x : Space => !₂[-x 0 + x 1, Real.sqrt 2 * H - Real.sqrt 2 * x 2, 1 - x 0 - x 1]) ''
      goldberg6XX1 H H := by sorry
/-- the point map of `goldberg6XX0_eq_image` multiplies every distance by `√2`: it is a similarity -/
theorem goldberg6XX0_map_dist (H : ℝ) (x y : Space) :
    dist (!₂[-x 0 + x 1, Real.sqrt 2 * H - Real.sqrt 2 * x 2, 1 - x 0 - x 1] : Space)
      (!₂[-y 0 + y 1, Real.sqrt 2 * H - Real.sqrt 2 * y 2, 1 - y 0 - y 1]) = Real.sqrt 2 * dist x y := by sorry
/-- **the cut scope** (6-VII/6-VIII): among the positions `-1 < a < 0` (the half-planes cut the small triangles) the part has at most six faces only for `a = -1/2` -/
theorem cutPiece_isInter_six_iff (a : ℝ) (h1 : -1 < a) (h0 : a < 0) :
    IsInter 6 (cutPiece a) ↔ a = -1 / 2 := by sorry
/-- every position `-1 < a < 0` gives at most seven faces -/
theorem cutPiece_cut_seven (a : ℝ) (h1 : -1 < a) (h0 : a < 0) :
    IsInter 7 (cutPiece a) := by sorry
/-- at `a = -1/2` exactly six faces -/
theorem cutPiece_mid :
    IsInter 6 (cutPiece (-1 / 2)) ∧ ¬ IsInter 5 (cutPiece (-1 / 2)) := by sorry
/-- for `a > 0` (no small triangle cut) exactly six faces -/
theorem cutPiece_noncut (a : ℝ) (h0 : 0 < a) :
    IsInter 6 (cutPiece a) ∧ ¬ IsInter 5 (cutPiece a) := by sorry
/-- at the boundary position `a = 0` exactly six faces -/
theorem cutPiece_zero :
    IsInter 6 (cutPiece 0) ∧ ¬ IsInter 5 (cutPiece 0) := by sorry
/-- at the boundary position `a = -1` exactly six faces -/
theorem cutPiece_neg_one :
    IsInter 6 (cutPiece (-1)) ∧ ¬ IsInter 5 (cutPiece (-1)) := by sorry
/-- **the cut scope in every nondegenerate trigonal rhombohedron** (with `r, s = -1, 1`: 6-XIII/6-XIV) -/
theorem rhombCut_isInter_six_iff (r s a : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (ha1 : -1 < a) (ha0 : a < 0) :
    IsInter 6 (rhombCut r s a) ↔ a = -1 / 2 := by sorry
/-- in every rhombohedron, every position `-1 < a < 0` gives at most seven faces -/
theorem rhombCut_cut_seven (r s a : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (ha1 : -1 < a) (ha0 : a < 0) :
    IsInter 7 (rhombCut r s a) := by sorry
/-- in every rhombohedron, at `a = -1/2` exactly six faces -/
theorem rhombCut_mid (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    IsInter 6 (rhombCut r s (-1 / 2)) ∧ ¬ IsInter 5 (rhombCut r s (-1 / 2)) := by sorry
/-- in every rhombohedron, for `a > 0` exactly six faces -/
theorem rhombCut_noncut (r s a : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (ha : 0 < a) :
    IsInter 6 (rhombCut r s a) ∧ ¬ IsInter 5 (rhombCut r s a) := by sorry
/-- in every rhombohedron, at `a = 0` exactly six faces -/
theorem rhombCut_zero (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    IsInter 6 (rhombCut r s 0) ∧ ¬ IsInter 5 (rhombCut r s 0) := by sorry
/-- in every rhombohedron, at `a = -1` exactly six faces -/
theorem rhombCut_neg_one (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    IsInter 6 (rhombCut r s (-1)) ∧ ¬ IsInter 5 (rhombCut r s (-1)) := by sorry
/-- **6-VII is the part at `a = -1/2`** -/
theorem goldberg6VII_eq_rhombCut (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    goldberg6VII r s = rhombCut r s (-1 / 2) := by sorry
/-- **6-XIII is the mirror image (`y ↔ z`) of the part at `a = -1/2` in the rhombohedron `r, s = -1, 1`** -/
theorem goldberg6XIII_eq_rhombCut :
    goldberg6XIII = (fun p : Space => !₂[p 0, p 2, p 1]) '' rhombCut (-1) 1 (-1 / 2) := by sorry
/-- **6-VII has exactly six faces** -/
theorem goldberg6VII_six (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    IsInter 6 (goldberg6VII r s) ∧ ¬ IsInter 5 (goldberg6VII r s) := by sorry
/-- **6-XIII has exactly six faces** -/
theorem goldberg6XIII_six :
    IsInter 6 goldberg6XIII ∧ ¬ IsInter 5 goldberg6XIII := by sorry
/-- **6-VIII is the part for `a > 0`** -/
theorem goldberg6VIII_eq_rhombCut (r s a : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (ha : 0 < a) :
    goldberg6VIII r s a = rhombCut r s a := by sorry
/-- **6-XIV is the mirror image (`y ↔ z`) of the part for `b = -a/(1+a) > 0` in the rhombohedron `r, s = -1, 1`** -/
theorem goldberg6XIV_eq_rhombCut (a : ℝ) (ha0 : -1 < a) (ha1 : a < 0) :
    goldberg6XIV a = (fun p : Space => !₂[p 0, p 2, p 1]) '' rhombCut (-1) 1 (-a / (1 + a)) := by sorry
/-- **6-VIII has exactly six faces** -/
theorem goldberg6VIII_six (r s a : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (ha : 0 < a) :
    IsInter 6 (goldberg6VIII r s a) ∧ ¬ IsInter 5 (goldberg6VIII r s a) := by sorry
/-- **6-XIV has exactly six faces** -/
theorem goldberg6XIV_six (a : ℝ) (ha0 : -1 < a) (ha1 : a < 0) :
    IsInter 6 (goldberg6XIV a) ∧ ¬ IsInter 5 (goldberg6XIV a) := by sorry

open DehnCanon (dehnSet IsPoly)
/-- **a convex polytope with a lattice-periodic tiling of space by congruent copies has Dehn invariant zero**: the copies
are `G (k, x)`, `k < m`, `x` an integer vector, `G (k, x)` being `G (k, 0)` moved by `∑ x r • v r`; `d`: the dual vectors -/
theorem periodicTiling_dehnSet (v d : Fin 3 → Space) (hvd : ∀ r s, inner ℝ (d r) (v s) = if r = s then (1 : ℝ) else 0)
    {m : ℕ} {P : Set Space} (hP : IsPoly P) (G : Fin m × (Fin 3 → ℤ) → Space ≃ᵃⁱ[ℝ] Space)
    (hG : ∀ k x z, G (k, x) z = (∑ r, (x r : ℝ) • v r) + G (k, 0) z) (ht : IsTiling P G) : dehnSet P = 0 := by sorry

/-- **Proposition 6 (paper #134), Dehn invariants**: each of the twenty-six hexahedra has Dehn invariant zero: every member
of 6-II-0, 6-VII, 6-XV, 6-XVII, 6-XX-0, 6-XXI, the single solids, the other families at the representatives; `truncOct` too -/
theorem goldbergHexahedra_dehnSet :
    dehnSet (goldberg6I 4 5 3 1 2 1 1 3) = 0 ∧ dehnSet (goldberg6II1 2 1 (1 / 4) 3) = 0 ∧
    (∀ p q s : ℝ, 0 < p → 0 < q → 0 < s → dehnSet (goldberg6II0 p q s) = 0) ∧
    dehnSet (goldberg6III1 3 2 2 2 (1 / 2)) = 0 ∧ dehnSet (goldberg6III0 3 2 2 2) = 0 ∧ dehnSet (goldberg6IV1 (1 / 2) (1 / 4) 2) = 0 ∧ dehnSet (goldberg6IV0 (1 / 2) (1 / 4)) = 0 ∧
    dehnSet (goldberg6V1 (1 / 2) (1 / 4) 2) = 0 ∧ dehnSet (goldberg6V0 (1 / 2) (1 / 4)) = 0 ∧ dehnSet goldberg6VI = 0 ∧
    (∀ r s : ℝ, r ≠ s → r + 2 * s ≠ 0 → dehnSet (goldberg6VII r s) = 0) ∧ dehnSet (goldberg6VIII 3 1 1) = 0 ∧
    dehnSet goldberg6IX = 0 ∧ dehnSet (goldberg6X 2 0 (1 / 3)) = 0 ∧ dehnSet (goldberg6XI (1 / 3)) = 0 ∧
    dehnSet goldberg6XII = 0 ∧ dehnSet truncOct = 0 ∧ dehnSet goldberg6XIII = 0 ∧ dehnSet (goldberg6XIV (-1 / 2)) = 0 ∧
    (∀ a h ζ : ℝ, 0 < a → 0 < h → 2 * a + h < ζ → dehnSet (goldberg6XV a h ζ) = 0) ∧ dehnSet goldberg6XVI = 0 ∧
    (∀ t : ℝ, 0 < t → dehnSet (goldberg6XVII t) = 0) ∧ dehnSet (goldberg6XVIII 1 1 1 3 0) = 0 ∧ dehnSet (goldberg6XIX 1 2 2 0 (1 / 2)) = 0 ∧ dehnSet goldberg6XX = 0 ∧
    (∀ lam : ℝ, 0 < lam → dehnSet (goldberg6XX0 lam) = 0) ∧ (∀ lam : ℝ, 0 < lam → dehnSet (goldberg6XXI lam) = 0) := by sorry

/-- **Proposition 6 at the second rational point** of the eight chiral representatives: the piece fills space by directly
congruent copies and its Dehn invariant is zero (6-I, 6-III-1, 6-III-0, 6-IV-1, 6-IV-0, 6-X, 6-XVIII, 6-XIX) -/
theorem goldbergHexahedra_second :
    (FillsSpaceDirect (goldberg6I 3 4 4 (-1) 2 2 (-1) 4) ∧ dehnSet (goldberg6I 3 4 4 (-1) 2 2 (-1) 4) = 0) ∧
    (FillsSpaceDirect (goldberg6III1 4 3 3 1 1) ∧ dehnSet (goldberg6III1 4 3 3 1 1) = 0) ∧ (FillsSpaceDirect (goldberg6III0 4 3 3 1) ∧ dehnSet (goldberg6III0 4 3 3 1) = 0) ∧
    (FillsSpaceDirect (goldberg6IV1 (1 / 3) (1 / 5) (3 / 2)) ∧ dehnSet (goldberg6IV1 (1 / 3) (1 / 5) (3 / 2)) = 0) ∧
    (FillsSpaceDirect (goldberg6IV0 (1 / 3) (1 / 5)) ∧ dehnSet (goldberg6IV0 (1 / 3) (1 / 5)) = 0) ∧ (FillsSpaceDirect (goldberg6X 3 1 (1 / 4)) ∧ dehnSet (goldberg6X 3 1 (1 / 4)) = 0) ∧
    (FillsSpaceDirect (goldberg6XVIII 2 1 3 2 1) ∧ dehnSet (goldberg6XVIII 2 1 3 2 1) = 0) ∧ (FillsSpaceDirect (goldberg6XIX 2 1 3 1 1) ∧ dehnSet (goldberg6XIX 2 1 3 1 1) = 0) := by sorry

end Hexahedra

end GoldbergRevisited
