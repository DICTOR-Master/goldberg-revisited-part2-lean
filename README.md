# Goldberg's Space-Filling Hexahedra in Lean

A Lean 4 / Mathlib formalisation of **Theorem 1, Proposition 6 and the counts of Theorem 2 of DICTO's paper #134**, *Goldberg's Space-Fillers Revisited: Knowns
and Unknowns. Part II: The Hexahedra* (Version 3, 28 December 2026,
DICTO DOI: [10.5281/zenodo.25718678](https://doi.org/10.5281/zenodo.25718678); all versions
[10.5281/zenodo.24992920](https://doi.org/10.5281/zenodo.24992920)).

**Known, new, and the question answered.** Michael Goldberg tabulated the known convex space-filling hexahedra in
*On the space-filling hexahedra* (Geom. Dedicata 6 (1977) 99–108): twenty-eight symbols, most of them families with
free parameters, with constructions in the text; three entries first appeared in *Several new space-filling polyhedra*
(Geom. Dedicata 5 (1976) 517–523), and he added 6-XXI in *Some overlooked convex polyhedral space-fillers* (Geom.
Dedicata 9 (1980) 375–379). Every construction used here is his; for 6-XX-0, 6-XX-1 and 6-XX-2 the text gives none,
and these three are rebuilt from his drawings and captions (6-XX-0 is the end member `a = H` of 6-XX-1, up to a
similarity). New: a machine-checked proof that **each of the twenty-eight rebuilt entries (single tiles and parameterized
families) fills space for all parameters in the stated ranges** (the hypotheses of the theorems; the members left out are
listed below), under the strict definition of filling space of Part I (compact convex body with
non-empty interior, countably many isometric copies, cover, pairwise disjoint interiors, locally finite). The symbol
6-XX-0-s is the same piece as 6-XX and is covered by `goldberg6XX_fillsSpace`: of the twenty-eight symbols of the
table, twenty-seven are rebuilt and 6-XX-0-s is 6-XX; with 6-XXI, twenty-eight entries. We found no earlier machine-checked proof that
Goldberg's hexahedra fill space (sources in the paper, Section 7). Question answered: does each rebuilt entry of
Goldberg's hexahedra table fill space, for all parameters in the stated ranges? Yes.

The version numbers below are those of this repository.

**Version 2** adds the members reached by the mirror arguments of the paper's Section 3 (6-VIII with `a < −1`, 6-XI
with `m < 0`, 6-XVII with `t < 0`, 6-III-1 with `k < 0`, 6-X in the arcs outside `−1/2 < a < 1`), each proved from its
partner by one lemma, `fillsSpace_isometry_image` (an isometric image, mirrors included, of a space-filler fills
space), and an identification of corners in explicit coordinates; and the cuts `k ≥ X/m` of 6-III beyond the wide face,
proved by the half-turn route of 6-III-1 (nine further compared theorems). Seven more compared statements (`*_image`) give each mirrored
member as the image of its partner, with the mirrors written as point maps; that the cut beyond the wide face is the
truncated trapezoidal prism (`g6IIIW_eq`) and the control `ctrl_6VIII_formula_neg` are lemmas of the library, not compared.

**Version 3** formalises the paper's **Proposition 6** and the counts of its **Theorem 2**:

* *Directly congruent copies* (`FillsSpaceDirect`: a tiling in which every isometry has determinant `1`) and
  *chirality* (`Achiral`: some isometry of determinant `−1` maps the piece onto itself). The ten chiral entries (6-I,
  6-III-1, 6-III-0, 6-IV-1, 6-IV-0, 6-X, 6-XV, 6-XVII, 6-XVIII, 6-XIX) are chiral at the representatives of Table 4 and
  tile there with directly congruent copies alone (6-XVII for every `t > 0`); the other sixteen are achiral, for
  every member (6-VIII at `a = 1`, 6-XIV at `a = −1/2`), and so tile with direct copies wherever they tile.
* *Goldberg's table*: for every entry at the representative of Table 4, the printed number of edges, Goldberg's rule
  "vertices = edges − 4", six faces and the face type of the name, read from the exposed faces of the exact piece;
  every cell holds except the edge count of 6-XIV, which has 11 edges and 7 vertices (the printed 12 fails). The
  table prints 12 for both 6-XIII and 6-XIV, and its drawings (p. 102) give the two symbols the other way round from
  the text (6-XIII drawn with 11 edges, 6-XIV with 12): under either naming one printed 12 is wrong. We follow the
  text. Three
  statements of the text: the five points of §4 span a tetrahedron (4 corners, 6 edges, 4 faces), the five points of
  §6 span a solid with 9 edges, and the cuts `k = X/m` and `k > X/m` of the trapezoidal prism (§3) have 11 and 12
  edges.

* *Goldberg's fractions* (`FilledBy`: `n` isometric copies of the piece with pairwise disjoint interiors whose union
  is exactly the parent): 20 entries at the representatives of Table 4, each parent given by its corners with its exact
  volume (`goldberg_fractions`); 6-XV as half of 5-XII and 6-XVII as half of the clam, for every member; 6-XXI
  (`λ = 1`) as a third of the seven-cube cluster; and the control: the five points of §6 are not 1/24 of the truncated
  octahedron (their solid has volume `1`, not `32/24`).

36 further compared theorems; with the seven `*_image` statements, 78 before the additions below.

**Version 3 also** carries the results of the recheck of every rebuilt solid against Goldberg's drawings (paper,
Version 2):

* *6-XX-1* (`goldberg6XX1`, the hull of seven points): rebuilt from the drawing and the caption "¼ of square prism";
  every member fills space (`goldberg6XX1_fillsSpace`). In the proof four copies, under the rotoreflection
  `(x, y, z) ↦ (1 − y, x, H − z)`, are placed in the square prism (library lemmas, not compared). At `a = H` it is
  6-XX-0: the stated 6-XX-0 with stretch `√2 H` is the image of 6-XX-1 under a similarity of ratio `√2`
  (`goldberg6XX0_eq_image`, `goldberg6XX0_map_dist`).
* *6-XX-2* (`goldberg6XX2`, the hull of six points): rebuilt from the drawing and the caption; every member
  `k, h > 0` fills space (`goldberg6XX2_fillsSpace`). In the proof eight proper motions are used per cell of the
  lattice `(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 2(2k + h))` (library, not compared).
* *Directly congruent copies for 6-XX-1 and 6-XX-2*: 6-XX-1 is mapped onto itself by the mirror `x ↔ y`, so it is
  achiral and fills space by directly congruent copies, every member (`goldberg6XX1_direct`); every motion of the
  6-XX-2 tiling has determinant 1, so 6-XX-2 fills space by directly congruent copies, every member
  (`goldberg6XX2_direct`).
* *The cut scope of 6-VII/6-VIII and 6-XIII/6-XIV* (`cutPiece`, `rhombCut`; `IsInter k P`: `P` is the intersection
  of `k` closed half-spaces): in every nondegenerate trigonal rhombohedron the part between the half-plane along
  `d = (1, a, −1 − a)` and its turn has at most six faces, for `−1 < a < 0`, only at `a = −1/2`; it has exactly six at
  `a = −1/2`, at the boundary positions `a = 0` and `a = −1`, and for every `a > 0`. The parts are Goldberg's solids:
  6-VII at `a = −1/2` and 6-VIII for `a > 0` in every rhombohedron, and 6-XIII and 6-XIV their mirror images in the
  rhombohedron `r, s = −1, 1` (6-XIV with parameter `a` at `b = −a/(1 + a)`), each proved by writing the cut piece as
  the hull of Goldberg's corners (`goldberg6VII_eq_rhombCut`, `goldberg6VIII_eq_rhombCut`, `goldberg6XIII_eq_rhombCut`,
  `goldberg6XIV_eq_rhombCut`); so each of the four has exactly six faces.

26 further compared theorems; 104 before the additions below.

**Version 4** adds the Dehn invariants of Proposition 6 (`goldbergHexahedra_dehnSet`): the Dehn invariant is zero for
each of the twenty-six entries other than 6-XX-1 and 6-XX-2: for every member of 6-II-0, 6-VII, 6-XV, 6-XVII, 6-XX-0
and 6-XXI, for the single solids 6-VI, 6-IX, 6-XII, 6-XIII, 6-XVI and 6-XX, and at the representative parameters for
the other fourteen (6-I, 6-II-1, 6-III-1, 6-III-0, 6-IV-1, 6-IV-0, 6-V-1, 6-V-0, 6-VIII, 6-X, 6-XI, 6-XIV, 6-XVIII,
6-XIX); also for the truncated octahedron. Behind it is a general theorem proved here (`periodicTiling_dehnSet`): a
convex polytope with a lattice-periodic tiling of space by congruent copies has Dehn invariant zero (the periodic
case of a theorem of Debrunner, 1980). Version 4 also proves, for the eight chiral entries stated at a representative
(6-I, 6-III-1, 6-III-0, 6-IV-1, 6-IV-0, 6-X, 6-XVIII, 6-XIX; of the other two chiral entries, 6-XVII has direct copies and Dehn invariant zero for every member, and 6-XV has Dehn invariant zero for every member and direct copies at the representative only), the same at a second
rational point (`goldbergHexahedra_second`): each fills space by directly congruent copies and has Dehn invariant zero
there. The paper's Proposition 6 says "at a second rational point" and prints no values; the points are those of the
study, listed in the correspondence table. The paper (Version 3) lists the Dehn invariants as not stated in Lean; they
are stated here.

3 further compared theorems; 107 in all. Each of the two statements about Goldberg's pieces is one conjunction (27 and
16 statements), so that `Challenge.lean` stays within Palomar's limit of 1,000 lines; each conjunct is a theorem of the
library under its own name (`goldberg6I_dehnSet` to `goldberg6XXI_dehnSet`, `truncOct_dehnSet`;
`goldberg6I_second_direct`, `goldberg6I_second_dehnSet` and the like for 6-III-1, 6-III-0, 6-IV-1, 6-IV-0, 6-X,
6-XVIII, 6-XIX).

This entry extends DICTO's Part I entry ([goldberg-revisited-lean](https://github.com/DICTOR-Master/goldberg-revisited-lean),
paper #129, registered on Palomar as PALOMAR-2026-12-06-000062): the library and the definitions of Part I are carried
over unchanged, and the Part II definitions follow them in the same definitions block.

Author and maintainer: DICTO. The Lean code was written with an AI agent (Claude Code, Opus); see `formalization.yaml`,
section `automation`.

## The result

```lean
def IsConvexBody (P : Set Space) : Prop :=
  IsCompact P ∧ Convex ℝ P ∧ (interior P).Nonempty

def IsTiling {ι : Type} (P : Set Space) (g : ι → Space ≃ᵃⁱ[ℝ] Space) : Prop :=
  IsConvexBody P ∧ Countable ι ∧ (⋃ i, g i '' P) = univ ∧
    (Pairwise fun i j => Disjoint (interior (g i '' P)) (interior (g j '' P))) ∧
    ∀ B : Set Space, Bornology.IsBounded B → {i | (g i '' P ∩ B).Nonempty}.Finite

def FillsSpace (P : Set Space) : Prop :=
  ∃ (ι : Type) (g : ι → Space ≃ᵃⁱ[ℝ] Space), IsTiling P g
```

`Space` is `EuclideanSpace ℝ (Fin 3)`. Each piece is defined in `Challenge.lean` as the convex hull of its corners, in
Goldberg's free parameters; for example

```lean
theorem goldberg6X_fillsSpace (r s a : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (ha0 : -1 / 2 < a) (ha1 : a < 1) :
    FillsSpace (goldberg6X r s a)
theorem goldberg6XV_fillsSpace (a h ζ : ℝ) (ha : 0 < a) (hh : 0 < h) (hζ : 2 * a + h < ζ) :
    FillsSpace (goldberg6XV a h ζ)
```

107 compared theorems (namespace `GoldbergRevisited.Hexahedra`): one `FillsSpace` statement for each rebuilt entry,
for all parameters in the stated ranges (28), the lemma `fillsSpace_isometry_image`, eight statements for the
mirrored members and the cuts of 6-III beyond the wide face, the 26 statements of Proposition 6, the 5 statements of
the counts of Theorem 2 and the 5 statements of the fractions, seven `*_image` statements (each mirrored member is the image of its partner
under the stated mirror or turn), the two statements of the 6-XX-0 link, the 20 statements of the cut scope, the two direct-copy statements of 6-XX-1 and 6-XX-2, and the three statements of version 4 (the periodic-tiling theorem, the Dehn invariants, the second rational point). The entries are not claimed pairwise distinct: for example 6-XX-0 at `λ = 1`
is 6-XX, 6-XI at `m = 0` is congruent to 6-IX, 6-XIII and 6-XIV are mirror images of members of 6-VII and 6-VIII, and
6-IV-1 with `α = β = 0`, `t = 2` is 6-V-1 with `α = β = 0`, `t = 1`; within a family, different parameter values can
give similar pieces (`(p, q, s)` and `(2p, 2q, s)` in 6-II-0).

## Correspondence with the paper

| #134, Theorem 1 (Table 2) | Lean (`Challenge.lean`) | Parameters and range |
|---|---|---|
| 6-I | `goldberg6I_fillsSpace` | base `0, (b₁,0), (c₁,c₂), (d₁,d₂)` convex (`b₁, c₂, d₂ > 0`, left turns at C and D), lateral edge `(e₁,e₂,e₃)`, `e₃ ≠ 0` |
| 6-II-1 | `goldberg6II1_fillsSpace` | `p, q, s > 0`, `2sp < h` |
| 6-II-0 | `goldberg6II0_fillsSpace` | `p, q, s > 0` |
| 6-III-1 | `goldberg6III1_fillsSpace` | `0 < x₀ < X`, `H, m > 0`, `0 ≤ k`, `km < x₀` |
| 6-III-0 | `goldberg6III0_fillsSpace` | `0 < x₀ < X`, `H, m > 0` |
| 6-IV-1 | `goldberg6IV1_fillsSpace` | `|α + β| + |α − β| < t` |
| 6-IV-0 | `goldberg6IV0_fillsSpace` | `0 < β < α` |
| 6-V-1 | `goldberg6V1_fillsSpace` | `|α| + |β| < t` |
| 6-V-0 | `goldberg6V0_fillsSpace` | `α, β > 0` |
| 6-VI | `goldberg6VI_fillsSpace` | none |
| 6-VII | `goldberg6VII_fillsSpace` | rhombohedron edges `(r,s,s), (s,r,s), (s,s,r)`; `r ≠ s`, `r + 2s ≠ 0` (every non-degenerate trigonal rhombohedron, up to similarity) |
| 6-VIII | `goldberg6VIII_fillsSpace` | `r, s` as 6-VII; first half-plane through `d = (1, a, −1 − a)` in the parent's edge basis, i.e. along `(r − s)(1, a, −1 − a)` in ambient coordinates, `a > 0` |
| 6-IX | `goldberg6IX_fillsSpace` | none |
| 6-X | `goldberg6X_fillsSpace` | `r, s` as 6-VII; `−1/2 < a < 1` |
| 6-XI | `goldberg6XI_fillsSpace` | `0 ≤ m < 1` (`m = 0` is congruent to 6-IX) |
| 6-XII | `goldberg6XII_fillsSpace` | none |
| 6-XIII | `goldberg6XIII_fillsSpace` | none |
| 6-XIV | `goldberg6XIV_fillsSpace` | `−1 < a < 0` |
| 6-XV | `goldberg6XV_fillsSpace` | `a, h > 0` (5-XII of Part I), cut height `ζ > 2a + h` |
| 6-XVI | `goldberg6XVI_fillsSpace` | none |
| 6-XVII | `goldberg6XVII_fillsSpace` | `t > 0` |
| 6-XVIII | `goldberg6XVIII_fillsSpace` | `w, b, c, L > 0`, `dx` any |
| 6-XIX | `goldberg6XIX_fillsSpace` | `w, c, L > 0`, `0 < e < w`, `dx` any |
| 6-XX (and 6-XX-0-s, the same piece) | `goldberg6XX_fillsSpace` | none |
| 6-XX-0 | `goldberg6XX0_fillsSpace` | scale `λ > 0` along `y` (`λ = 1` gives 6-XX) |
| 6-XX-1 (rebuilt from the drawing) | `goldberg6XX1_fillsSpace` | `H > 0`, `H/2 ≤ a ≤ H` (`a = H`: 6-XX-0) |
| 6-XX-2 (rebuilt from the drawing) | `goldberg6XX2_fillsSpace` | `k, h > 0` |
| 6-XX-1 and 6-XX-2 by directly congruent copies | `goldberg6XX1_direct`, `goldberg6XX2_direct` | every member; 6-XX-1 achiral (mirror `x ↔ y`) |
| 6-XX-0 is the end member of 6-XX-1 | `goldberg6XX0_eq_image`, `goldberg6XX0_map_dist` | every `H`; the point map multiplies distances by `√2` |
| The cut scope (Table 3, scope rows) | `cutPiece_isInter_six_iff`, `cutPiece_cut_seven`, `cutPiece_mid`, `cutPiece_noncut`, `cutPiece_zero`, `cutPiece_neg_one`, `rhombCut_isInter_six_iff`, `rhombCut_cut_seven`, `rhombCut_mid`, `rhombCut_noncut`, `rhombCut_zero`, `rhombCut_neg_one` | edge basis, and every rhombohedron `r ≠ s`, `r + 2s ≠ 0`; `−1 < a < 0` (six faces only at `a = −1/2`, at most seven), `a = −1/2`, `a > 0`, `a = 0`, `a = −1` (exactly six) |
| The cut pieces are Goldberg's solids | `goldberg6VII_eq_rhombCut`, `goldberg6VIII_eq_rhombCut`, `goldberg6XIII_eq_rhombCut`, `goldberg6XIV_eq_rhombCut` | 6-VII at `a = −1/2`, 6-VIII for `a > 0`; 6-XIII, 6-XIV mirror images (`y ↔ z`) in `r, s = −1, 1`, 6-XIV at `b = −a/(1 + a)` |
| Six faces | `goldberg6VII_six`, `goldberg6VIII_six`, `goldberg6XIII_six`, `goldberg6XIV_six` | as above |
| 6-XXI (1980) | `goldberg6XXI_fillsSpace` | stretch `λ > 0` along `x = y = z` |
| Section 3: the one lemma of the mirror arguments | `fillsSpace_isometry_image` | any isometry `g`, any space-filler `P` |
| Section 3: 6-VIII, `a < −1` | `goldberg6VIIIneg_fillsSpace` | `r, s` as 6-VII; `a < −1`; the mirror `x ↔ y` of the member `−1 − a` |
| Section 3: 6-XI, `m < 0` | `goldberg6XI_fillsSpace_neg` | `−1 < m < 0`; the mirror `x ↔ y` of the member `−m` |
| Section 3: 6-XVII, `t < 0` | `goldberg6XVIIneg_fillsSpace` | `t < 0`; the mirror `y ↔ z` of the member `−t` |
| 6-III-1, `k < 0` (mirror images) | `goldberg6III1_fillsSpace_neg` | `0 < x₀ < X`, `H, m > 0`, `−x₀ < km < 0`; the mirror `y ↦ −y` of the member `−k` |
| Section 3: 6-X in the other arcs | `goldberg6XA_fillsSpace`, `goldberg6XB_fillsSpace`, `goldberg6XC_fillsSpace` | `a > 1` (mirror `x ↔ z` of the member `1/a`), `a < −2` (turn `(x, y, z) ↦ (y, z, x)` of the member `−1/(1 + a)`), `−2 < a < −1/2` (mirror `x ↔ y` of the member `−1 − a`) |
| Section 3: the mirror identifications | `goldberg6XI_neg_image`, `goldberg6XVIIneg_image`, `goldberg6III1_neg_image`, `goldberg6VIIIneg_image`, `goldberg6XA_image`, `goldberg6XB_image`, `goldberg6XC_image` | each mirrored hull equals the image of its partner under the stated mirror or turn, written as a point map |
| Sections 3, 4: 6-III cut beyond the wide face | `goldberg6IIIWide_fillsSpace` | `0 < x₀ < X`, `H, m > 0`, `km ≥ X` (at `km = X` 11 edges) |
| Proposition 6: the ten chiral entries | `goldberg6I_direct`, `goldberg6III1_direct`, `goldberg6III0_direct`, `goldberg6IV1_direct`, `goldberg6IV0_direct`, `goldberg6X_direct`, `goldberg6XV_direct`, `goldberg6XVIII_direct`, `goldberg6XIX_direct`, `goldberg6XVII_direct` | the representatives of Table 4: not `Achiral`, and `FillsSpaceDirect`; 6-XVII direct for every `t > 0` |
| Proposition 6: the sixteen achiral entries | `goldberg6II1_direct`, `goldberg6II0_direct`, `goldberg6V1_direct`, `goldberg6V0_direct`, `goldberg6VI_direct`, `goldberg6VII_direct`, `goldberg6VIII_direct`, `goldberg6IX_direct`, `goldberg6XI_direct`, `goldberg6XII_direct`, `goldberg6XIII_direct`, `goldberg6XIV_direct`, `goldberg6XVI_direct`, `goldberg6XX_direct`, `goldberg6XX0_direct`, `goldberg6XXI_direct` | `Achiral` and `FillsSpaceDirect` in the ranges of Theorem 1 (6-VIII at `a = 1`, 6-XIV at `a = −1/2`) |
| Proposition 6: the Dehn invariants | `goldbergHexahedra_dehnSet` | every member of 6-II-0 (`p, q, s > 0`), 6-VII (`r ≠ s`, `r + 2s ≠ 0`), 6-XV (`a, h > 0`, `ζ > 2a + h`), 6-XVII (`t > 0`), 6-XX-0 and 6-XXI (`λ > 0`); 6-VI, 6-IX, 6-XII, 6-XIII, 6-XVI, 6-XX; the representatives of Table 4 for the other fourteen; `truncOct` |
| The general theorem behind the Dehn invariants | `periodicTiling_dehnSet` | any convex polytope (`IsPoly`) with a tiling (`IsTiling`) by the copies `G (k, x)`, `k < m`, `x ∈ ℤ³`, periodic in a lattice with basis `v` (dual vectors `d`) |
| Proposition 6 at a second rational point (eight chiral entries) | `goldbergHexahedra_second` | 6-I `(3,4,4,−1,2,2,−1,4)`; 6-III-1 `(4,3,3,1,1)`; 6-III-0 `(4,3,3,1)`; 6-IV-1 `(1/3,1/5,3/2)`; 6-IV-0 `(1/3,1/5)`; 6-X `(3,1,1/4)`; 6-XVIII `(2,1,3,2,1)`; 6-XIX `(2,1,3,1,1)`: direct copies and Dehn invariant zero |
| Theorem 2: the cells of the table | `goldberg_table` | every row of `hexaTable` except 6-XIV: edges, vertices = edges − 4, six faces, face type |
| Table 3: 6-XIV has 11 edges | `goldberg6XIV_edges` | 11 edges and 7 vertices hold; the printed row (12) fails |
| Table 3, §3: the other two cuts of 6-III | `goldberg6III_cases` | `X, x₀, H, m = 3, 2, 2, 2`; `k = 3/2 = X/m`: 11 edges; `k = 3`: 12 edges |
| Table 3, §4: the five points of the four-part division | `cubeDiagonalPart_faces` | 4 corners, 6 edges, 4 faces (a tetrahedron, not a hexahedron) |
| Table 3, §6: the five points of the truncated octahedron | `truncOctPart_edges` | 9 edges (5 vertices, 6 faces); 12 fails |
| Theorem 2: Goldberg's fractions (Table 4, "Region checked") | `goldberg_fractions` | every row of `hexaParents` at the representatives of Table 4: `n` copies of the piece with disjoint interiors fill the parent exactly (`FilledBy`); 20 entries: 6-II-1, 6-II-0, 6-III-1, 6-III-0, 6-IV-1, 6-IV-0, 6-V-1, 6-V-0, 6-VI, 6-VII, 6-VIII, 6-IX, 6-X, 6-XI, 6-XII, 6-XIII, 6-XIV, 6-XVIII, 6-XIX, 6-XX |
| Theorem 2: 6-XV, ½ of 5-XII | `goldberg6XV_half` | every member (`a, h > 0`, `ζ > 2a + h`) |
| Theorem 2: 6-XVII, ½ of the clam | `goldberg6XVII_half` | every member (`t > 0`) |
| Theorem 2: 6-XXI, ⅓ of the seven-cube cluster | `goldberg6XXI_third` | `λ = 1`; the cluster `sevenCubeCluster`: the cube `[0, 2]³` less a corner cube (1980, p. 377) |
| Table 3, §6: the five points are not 1/24 of the truncated octahedron | `truncOctPart_not_fraction` | their solid has volume `1`, so 24 copies cannot fill the truncated octahedron (volume `32`) |

Goldberg's fractions: each parent is the hull of its corners as the study's certificate places the copies (the
cube, the rhombohedron, the truncated octahedron, the sixteen-faced cell and so on, named in the docstring of each row
of `hexaParents`). The parent's volume is exact: the face-fan certificate of DICTO's library (`VolFan`, copied with
its two helper modules from the formalization of the hecatogdoecontahedron paper) gives the volume of a convex solid
as a sum of fan determinants, and the copies (tetrahedra, separated by planes) reach it, so they fill the parent
(`HexaFill`, certificates in `HexaFillCerts`, generated by `scripts/gen_fill.py`). The two halves (6-XV, 6-XVII) use
the split of Theorem 1 for every member; the seven-cube cluster is not convex and is covered by three boxes. The 23
fractions counted in Theorem 2 are stated. Not stated: for 6-XX-1 and 6-XX-2, the corner and edge counts (7 corners
and 11 edges, 6 corners and 10 edges in the paper), that four copies of 6-XX-1 fill the square prism (library lemmas
`xx1_box`, `xx1_null`, `xx1_volume`, not compared), the eight copies per lattice cell of the 6-XX-2 tiling (library
lemma `xx2_isTiling`, not compared) and the volume `(2k + h)/4` of 6-XX-2 (the library lemma `xx2_volume` gives only
the lower bound); the caption "¼ of square prism" of 6-XX-0, 6-XX-1 and 6-XX-2 (paper, Theorem 2: exact computation);
the rows of Table 3 that are not counts (§7, the cap height, is Proposition 4; §10, which pentahedron the
union is), Proposition 4 (the sixteen-faced solid as printed has non-zero Dehn invariant) and Corollary 5 (the TRD
hexahedron is 6-II-0); the Dehn invariants of 6-XX-1 and 6-XX-2; those of the fourteen families of the list above
away from the stated points (the representative, and the second point for the eight chiral ones); the second point of
Proposition 6 for the six achiral families 6-II-1, 6-V-1, 6-V-0, 6-VIII, 6-XI, 6-XIV; direct copies of 6-XV away from its representative; chirality at the second points.

Also not stated: the 6-X cuts exactly at the mirror positions `a = 1, −1/2, −2` (the open ranges are Goldberg's, as
for the stated members); the 6-VIII cut positions `−1 ≤ a ≤ 0` as space-fillers, which the paper does not claim as members (their face counts are stated); the cuts of the 6-III prism with
`x₀ < km < X`, which have seven faces and are not hexahedra, and the mirror images `km ≤ −x₀` of the stated cuts; and, not
discussed in the paper, the 6-XV cuts meeting the line of `CF` below `C` (`ζ < 2a`), which also halve 5-XII into
hexahedra.

## Proof account

The proofs are in the library `GoldbergRevisited`, which holds Part I's modules unchanged and the Part II modules
`Hexa*` and `Dehn*` (the Dehn invariant library is `DehnCanon/`):

* `Statement` holds every definition of `Challenge.lean`, its whole definitions block copied verbatim (Part I's block,
  the Part II definitions, then the twelve Dehn definitions); `scripts/compare_statements.py` checks this.
* From Part I: exact certificates checked by Lean's kernel (`Cert.tiles`), conjugation of a certificate by a linear map
  commuting with the linear parts of its motions (`Cert.tiles_conj`), here with `diag(p, q, sp)`, the circulant map and
  `diag(1, λ, 1)`; the split lemma; truncated triangular prisms.
* `HexaPrism`, `HexaPrisms`, `HexaQuad`, `HexaHexagon`, `HexaLattice`: truncated prisms over any polygon (`pr_eq_hull`,
  `pr_slice`, `pr_disjoint`, and `pr_stack2_fillsSpace`: if the truncated prism between ordered heights `h₀ ≤ h₁ ≤ h₂`
  fills space and an isometry carries the slice between `h₀` and `h₁` onto the slice between `h₁` and `h₂`, the lower
  slice fills space), every parallelepiped fills space, and the lattice covering
  argument with real symbolic data (`lattice_cover`, `tiling_of_cells`) for the prisms over centrally symmetric
  hexagons (6-I, 6-XVIII).
* The volume route (6-VIII, 6-X, 6-XI, 6-XII): the symmetric copies lie in the parent and in the sectors of the
  cutting planes, the piece contains tetrahedra of the right total volume, and `tiling_of_cells` gives the tiling.
  For 6-VIII and 6-X this tiling is built in the unit-cube frame (the rhombohedron `r = 1, s = 0`, the cube) and then
  carried to the rhombohedron with edge vectors `(r, s, s)`, `(s, r, s)`, `(s, s, r)` by the invertible circulant map
  with these columns (`circ_transfer` for 6-X, `circ_transfer'` for 6-VIII; invertible when `r ≠ s` and `r + 2 s ≠ 0`):
  it commutes with the linear parts of the motions, so it carries each motion to a motion and the copies of the cube-frame
  piece to isometric copies of its image, which is the stated hull.
* 6-XIV (`HexaRhombo`): the volume argument is applied to the 6-VIII construction in the unit-cube frame; the
  coordinates `y` and `z` are swapped (`swapE`, conjugating the motions, `m14`); the resulting tiling is carried by a
  circulant map that commutes with the conjugated motions (`circ_transfer_gen`) to the rhombohedron with edge vectors
  `(−1, 1, 1)`, `(1, −1, 1)`, `(1, 1, −1)`, whose mirrored 6-VIII piece is 6-XIV. 6-XII
  uses the 24 rotations of the cube and the Voronoi cell of the body-centred cubic lattice (`HexaXII`).
* The half lemma `fillsSpace_half` (6-XV, 6-XVII, 6-XIX): an involutive isometry of a space-filler that reverses the
  cutting plane; `half_gen` is the same argument for any property passed on by the split (`SplitRule`), so that with a
  proper involution it also carries direct tilings (`splitRule_direct`; 6-XV and 6-XVII).
* Certificates (6-II-0, 6-VI, 6-VII, 6-IX, 6-XVI, 6-XX, 6-XXI, the double pyramid of 6-XI), generated by
  `scripts/hexa_certs.py` (with `scripts/gen_certs.py` of Part I) from the study data, checked by `decide +kernel`, the
  large ones in parts. 6-XIII is the mirror image of a 6-VII piece (`goldberg6XIII_eq`).
* Proposition 6 (`Direct`, `DirectCerts`, `DirectPenta`, `Chiral`: Part I's tools for direct copies and chirality,
  carried over; `HexaChiral`, `HexaAchiral`, `HexaDirect`, `HexaProp6`). Chirality: Part I's search over corner maps
  keeping all distances, extended to seven and eight corners (`chk7`, `chk8`), decided by the kernel at the
  representatives. Achirality: a reflection that permutes the corners of the piece for every parameter value
  (`achiral_perm`), then `fillsSpaceDirect_of_achiral` turns every tiling of Theorem 1 into a direct one. Direct
  tilings of the chiral representatives: certificates whose motions all have determinant `1` (`Cert.properOK`), and
  the proper half-turns of 6-XV (from Part I's direct tiling of 5-XII) and 6-XVII (from the achiral clam).
* Theorem 2 (`HexaFaces`, `HexaFaceData`): the faces of the convex hull of finitely many points are the hulls of the
  sets of corners where some linear functional is largest (`toExposed_hull`, `faceNum_hull`, by Krein–Milman on the
  exposed face); for each set of corners a certificate either gives the functional or excludes it by weights
  (Motzkin's alternative), and the kernel counts (`faceNum_cert`, `vertices_cert`, `holds_of_cert`). The certificates
  are generated by `scripts/gen_prop6.py` from the exact polytope.
* Goldberg's fractions (`VolCorner`, `VolTet`, `VolFan`: the exact volume of a convex solid from its face fans,
  copied from DICTO's library; `HexaFill`, `HexaFillCerts`). A fraction certificate gives the parent by its corners,
  its mean and its faces with their cyclic corners, which make a face-fan certificate, so the parent's volume is the
  sum of its fan determinants and the parent is the hull of its corners; the copies are rational motions of the
  piece, inside the parent, separated by planes, with tetrahedra of the same total volume, so they fill the parent
  (a convex body is the closure of its interior). Generated by `scripts/gen_fill.py`; the halves of 6-XV and 6-XVII
  use `half_gen` with a split rule of two properties (`SplitRule2`, `splitRule_filled`).
* `HexaControls`, `FamilyControls`, `PentaControls`, `HexaProp6Controls`: negative controls proved inside the library.

The route of each theorem:

* 6-I: every prism over a convex quadrilateral (`HexaQuad`, lattice covering).
* 6-II-1, 6-V-1, 6-V-0 (`HexaPrisms`): truncated prisms over a parallelogram; the piece and its copy under a half-turn
  about the `z`-axis with an advance stack into a parallelepiped (`parallelepiped_fillsSpace`, `pr_stack2_fillsSpace`),
  for all parameters at once. 6-IV-1, 6-IV-0: the piece and its copy under the twist (the quarter-turn about the
  `z`-axis with advance `t`) stack into the 6-V-1 piece with the same `α, β, t`, which fills space as above.
* 6-III-1, 6-III-0 (`HexaPrisms`), in two stages, for all parameters at once. First, the isosceles trapezoidal prism
  between `x = -(x₀ + c z)` and `x = x₀ + c z` (`c = (X - x₀)/H`) fills space: its point reflection in the midpoint
  `((x₀ + X)/2, 0, H/2)` of a slanted face carries it onto the part between `x = x₀ + c z` and `x = x₀ + 2 X - c z`,
  and the two form a parallelepiped (`g6III_prism`, by `pr_stack2_fillsSpace` and `parallelepiped_fillsSpace`).
  Second, the piece is the part of that trapezoidal prism between the plane `x = k y` and `x = x₀ + c z`; the half-turn
  about the `z`-axis carries the other part onto it, so two copies of the piece form the trapezoidal prism
  (`g6III_half`, by `pr_stack2_fillsSpace`). 6-III-0 is 6-III-1 with `k = x₀/m` (`g6III0_eq`).
* 6-II-0 (`HexaII0`): certificate for `p = q = s = 1`, carried to every member by `diag(p, q, s p)` (`Cert.tiles_conj`).
* 6-VI, 6-IX, 6-XVI, 6-XX: single tiles, certificates checked by `decide +kernel`.
* 6-VII (`HexaVII`): certificate for the unit cube's member `r, s = 1, 0`, carried to every member by the circulant map
  with columns `(r, s, s)`, `(s, r, s)`, `(s, s, r)` (`Cert.tiles_conj`); 6-XIII (`HexaXIII`) is the mirror image of a
  6-VII piece.
* 6-VIII, 6-X: the volume route in the unit-cube frame, then the circulant transfer (as above).
* 6-XI, 6-XII: the volume route (6-XI with the certificate of its double pyramid; 6-XII with the 24 rotations of the
  cube).
* 6-XIV (`HexaRhombo`): the 6-VIII construction, the swap of `y` and `z`, then the circulant transfer.
* 6-XV, 6-XVII, 6-XIX: the half lemma `fillsSpace_half` applied to 5-XII, the clam and a triangular prism.
* 6-XVIII (`HexaHouse`): the prism over the house pentagon fills space by lattice covering (with its point reflection in
  the midpoint of its lateral vector it forms the prism over a centrally symmetric hexagon, which tiles by a lattice;
  `houseQ_fillsSpace`). The piece is the lower slice of this prism: heights along the lateral vector `(dx, 0, L)` are
  `0` at the base, `1/2 + x/(2w)` on the cut through the two wall edges and `1` at the top, ordered `0 ≤ 1/2 + x/(2w) ≤ 1`
  on the pentagon; the half-turn about the line `x = dx/2`, `z = L/2` (parallel to `y`) carries the lower slice onto the
  upper one, so the lower slice fills space (`pr_stack2_fillsSpace`).
* 6-XX-0 (`HexaXX`): the 6-XX certificate carried by `diag(1, λ, 1)`, which commutes with the linear parts of its motions
  (`Cert.tiles_conj`).
* 6-XX-1 (`HexaXX1`): `HexData.fillsSpace` with the square prism as a degenerate hexagonal cell; the four copies lie
  in the prism, pairs are separated by planes, and the piece contains four tetrahedra (a cone from `A'`) of total
  volume `H/4`. The link to 6-XX-0 (`HexaXX0Link`): the affine map `x ↦ M x + t` with `MᵀM = 2I` carries the corners of
  the member `a = H` onto those of 6-XX-0 with stretch `√2 H`.
* 6-XX-2 (`HexaXX2`): `tiling_of_cells` with the lattice `(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 2(2k + h))` and the eight
  motions `id`, `C2z`, `C2y`, `C2x`, `r`, `r C2z`, `r C2y`, `r C2x`; copies in different unit columns are separated by
  the column walls, copies two or more periods apart by a horizontal plane, and the 28 + 64 remaining pairs by explicit
  planes (each vertex inequality closed by `nlinarith`); the piece contains four tetrahedra (a cone from `B`) of total
  volume `(2k + h)/4`. Direct copies (`HexaXXDirect`): the determinant of each of the eight motions is 1
  (`idet_isoR`); 6-XX-1 through `fillsSpaceDirect_of_achiral` with the mirror `x ↔ y`.
* The cut scope (`HexaCutScope`, `HexaCutHull`): the part is written by its half-spaces in each range; a set cut out by
  `m` inequalities, each attained at a point where all the others are strict, is not the intersection of fewer than
  `m` half-spaces (`not_isInter_of_witness`); the circulant map carries the count to every rhombohedron
  (`isInter_image_iff`). The hulls: the cut piece is the union of tetrahedra with apex `0` (five at `a = −1/2`, four for
  `a > 0`), and a point of the piece lies in one of them by sign tests with explicit cone coordinates
  (`cutPiece_half_hull`, `cutPiece_pos_hull`).
* 6-XXI (`HexaXXI`): certificate for `λ = 1`, carried by the stretch along `x = y = z`, the circulant map
  `iiiMap ((λ + 2)/3) ((λ − 1)/3)` (`Cert.tiles_conj`).

* The mirrored members (`HexaMirror`): `fillsSpace_image` (`Transfer`) carries a tiling by an isometry; each member
  is identified, corner by corner in exact coordinates, with the image of its partner: 6-XI with `m < 0`
  (`goldberg6XI_neg_eq`, mirror `x ↔ y`, partner `−m`), 6-XVII with `t < 0` (`goldberg6XVIIneg_eq`, mirror `y ↔ z`,
  partner `−t`), 6-III-1 with `k < 0` (`goldberg6III1_neg_eq`, mirror `y ↦ −y`, partner `−k`), 6-VIII with `a < −1`
  (`goldberg6VIIIneg_eq`, mirror `x ↔ y`, partner `−1 − a`), 6-X with `a > 1`, `a < −2`, `−2 < a < −1/2`
  (`goldberg6XA_eq`, `goldberg6XB_eq`, `goldberg6XC_eq`: mirror `x ↔ z` with partner `1/a`, the turn about the 3-fold
  axis with partner `−1/(1 + a)`, mirror `x ↔ y` with partner `−1 − a`). The corner formulas of `goldberg6VIII`,
  `goldberg6X` and `goldberg6XVII` do not give the cut outside their ranges (control `ctrl_6VIII_formula_neg`), so
  these members have their own definitions; 6-XI and 6-III-1 keep theirs.
* 6-III beyond the wide face (`HexaMirror`, `goldberg6IIIWide_fillsSpace`): the piece `x ≥ k y` with `k m ≥ X` is the
  truncated prism along `y` over the trapezoid in the plane `y = 0`, between `y = −m` and `y = x/k` (`g6IIIW_eq`); the
  half-turn about the `z`-axis carries it onto the part between `y = x/k` and `y = m`, and the two make the
  trapezoidal prism, which fills space by `g6III_prism` (`g6IIIW_full`, `g6IIIW_half`, by `pr_stack2_fillsSpace`).

* The Dehn invariants (version 4; `DehnCanon/`, `DehnPeriodic`, `DehnPrism`, `DehnPenta`, `DehnHexa`, `DehnHexa2`,
  certificates `DehnHexaCerts`, `DehnHexaCerts2`). `DehnCanon/` is a second library of this repository (namespace
  `DehnCanon.Library`): the Dehn invariant of a set `dehnSet`, in `ℝ ⊗[ℚ] (ℝ / ℚπ)`, with its dissection theorem,
  its invariance under isometries and its scaling law, fourteen modules of DICTO's entry on Hilbert's third problem
  (dehn-canon-lean, PALOMAR-2026-11-20-000003), unchanged; the definitions block of `Challenge.lean` (and so `Statement`) repeats its
  definitions in the namespace `DehnCanon`, at its end, and `Solution.lean` uses the library theorems through them
  (the two copies unfold to the same terms). That each piece is a convex polytope in the sense of `IsPoly`, which the
  edge-sum reading of `dehnSet` needs, is proved in the library from a kernel-checked half-space certificate
  (`PCert.isPoly`; `isPoly_of_split2` for 6-XV and 6-XVII) and is not among the compared statements.
  `dehnSet_eq_zero_of_periodic`,
  `dehnSet_eq_zero_of_isTiling`: a convex polytope with a lattice-periodic tiling of space by congruent copies
  (finitely many classes modulo the lattice) has Dehn invariant zero: the tiles and a fundamental parallelepiped are
  two dissections of the same region up to lattice translations, so `m · D(P)` is the invariant of the
  parallelepiped, which is zero (`Frame.dehnSet_cell`: the parallelepiped doubled is eight translates of itself, so
  `2 D = 8 D`). No dihedral angle is computed. `dehnSet_eq_zero_of_parts`: `n ≥ 1` congruent copies of `P` making a
  polytope of Dehn invariant zero force `D(P) = 0`; `isPoly_of_split2`: a convex half of a polytope is a polytope.
  The routes: from the piece's own tiling certificate (6-I, 6-III-1, 6-III-0, 6-IV-1, 6-IV-0, 6-X, 6-XVIII, 6-XIX at
  the representatives; 6-VI, 6-IX, 6-XVI, 6-XX; every member of 6-II-0, 6-VII, 6-XX-0, 6-XXI); 6-XIII as the mirror
  image of the 6-VII piece `r, s = −1, 1` (`goldberg6XIII_eq`, invariance under isometries); as convex
  halves, every member (6-XV, half of 5-XII of Part I; 6-XVII, half of 6-XVI); through the parent of
  `goldberg_fractions` at the representatives: 6-II-1 and 6-V-0 (parallelepipeds, which tile by translations:
  `tr6II1Cert`, `tr6V0Cert`), 6-XII (the truncated octahedron, body-centred cubic translations: `tr6XIICert`, which
  gives `truncOct_dehnSet` too), 6-XI (the octahedron of two cube-centre pyramids, `octCert`), and 6-V-1, 6-VIII,
  6-XIV (their parents are those of 6-IV-1, 6-VII, 6-XIII: `FracCert.dehn_up`, then `FracCert.dehn_down`). The
  half-space certificates come from `scripts/gen_piece_pcerts.py` and `scripts/gen_parent_certs.py`. `DehnPenta`
  holds the same theorems for the nineteen pentahedra of Part I (library theorems, not compared here).
* The second rational point (version 4; `DehnSecond`, certificates `DehnSecondCerts`): at a second
  rational point of each of the eight chiral entries stated at a representative (the study's point; the paper prints
  none) a tiling certificate was generated with the study's
  builder (`scripts/gen_second_point.py`, data `checks/second_point.json`), and Lean proves `FillsSpaceDirect` (the
  motions are proper) and `dehnSet = 0` by the route of the first point.

`Solution.lean` restates each theorem of `Challenge.lean` word for word and proves it from the library.

## Why it is of interest

* **A classical table, machine-checked.** Every rebuilt entry of Goldberg's hexahedra table, and 6-XXI, is
  proved for all parameters in the stated ranges, not for sample values.
* **Reusable tools for space-fillers.** Truncated prisms over any polygon, lattice covering with real data, the volume
  route for pieces cut through an axis, and the half lemma, each with a negative control.
* **The table checked against it.** The same exact rebuild finds one wrong edge count in the table (6-XIV, as the text
  names it, has 11 edges, not 12; proved here, `goldberg6XIV_edges`; the drawings name the two pieces the other way
  round, so under either naming one printed 12 is wrong), rebuilds the three entries given only by drawing and caption (6-XX-0,
  6-XX-1, 6-XX-2) and proves them, and finds six misstatements in the text; one of them, the cap height of the sixteen-faced space-filler, gives as
  printed a solid with non-zero Dehn invariant (paper, Section 4).

## Files

- `Challenge.lean`: the statement surface (definitions and statements, every proof `sorry`), 107 compared theorems; read
  this first.
- `Solution.lean`: the same statements with proofs; the definitions come from `GoldbergRevisited/Statement.lean`.
- `GoldbergRevisited/`: the proof library (see the proof account).
- `DehnCanon/`: the Dehn invariant library (from DICTO's dehn-canon-lean, PALOMAR-2026-11-20-000003), used by the Dehn theorems.
- `comparator.json`: the 107 compared theorems and the permitted axioms.
- `checks/`: `DehnAxioms.lean` (the axioms of the three theorems of version 4 and of their controls) and
  `DehnControl.lean` (nine wrong claims about the Dehn invariants and the second point, each rejected);
  `second_point.json` (the data of the second-point certificates).
- `formalization.yaml`: metadata (v0.4).
- `scripts/`: `check-lean-sources.py`, `verify-comparator.sh`, `validate-formalization.rb` (Palomar template),
  `compare_statements.py` (the one definitions block), `gen_certs.py` and `hexa_certs.py` (certificate generators; read
  the study data), `gen_prop6.py` (the direct certificates, the chirality search data and the face certificates of
  Proposition 6 and Theorem 2), `gen_fill.py` (the fraction certificates of Theorem 2), `gen_direct_certs_penta.py`
  (Part I's generator of direct certificates), `gen_piece_pcerts.py` and `gen_parent_certs.py` (the half-space and
  parent certificates of the Dehn theorems), `gen_second_point.py` (the certificates of the second rational point).

## Build and check

```text
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
./scripts/verify-comparator.sh
```

Toolchain `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`. `scripts/verify-comparator.sh` runs the toolchain's
`lake comparator` with Lean's kernel and the independent kernels NanoDa and con-ron. Axioms: `propext`,
`Classical.choice`, `Quot.sound` only; no `sorry` outside `Challenge.lean`, no `native_decide`. The heaviest modules
(Part I's `Penta5VII`, `Penta5VI0`) need about 13 GB of memory to build; build them one at a time on smaller machines.

Controls in the library (lemmas in `HexaControls`, `FamilyControls`, `PentaControls`, `HexaProp6Controls`, proved in
the build). Changed
claims are rejected: a corner of 6-VI moved outside the cube (the separation check fails), the
conjugate of a quarter-turn by `diag(1, 2, 1)` is not an isometry, the prism lemmas with heights out of order, the cube
`[0, 1/2]³` under `ℤ³` (the volume hypothesis of `lattice_cover` cannot be dropped), the hexagon lattice inequality
with a wrong sign, the sector inequality of 6-XII at a point outside the sector, and the bisecting-plane inequality of
the body-centred cubic lattice at a point outside the truncated octahedron; in `HexaMirror`, the corner formula of
`goldberg6VIII` leaves the cube at `a = −3` (`ctrl_6VIII_formula_neg`). Version 4 (`DehnControls`,
`DehnSecondControls`): the regular tetrahedron, whose Dehn invariant is not zero, has no lattice-periodic tiling
(`tetra_no_periodic_tiling`, so the general theorem has content); half-space certificates with a changed offset or
corner, a translation certificate with a changed period vector, the corners of one piece against the certificate of
another, and the mirror-image motions at the second point (not proper) are each rejected by the kernel check; and
`checks/DehnControl.lean` (nine errors expected and found): the Dehn theorems outside their ranges or with a changed
parameter, the first point against a second-point certificate and the reverse, changed certificates claimed true.
Controls run outside the repository on the
release commit (not part of the build): altered copies of the entry are rejected by the comparator (the hypothesis
`m < 1` of the 6-XI statement changed to `m < 2`; a corner of the definition `goldberg6VI` moved; the hypothesis
`a < −1` of the 6-VIII mirror statement changed to `a < 0`; a corner of `goldberg6XVIIneg` moved), and the Lean files
that must fail do fail (listed in formalization.yaml, section review).

Submission, when the author decides: <https://submit.palomar-registry.org/>.

### About the GitHub workflow

The library and its documentation build in the GitHub workflow. The free hosted runner may not have the memory for the
full three-kernel comparator on this library (as for Part I); the comparator passes in full on a larger machine (all
three kernels accept; the altered statements are rejected).

## Authorship

DICTO: the project of revisiting Goldberg's space-filler papers and its title; the strict definition of filling space
used in the statements; the decision to prove every family for every member. The constructions are Goldberg's;
6-XX-0, 6-XX-1 and 6-XX-2, for which his text gives none, are rebuilt from his drawings and captions (the rebuilding
and the tilings of 6-XX-1 and 6-XX-2 are ours). Computation, proofs, the Lean statements and proofs, and drafting were done with Claude
(Anthropic); see `formalization.yaml`, section `automation`. The paper has not had human peer review; no independent
human line-by-line audit of the Lean code has been made.

## Licence

Apache-2.0 (`LICENSE`). The paper is CC BY-SA 4.0.
