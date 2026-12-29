module

public import Mathlib
public import GoldbergRevisited.HexaII0
public import GoldbergRevisited.HexaVI
public import GoldbergRevisited.HexaVII
public import GoldbergRevisited.HexaIX
public import GoldbergRevisited.HexaXII
public import GoldbergRevisited.HexaXIII
public import GoldbergRevisited.HexaXVI
public import GoldbergRevisited.HexaXX
public import GoldbergRevisited.HexaXXI
public import GoldbergRevisited.HexaPrisms
public import GoldbergRevisited.HexaQuad
public import GoldbergRevisited.HexaHouse
public import GoldbergRevisited.HexaWedge
public import GoldbergRevisited.HexaClam
public import GoldbergRevisited.HexaTriPrism
public import GoldbergRevisited.HexaColumn
public import GoldbergRevisited.HexaCube
public import GoldbergRevisited.HexaRhombo
public import GoldbergRevisited.HexaMirror
public import GoldbergRevisited.HexaProp6
public import GoldbergRevisited.HexaFillCerts
public import GoldbergRevisited.HexaXX2
public import GoldbergRevisited.HexaXXDirect
public import GoldbergRevisited.HexaXX0Link
public import GoldbergRevisited.HexaCutHull
public import GoldbergRevisited.DehnHexa2
public import GoldbergRevisited.DehnSecond

@[expose] public section

/-!
# Goldberg Revisited, Part II: all of Goldberg's space-filling hexahedra that can be rebuilt fill space, every member of each family (proved)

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
-/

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

namespace Hexahedra

/-- **6-I: every prism over a convex quadrilateral fills space** -/
theorem goldberg6I_fillsSpace (b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃ : ℝ) (hb : 0 < b₁) (hc : 0 < c₂) (hd : 0 < d₂)
    (hC : 0 < (c₁ - b₁) * (d₂ - c₂) - c₂ * (d₁ - c₁)) (hD : 0 < c₁ * d₂ - c₂ * d₁) (he : e₃ ≠ 0) :
    FillsSpace (goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃) := by
  apply _root_.GoldbergRevisited.goldberg6I_fillsSpace <;> assumption

/-- **6-II-1 fills space** -/
theorem goldberg6II1_fillsSpace (p q s h : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (hh : 2 * (s * p) < h) :
    FillsSpace (goldberg6II1 p q s h) := by
  apply _root_.GoldbergRevisited.goldberg6II1_fillsSpace <;> assumption

/-- **6-II-0 fills space** -/
theorem goldberg6II0_fillsSpace (p q s : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    FillsSpace (goldberg6II0 p q s) := by
  apply _root_.GoldbergRevisited.goldberg6II0_fillsSpace <;> assumption

/-- **6-III-1 fills space** -/
theorem goldberg6III1_fillsSpace (X x₀ H m k : ℝ) (hx : 0 < x₀) (hX : x₀ < X) (hH : 0 < H) (hm : 0 < m) (hk : 0 ≤ k)
    (hkm : k * m < x₀) :
    FillsSpace (goldberg6III1 X x₀ H m k) := by
  apply _root_.GoldbergRevisited.goldberg6III1_fillsSpace <;> assumption

/-- **6-III-0 fills space** -/
theorem goldberg6III0_fillsSpace (X x₀ H m : ℝ) (hx : 0 < x₀) (hX : x₀ < X) (hH : 0 < H) (hm : 0 < m) :
    FillsSpace (goldberg6III0 X x₀ H m) := by
  apply _root_.GoldbergRevisited.goldberg6III0_fillsSpace <;> assumption

/-- **6-IV-1 fills space** -/
theorem goldberg6IV1_fillsSpace (α β t : ℝ) (ht : |α + β| + |α - β| < t) :
    FillsSpace (goldberg6IV1 α β t) := by
  apply _root_.GoldbergRevisited.goldberg6IV1_fillsSpace <;> assumption

/-- **6-IV-0 fills space** -/
theorem goldberg6IV0_fillsSpace (α β : ℝ) (hβ : 0 < β) (hαβ : β < α) :
    FillsSpace (goldberg6IV0 α β) := by
  apply _root_.GoldbergRevisited.goldberg6IV0_fillsSpace <;> assumption

/-- **6-V-1 fills space** -/
theorem goldberg6V1_fillsSpace (α β t : ℝ) (ht : |α| + |β| < t) :
    FillsSpace (goldberg6V1 α β t) := by
  apply _root_.GoldbergRevisited.goldberg6V1_fillsSpace <;> assumption

/-- **6-V-0 fills space** -/
theorem goldberg6V0_fillsSpace (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    FillsSpace (goldberg6V0 α β) := by
  apply _root_.GoldbergRevisited.goldberg6V0_fillsSpace <;> assumption

/-- **6-VI fills space** -/
theorem goldberg6VI_fillsSpace :
    FillsSpace (goldberg6VI) := by
  exact _root_.GoldbergRevisited.goldberg6VI_fillsSpace

/-- **6-VII: for every nondegenerate trigonal rhombohedron (`r ≠ s`, `r + 2 s ≠ 0`), its specified one-sixth piece
`goldberg6VII r s` fills space** -/
theorem goldberg6VII_fillsSpace (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    FillsSpace (goldberg6VII r s) := by
  apply _root_.GoldbergRevisited.goldberg6VII_fillsSpace <;> assumption

/-- **6-VIII fills space** -/
theorem goldberg6VIII_fillsSpace (r s a : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (ha : 0 < a) :
    FillsSpace (goldberg6VIII r s a) := by
  apply _root_.GoldbergRevisited.goldberg6VIII_fillsSpace <;> assumption

/-- **6-IX fills space** -/
theorem goldberg6IX_fillsSpace :
    FillsSpace (goldberg6IX) := by
  exact _root_.GoldbergRevisited.goldberg6IX_fillsSpace

/-- **6-X fills space** -/
theorem goldberg6X_fillsSpace (r s a : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (ha0 : -1 / 2 < a) (ha1 : a < 1) :
    FillsSpace (goldberg6X r s a) := by
  apply _root_.GoldbergRevisited.goldberg6X_fillsSpace <;> assumption

/-- **6-XI fills space** -/
theorem goldberg6XI_fillsSpace (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m < 1) :
    FillsSpace (goldberg6XI m) := by
  apply _root_.GoldbergRevisited.goldberg6XI_fillsSpace <;> assumption

/-- **6-XII fills space** -/
theorem goldberg6XII_fillsSpace :
    FillsSpace (goldberg6XII) := by
  exact _root_.GoldbergRevisited.goldberg6XII_fillsSpace

/-- **6-XIII fills space** -/
theorem goldberg6XIII_fillsSpace :
    FillsSpace (goldberg6XIII) := by
  exact _root_.GoldbergRevisited.goldberg6XIII_fillsSpace

/-- **6-XIV fills space** -/
theorem goldberg6XIV_fillsSpace (a : ℝ) (ha0 : -1 < a) (ha1 : a < 0) :
    FillsSpace (goldberg6XIV a) := by
  apply _root_.GoldbergRevisited.goldberg6XIV_fillsSpace <;> assumption

/-- **6-XV fills space** -/
theorem goldberg6XV_fillsSpace (a h ζ : ℝ) (ha : 0 < a) (hh : 0 < h) (hζ : 2 * a + h < ζ) :
    FillsSpace (goldberg6XV a h ζ) := by
  apply _root_.GoldbergRevisited.goldberg6XV_fillsSpace <;> assumption

/-- **6-XVI (the clam) fills space** -/
theorem goldberg6XVI_fillsSpace :
    FillsSpace (goldberg6XVI) := by
  exact _root_.GoldbergRevisited.goldberg6XVI_fillsSpace

/-- **6-XVII fills space** -/
theorem goldberg6XVII_fillsSpace (t : ℝ) (ht : 0 < t) :
    FillsSpace (goldberg6XVII t) := by
  apply _root_.GoldbergRevisited.goldberg6XVII_fillsSpace <;> assumption

/-- **6-XVIII fills space** -/
theorem goldberg6XVIII_fillsSpace (w b c L dx : ℝ) (hw : 0 < w) (hb : 0 < b) (hc : 0 < c) (hL : 0 < L) :
    FillsSpace (goldberg6XVIII w b c L dx) := by
  apply _root_.GoldbergRevisited.goldberg6XVIII_fillsSpace <;> assumption

/-- **6-XIX fills space** -/
theorem goldberg6XIX_fillsSpace (w c L dx e : ℝ) (hw : 0 < w) (hc : 0 < c) (hL : 0 < L) (he : 0 < e) (hew : e < w) :
    FillsSpace (goldberg6XIX w c L dx e) := by
  apply _root_.GoldbergRevisited.goldberg6XIX_fillsSpace <;> assumption

/-- **6-XX fills space** -/
theorem goldberg6XX_fillsSpace :
    FillsSpace (goldberg6XX) := by
  exact _root_.GoldbergRevisited.goldberg6XX_fillsSpace

/-- **6-XX-0 fills space** (rebuilt from the drawing and caption) -/
theorem goldberg6XX0_fillsSpace (lam : ℝ) (hl : 0 < lam) :
    FillsSpace (goldberg6XX0 lam) := by
  apply _root_.GoldbergRevisited.goldberg6XX0_fillsSpace <;> assumption

/-- **6-XXI (1980) fills space** -/
theorem goldberg6XXI_fillsSpace (lam : ℝ) (hl : 0 < lam) :
    FillsSpace (goldberg6XXI lam) := by
  apply _root_.GoldbergRevisited.goldberg6XXI_fillsSpace <;> assumption

/-- **the one lemma of the mirror arguments**: an isometric image (mirrors included) of a space-filler fills space -/
theorem fillsSpace_isometry_image (g : Space ≃ᵃⁱ[ℝ] Space) (P : Set Space) (hP : FillsSpace P) :
    FillsSpace (g '' P) := by
  exact _root_.GoldbergRevisited.fillsSpace_image g hP

/-- **6-III-1 with `k < 0` fills space** (the mirror image of the member `-k`) -/
theorem goldberg6III1_fillsSpace_neg (X x₀ H m k : ℝ) (hx : 0 < x₀) (hX : x₀ < X) (hH : 0 < H) (hm : 0 < m)
    (hk : k < 0) (hkm : -x₀ < k * m) :
    FillsSpace (goldberg6III1 X x₀ H m k) := by
  exact _root_.GoldbergRevisited.goldberg6III1_neg_fillsSpace X x₀ H m k hx hX hH hm hk hkm

/-- **the cuts of 6-III beyond the wide face (`k m ≥ X`) fill space** -/
theorem goldberg6IIIWide_fillsSpace (X x₀ H m k : ℝ) (hx : 0 < x₀) (hX : x₀ < X) (hH : 0 < H) (hm : 0 < m)
    (hk : X ≤ k * m) :
    FillsSpace (goldberg6IIIWide X x₀ H m k) := by
  exact _root_.GoldbergRevisited.goldberg6IIIWide_fillsSpace X x₀ H m k hx hX hH hm hk

/-- **6-VIII with `a < -1` fills space** (the mirror image of the member `-1 - a`) -/
theorem goldberg6VIIIneg_fillsSpace (r s a : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (ha : a < -1) :
    FillsSpace (goldberg6VIIIneg r s a) := by
  exact _root_.GoldbergRevisited.goldberg6VIIIneg_fillsSpace h1 h2 ha

/-- **6-X with `a > 1` fills space** (the mirror image of the member `1 / a`) -/
theorem goldberg6XA_fillsSpace (r s a : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (ha : 1 < a) :
    FillsSpace (goldberg6XA r s a) := by
  exact _root_.GoldbergRevisited.goldberg6XA_fillsSpace h1 h2 ha

/-- **6-X with `a < -2` fills space** (a turn of the member `-1 / (1 + a)` about the 3-fold axis) -/
theorem goldberg6XB_fillsSpace (r s a : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (ha : a < -2) :
    FillsSpace (goldberg6XB r s a) := by
  exact _root_.GoldbergRevisited.goldberg6XB_fillsSpace h1 h2 ha

/-- **6-X with `-2 < a < -1/2` fills space** (the mirror image of the member `-1 - a`) -/
theorem goldberg6XC_fillsSpace (r s a : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (ha0 : -2 < a) (ha1 : a < -1 / 2) :
    FillsSpace (goldberg6XC r s a) := by
  exact _root_.GoldbergRevisited.goldberg6XC_fillsSpace h1 h2 ha0 ha1

/-- **6-XI with `-1 < m < 0` fills space** (the mirror image of the member `-m`) -/
theorem goldberg6XI_fillsSpace_neg (m : ℝ) (hm0 : -1 < m) (hm1 : m < 0) :
    FillsSpace (goldberg6XI m) := by
  exact _root_.GoldbergRevisited.goldberg6XI_neg_fillsSpace hm0 hm1

/-- **6-XVII with `t < 0` fills space** (the mirror image of the member `-t`) -/
theorem goldberg6XVIIneg_fillsSpace (t : ℝ) (ht : t < 0) :
    FillsSpace (goldberg6XVIIneg t) := by
  exact _root_.GoldbergRevisited.goldberg6XVIIneg_fillsSpace ht

/-! ## Proposition 6: chirality and directly congruent copies; Theorem 2: Goldberg's table -/

/-- **6-I is chiral, and fills space by directly congruent copies** (the representative of Table 4) -/
theorem goldberg6I_direct :
    ¬ Achiral (goldberg6I 4 5 3 1 2 1 1 3) ∧ FillsSpaceDirect (goldberg6I 4 5 3 1 2 1 1 3) := by
  exact _root_.GoldbergRevisited.Prop6.goldberg6I_direct

/-- **6-III-1 is chiral, and fills space by directly congruent copies** (the representative of Table 4) -/
theorem goldberg6III1_direct :
    ¬ Achiral (goldberg6III1 3 2 2 2 (1 / 2)) ∧ FillsSpaceDirect (goldberg6III1 3 2 2 2 (1 / 2)) := by
  exact _root_.GoldbergRevisited.Prop6.goldberg6III1_direct

/-- **6-III-0 is chiral, and fills space by directly congruent copies** (the representative of Table 4) -/
theorem goldberg6III0_direct :
    ¬ Achiral (goldberg6III0 3 2 2 2) ∧ FillsSpaceDirect (goldberg6III0 3 2 2 2) := by
  exact _root_.GoldbergRevisited.Prop6.goldberg6III0_direct

/-- **6-IV-1 is chiral, and fills space by directly congruent copies** (the representative of Table 4) -/
theorem goldberg6IV1_direct :
    ¬ Achiral (goldberg6IV1 (1 / 2) (1 / 4) 2) ∧ FillsSpaceDirect (goldberg6IV1 (1 / 2) (1 / 4) 2) := by
  exact _root_.GoldbergRevisited.Prop6.goldberg6IV1_direct

/-- **6-IV-0 is chiral, and fills space by directly congruent copies** (the representative of Table 4) -/
theorem goldberg6IV0_direct :
    ¬ Achiral (goldberg6IV0 (1 / 2) (1 / 4)) ∧ FillsSpaceDirect (goldberg6IV0 (1 / 2) (1 / 4)) := by
  exact _root_.GoldbergRevisited.Prop6.goldberg6IV0_direct

/-- **6-X is chiral, and fills space by directly congruent copies** (the representative of Table 4) -/
theorem goldberg6X_direct :
    ¬ Achiral (goldberg6X 2 0 (1 / 3)) ∧ FillsSpaceDirect (goldberg6X 2 0 (1 / 3)) := by
  exact _root_.GoldbergRevisited.Prop6.goldberg6X_direct

/-- **6-XV is chiral, and fills space by directly congruent copies** (the representative of Table 4) -/
theorem goldberg6XV_direct :
    ¬ Achiral (goldberg6XV (1 / 2) 1 3) ∧ FillsSpaceDirect (goldberg6XV (1 / 2) 1 3) := by
  exact _root_.GoldbergRevisited.Prop6.goldberg6XV_direct

/-- **6-XVIII is chiral, and fills space by directly congruent copies** (the representative of Table 4) -/
theorem goldberg6XVIII_direct :
    ¬ Achiral (goldberg6XVIII 1 1 1 3 0) ∧ FillsSpaceDirect (goldberg6XVIII 1 1 1 3 0) := by
  exact _root_.GoldbergRevisited.Prop6.goldberg6XVIII_direct

/-- **6-XIX is chiral, and fills space by directly congruent copies** (the representative of Table 4) -/
theorem goldberg6XIX_direct :
    ¬ Achiral (goldberg6XIX 1 2 2 0 (1 / 2)) ∧ FillsSpaceDirect (goldberg6XIX 1 2 2 0 (1 / 2)) := by
  exact _root_.GoldbergRevisited.Prop6.goldberg6XIX_direct

/-- **6-XVII is chiral (at `t = 1`), and every member fills space by directly congruent copies** -/
theorem goldberg6XVII_direct :
    ¬ Achiral (goldberg6XVII 1) ∧ ∀ t : ℝ, 0 < t → FillsSpaceDirect (goldberg6XVII t) := by
  exact _root_.GoldbergRevisited.Prop6.goldberg6XVII_direct

/-- **6-II-1 is achiral, and fills space by directly congruent copies** -/
theorem goldberg6II1_direct (p q s h : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (hh : 2 * (s * p) < h) :
    Achiral (goldberg6II1 p q s h) ∧ FillsSpaceDirect (goldberg6II1 p q s h) := by
  exact _root_.GoldbergRevisited.Prop6.goldberg6II1_direct p q s h hp hq hs hh

/-- **6-II-0 is achiral, and fills space by directly congruent copies** -/
theorem goldberg6II0_direct (p q s : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    Achiral (goldberg6II0 p q s) ∧ FillsSpaceDirect (goldberg6II0 p q s) := by
  exact _root_.GoldbergRevisited.Prop6.goldberg6II0_direct p q s hp hq hs

/-- **6-V-1 is achiral, and fills space by directly congruent copies** -/
theorem goldberg6V1_direct (α β t : ℝ) (ht : |α| + |β| < t) :
    Achiral (goldberg6V1 α β t) ∧ FillsSpaceDirect (goldberg6V1 α β t) := by
  exact _root_.GoldbergRevisited.Prop6.goldberg6V1_direct α β t ht

/-- **6-V-0 is achiral, and fills space by directly congruent copies** -/
theorem goldberg6V0_direct (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    Achiral (goldberg6V0 α β) ∧ FillsSpaceDirect (goldberg6V0 α β) := by
  exact _root_.GoldbergRevisited.Prop6.goldberg6V0_direct α β hα hβ

/-- **6-VI is achiral, and fills space by directly congruent copies** -/
theorem goldberg6VI_direct :
    Achiral (goldberg6VI) ∧ FillsSpaceDirect (goldberg6VI) := by
  exact _root_.GoldbergRevisited.Prop6.goldberg6VI_direct

/-- **6-VII is achiral, and fills space by directly congruent copies** -/
theorem goldberg6VII_direct (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    Achiral (goldberg6VII r s) ∧ FillsSpaceDirect (goldberg6VII r s) := by
  exact _root_.GoldbergRevisited.Prop6.goldberg6VII_direct r s h1 h2

/-- **6-VIII is achiral, and fills space by directly congruent copies** (`a = 1`) -/
theorem goldberg6VIII_direct (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    Achiral (goldberg6VIII r s 1) ∧ FillsSpaceDirect (goldberg6VIII r s 1) := by
  exact _root_.GoldbergRevisited.Prop6.goldberg6VIII_direct r s h1 h2

/-- **6-IX is achiral, and fills space by directly congruent copies** -/
theorem goldberg6IX_direct :
    Achiral (goldberg6IX) ∧ FillsSpaceDirect (goldberg6IX) := by
  exact _root_.GoldbergRevisited.Prop6.goldberg6IX_direct

/-- **6-XI is achiral, and fills space by directly congruent copies** -/
theorem goldberg6XI_direct (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m < 1) :
    Achiral (goldberg6XI m) ∧ FillsSpaceDirect (goldberg6XI m) := by
  exact _root_.GoldbergRevisited.Prop6.goldberg6XI_direct m hm0 hm1

/-- **6-XII is achiral, and fills space by directly congruent copies** -/
theorem goldberg6XII_direct :
    Achiral (goldberg6XII) ∧ FillsSpaceDirect (goldberg6XII) := by
  exact _root_.GoldbergRevisited.Prop6.goldberg6XII_direct

/-- **6-XIII is achiral, and fills space by directly congruent copies** -/
theorem goldberg6XIII_direct :
    Achiral (goldberg6XIII) ∧ FillsSpaceDirect (goldberg6XIII) := by
  exact _root_.GoldbergRevisited.Prop6.goldberg6XIII_direct

/-- **6-XIV is achiral, and fills space by directly congruent copies** (`a = -1/2`) -/
theorem goldberg6XIV_direct :
    Achiral (goldberg6XIV (-1 / 2)) ∧ FillsSpaceDirect (goldberg6XIV (-1 / 2)) := by
  exact _root_.GoldbergRevisited.Prop6.goldberg6XIV_direct

/-- **6-XVI is achiral, and fills space by directly congruent copies** -/
theorem goldberg6XVI_direct :
    Achiral (goldberg6XVI) ∧ FillsSpaceDirect (goldberg6XVI) := by
  exact _root_.GoldbergRevisited.Prop6.goldberg6XVI_direct

/-- **6-XX is achiral, and fills space by directly congruent copies** -/
theorem goldberg6XX_direct :
    Achiral (goldberg6XX) ∧ FillsSpaceDirect (goldberg6XX) := by
  exact _root_.GoldbergRevisited.Prop6.goldberg6XX_direct

/-- **6-XX-0 is achiral, and fills space by directly congruent copies** -/
theorem goldberg6XX0_direct (lam : ℝ) (hl : 0 < lam) :
    Achiral (goldberg6XX0 lam) ∧ FillsSpaceDirect (goldberg6XX0 lam) := by
  exact _root_.GoldbergRevisited.Prop6.goldberg6XX0_direct lam hl

/-- **6-XXI is achiral, and fills space by directly congruent copies** -/
theorem goldberg6XXI_direct (lam : ℝ) (hl : 0 < lam) :
    Achiral (goldberg6XXI lam) ∧ FillsSpaceDirect (goldberg6XXI lam) := by
  exact _root_.GoldbergRevisited.Prop6.goldberg6XXI_direct lam hl

/-- **Theorem 2, Goldberg's table**: every cell of every entry holds at the representative of Table 4 (the printed number of edges, four fewer vertices, six faces, the face type of the name), except the edge count of 6-XIV -/
theorem goldberg_table :
    ∀ c ∈ hexaTable, c.sym ≠ "6-XIV" → c.holds := by
  exact _root_.GoldbergRevisited.Prop6.goldberg_table

/-- **the correction of 6-XIV**: 11 edges and 7 vertices; the printed 12 fails -/
theorem goldberg6XIV_edges :
    HexaCell.holds ⟨"6-XIV", goldberg6XIV (-1 / 2), 11, 0⟩ ∧
      ∀ c ∈ hexaTable, c.sym = "6-XIV" → ¬ c.holds := by
  exact _root_.GoldbergRevisited.Prop6.goldberg6XIV_edges

/-- **§3: the other two cases of the cut of the trapezoidal prism** (`k = X/m`: 11 edges; `k > X/m`: 12 edges) -/
theorem goldberg6III_cases :
    HexaCell.holds ⟨"6-III, k = X/m", goldberg6IIIWide 3 2 2 2 (3 / 2), 11, 0⟩ ∧
      HexaCell.holds ⟨"6-III, k > X/m", goldberg6IIIWide 3 2 2 2 3, 12, 0⟩ := by
  exact _root_.GoldbergRevisited.Prop6.goldberg6III_cases

/-- **§4: the five points span a tetrahedron**: 4 corners, 6 edges, 4 faces -/
theorem cubeDiagonalPart_faces :
    (cubeDiagonalPart.extremePoints ℝ).ncard = 4 ∧ faceNum cubeDiagonalPart 2 = 6 ∧
      ∑ k ∈ Finset.Icc 3 8, faceNum cubeDiagonalPart k = 4 := by
  exact _root_.GoldbergRevisited.Prop6.cubeDiagonalPart_faces

/-- **§6: the five points span a hexahedron with 9 edges**, not the 12 of the caption it is given for -/
theorem truncOctPart_edges :
    HexaCell.holds ⟨"§6", truncOctPart, 9, 0⟩ ∧ ¬ HexaCell.holds ⟨"§6", truncOctPart, 12, 0⟩ := by
  exact _root_.GoldbergRevisited.Prop6.truncOctPart_edges

/-- **Goldberg's fractions** (Theorem 2): at the representatives of Table 4, `n` copies of each piece fill its parent,
for every row of `hexaParents` -/
theorem goldberg_fractions : ∀ r ∈ hexaParents, FilledBy r.2.1 r.2.2.1 r.2.2.2 := by
  exact _root_.GoldbergRevisited.hexa_fractions

/-- **6-XV is half of 5-XII**, for every member -/
theorem goldberg6XV_half {a h ζ : ℝ} (ha : 0 < a) (hh : 0 < h) (hζ : 2 * a + h < ζ) :
    FilledBy (goldberg6XV a h ζ) 2 (goldberg5XII a h) := by
  exact _root_.GoldbergRevisited.g6XV_filled ha hh hζ

/-- **6-XVII is half of the clam 6-XVI**, for every member -/
theorem goldberg6XVII_half {t : ℝ} (ht : 0 < t) : FilledBy (goldberg6XVII t) 2 goldberg6XVI := by
  exact _root_.GoldbergRevisited.g6XVII_filled ht

/-- **6-XXI is a third of the seven-cube cluster** (1980; at `λ = 1`) -/
theorem goldberg6XXI_third : FilledBy (goldberg6XXI 1) 3 sevenCubeCluster := by
  exact _root_.GoldbergRevisited.g6XXI_fill

/-- **§6: the five points are not 1/24 of the truncated octahedron** (their solid has volume `1`, not `32/24`) -/
theorem truncOctPart_not_fraction : ¬ FilledBy truncOctPart 24 truncOct := by
  exact _root_.GoldbergRevisited.truncOctPart_not_filled

/-- **6-XI with `m` and `-m`**: `goldberg6XI m` is the mirror `x ↔ y` of `goldberg6XI (-m)` -/
theorem goldberg6XI_neg_image (m : ℝ) :
    goldberg6XI m = (fun p : Space => !₂[p 1, p 0, p 2]) '' goldberg6XI (-m) := by
  exact _root_.GoldbergRevisited.goldberg6XI_neg_image m

/-- **6-XVII with `t < 0` as an image**: `goldberg6XVIIneg t` is the mirror `y ↔ z` of `goldberg6XVII (-t)` -/
theorem goldberg6XVIIneg_image (t : ℝ) :
    goldberg6XVIIneg t = (fun p : Space => !₂[p 0, p 2, p 1]) '' goldberg6XVII (-t) := by
  exact _root_.GoldbergRevisited.goldberg6XVIIneg_image t

/-- **6-III-1 with `k` and `-k`**: `goldberg6III1 X x₀ H m k` is the mirror `y ↦ -y` of the cut with `-k` -/
theorem goldberg6III1_neg_image (X x₀ H m k : ℝ) :
    goldberg6III1 X x₀ H m k = (fun p : Space => !₂[p 0, -p 1, p 2]) '' goldberg6III1 X x₀ H m (-k) := by
  exact _root_.GoldbergRevisited.goldberg6III1_neg_image X x₀ H m k

/-- **6-VIII with `a < -1` as an image**: `goldberg6VIIIneg r s a` is the mirror `x ↔ y` of the member `-1 - a` -/
theorem goldberg6VIIIneg_image (r s a : ℝ) (ha : a ≠ 0) :
    goldberg6VIIIneg r s a = (fun p : Space => !₂[p 1, p 0, p 2]) '' goldberg6VIII r s (-1 - a) := by
  exact _root_.GoldbergRevisited.goldberg6VIIIneg_image r s a ha

/-- **6-X with `a > 1` as an image**: `goldberg6XA r s a` is the mirror `x ↔ z` of the member `1 / a` -/
theorem goldberg6XA_image (r s a : ℝ) (ha : 1 < a) :
    goldberg6XA r s a = (fun p : Space => !₂[p 2, p 1, p 0]) '' goldberg6X r s (1 / a) := by
  exact _root_.GoldbergRevisited.goldberg6XA_image r s a ha

/-- **6-X with `a < -2` as an image**: `goldberg6XB r s a` is the turn `(x, y, z) ↦ (y, z, x)` of the member
`-1 / (1 + a)` -/
theorem goldberg6XB_image (r s a : ℝ) (ha : a < -2) :
    goldberg6XB r s a = (fun p : Space => !₂[p 1, p 2, p 0]) '' goldberg6X r s (-1 / (1 + a)) := by
  exact _root_.GoldbergRevisited.goldberg6XB_image r s a ha

/-- **6-X with `-2 < a < -1/2` as an image**: `goldberg6XC r s a` is the mirror `x ↔ y` of the member `-1 - a` -/
theorem goldberg6XC_image (r s a : ℝ) (ha0 : -2 < a) (ha1 : a < -1 / 2) :
    goldberg6XC r s a = (fun p : Space => !₂[p 1, p 0, p 2]) '' goldberg6X r s (-1 - a) := by
  exact _root_.GoldbergRevisited.goldberg6XC_image r s a ha0 ha1

/-- **6-XX-1 (rebuilt from the drawing) fills space**, every member `H > 0`, `H/2 ≤ a ≤ H` -/
theorem goldberg6XX1_fillsSpace (a H : ℝ) (hH : 0 < H) (h1 : H ≤ 2 * a) (h2 : a ≤ H) :
    FillsSpace (goldberg6XX1 a H) := by
  apply _root_.GoldbergRevisited.goldberg6XX1_fillsSpace <;> assumption

/-- **6-XX-2 (rebuilt from the drawing) fills space**, every member `k, h > 0` -/
theorem goldberg6XX2_fillsSpace (k h : ℝ) (hk : 0 < k) (hh : 0 < h) :
    FillsSpace (goldberg6XX2 k h) := by
  apply _root_.GoldbergRevisited.goldberg6XX2_fillsSpace <;> assumption

/-- **6-XX-1 is achiral, and fills space by directly congruent copies**, every member -/
theorem goldberg6XX1_direct (a H : ℝ) (hH : 0 < H) (h1 : H ≤ 2 * a) (h2 : a ≤ H) :
    Achiral (goldberg6XX1 a H) ∧ FillsSpaceDirect (goldberg6XX1 a H) := by
  exact _root_.GoldbergRevisited.goldberg6XX1_achiral_direct hH h1 h2

/-- **6-XX-2 fills space by directly congruent copies** (its tiling uses proper motions only), every member -/
theorem goldberg6XX2_direct (k h : ℝ) (hk : 0 < k) (hh : 0 < h) : FillsSpaceDirect (goldberg6XX2 k h) := by
  exact _root_.GoldbergRevisited.goldberg6XX2_fillsSpaceDirect' hk hh

/-- **6-XX-0 is the end member `a = H` of 6-XX-1**: 6-XX-0 with stretch `√2 H` is the image of 6-XX-1 with `a = H`
under the point map `x ↦ (-x₀ + x₁, √2 H - √2 x₂, 1 - x₀ - x₁)` -/
theorem goldberg6XX0_eq_image (H : ℝ) :
    goldberg6XX0 (Real.sqrt 2 * H) = (fun x : Space => !₂[-x 0 + x 1, Real.sqrt 2 * H - Real.sqrt 2 * x 2, 1 - x 0 - x 1]) ''
      goldberg6XX1 H H := by
  rw [_root_.GoldbergRevisited.goldberg6XX0_eq_image]
  congr 1
  funext x
  exact xx0Map_apply H x

/-- the point map of `goldberg6XX0_eq_image` multiplies every distance by `√2`: it is a similarity -/
theorem goldberg6XX0_map_dist (H : ℝ) (x y : Space) :
    dist (!₂[-x 0 + x 1, Real.sqrt 2 * H - Real.sqrt 2 * x 2, 1 - x 0 - x 1] : Space)
      (!₂[-y 0 + y 1, Real.sqrt 2 * H - Real.sqrt 2 * y 2, 1 - y 0 - y 1]) = Real.sqrt 2 * dist x y := by
  rw [← xx0Map_apply, ← xx0Map_apply]
  exact xx0Map_dist H x y

/-- **the cut scope** (6-VII/6-VIII): among the positions `-1 < a < 0` (the half-planes cut the small triangles) the part has at most six faces only for `a = -1/2` -/
theorem cutPiece_isInter_six_iff (a : ℝ) (h1 : -1 < a) (h0 : a < 0) :
    IsInter 6 (cutPiece a) ↔ a = -1 / 2 := by
  exact _root_.GoldbergRevisited.cutPiece_isInter_six_iff h1 h0

/-- every position `-1 < a < 0` gives at most seven faces -/
theorem cutPiece_cut_seven (a : ℝ) (h1 : -1 < a) (h0 : a < 0) :
    IsInter 7 (cutPiece a) := by
  exact _root_.GoldbergRevisited.cutPiece_cut_seven h1 h0

/-- at `a = -1/2` exactly six faces -/
theorem cutPiece_mid :
    IsInter 6 (cutPiece (-1 / 2)) ∧ ¬ IsInter 5 (cutPiece (-1 / 2)) := by
  exact _root_.GoldbergRevisited.cutPiece_mid

/-- for `a > 0` (no small triangle cut) exactly six faces -/
theorem cutPiece_noncut (a : ℝ) (h0 : 0 < a) :
    IsInter 6 (cutPiece a) ∧ ¬ IsInter 5 (cutPiece a) := by
  exact _root_.GoldbergRevisited.cutPiece_noncut h0

/-- at the boundary position `a = 0` exactly six faces -/
theorem cutPiece_zero :
    IsInter 6 (cutPiece 0) ∧ ¬ IsInter 5 (cutPiece 0) := by
  exact _root_.GoldbergRevisited.cutPiece_zero

/-- at the boundary position `a = -1` exactly six faces -/
theorem cutPiece_neg_one :
    IsInter 6 (cutPiece (-1)) ∧ ¬ IsInter 5 (cutPiece (-1)) := by
  exact _root_.GoldbergRevisited.cutPiece_neg_one

/-- **the cut scope in every nondegenerate trigonal rhombohedron** (with `r, s = -1, 1`: 6-XIII/6-XIV) -/
theorem rhombCut_isInter_six_iff (r s a : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (ha1 : -1 < a) (ha0 : a < 0) :
    IsInter 6 (rhombCut r s a) ↔ a = -1 / 2 := by
  rw [rhombCut_eq r s h1 h2]; exact rhombPiece_isInter_six_iff r s h1 h2 ha1 ha0

/-- in every rhombohedron, every position `-1 < a < 0` gives at most seven faces -/
theorem rhombCut_cut_seven (r s a : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (ha1 : -1 < a) (ha0 : a < 0) :
    IsInter 7 (rhombCut r s a) := by
  rw [rhombCut_eq r s h1 h2]; exact rhombPiece_cut_seven r s h1 h2 ha1 ha0

/-- in every rhombohedron, at `a = -1/2` exactly six faces -/
theorem rhombCut_mid (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    IsInter 6 (rhombCut r s (-1 / 2)) ∧ ¬ IsInter 5 (rhombCut r s (-1 / 2)) := by
  rw [rhombCut_eq r s h1 h2]; exact rhombPiece_mid r s h1 h2

/-- in every rhombohedron, for `a > 0` exactly six faces -/
theorem rhombCut_noncut (r s a : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (ha : 0 < a) :
    IsInter 6 (rhombCut r s a) ∧ ¬ IsInter 5 (rhombCut r s a) := by
  rw [rhombCut_eq r s h1 h2]; exact rhombPiece_noncut r s h1 h2 ha

/-- in every rhombohedron, at `a = 0` exactly six faces -/
theorem rhombCut_zero (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    IsInter 6 (rhombCut r s 0) ∧ ¬ IsInter 5 (rhombCut r s 0) := by
  rw [rhombCut_eq r s h1 h2]; exact rhombPiece_zero r s h1 h2

/-- in every rhombohedron, at `a = -1` exactly six faces -/
theorem rhombCut_neg_one (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    IsInter 6 (rhombCut r s (-1)) ∧ ¬ IsInter 5 (rhombCut r s (-1)) := by
  rw [rhombCut_eq r s h1 h2]; exact rhombPiece_neg_one r s h1 h2

/-- **6-VII is the part at `a = -1/2`** -/
theorem goldberg6VII_eq_rhombCut (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    goldberg6VII r s = rhombCut r s (-1 / 2) := by
  rw [rhombCut_eq r s h1 h2, rhombPiece_half_eq]

/-- **6-XIII is the mirror image (`y ↔ z`) of the part at `a = -1/2` in the rhombohedron `r, s = -1, 1`** -/
theorem goldberg6XIII_eq_rhombCut :
    goldberg6XIII = (fun p : Space => !₂[p 0, p 2, p 1]) '' rhombCut (-1) 1 (-1 / 2) := by
  rw [rhombCut_eq (-1) 1 (by norm_num) (by norm_num), goldberg6XIII_eq_rhomb]
  congr 1
  funext p
  ext i; fin_cases i <;> simp [isoR_coord, swapYZ]

/-- **6-VII has exactly six faces** -/
theorem goldberg6VII_six (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    IsInter 6 (goldberg6VII r s) ∧ ¬ IsInter 5 (goldberg6VII r s) := by
  exact _root_.GoldbergRevisited.goldberg6VII_six r s h1 h2

/-- **6-XIII has exactly six faces** -/
theorem goldberg6XIII_six :
    IsInter 6 goldberg6XIII ∧ ¬ IsInter 5 goldberg6XIII := by
  exact _root_.GoldbergRevisited.goldberg6XIII_six

/-- **6-VIII is the part for `a > 0`** -/
theorem goldberg6VIII_eq_rhombCut (r s a : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (ha : 0 < a) :
    goldberg6VIII r s a = rhombCut r s a := by
  rw [rhombCut_eq r s h1 h2, rhombPiece_pos_eq r s h1 h2 ha]

/-- **6-XIV is the mirror image (`y ↔ z`) of the part for `b = -a/(1+a) > 0` in the rhombohedron `r, s = -1, 1`** -/
theorem goldberg6XIV_eq_rhombCut (a : ℝ) (ha0 : -1 < a) (ha1 : a < 0) :
    goldberg6XIV a = (fun p : Space => !₂[p 0, p 2, p 1]) '' rhombCut (-1) 1 (-a / (1 + a)) := by
  rw [rhombCut_eq (-1) 1 (by norm_num) (by norm_num), goldberg6XIV_eq_rhomb ha0 ha1]
  congr 1
  funext p
  ext i; fin_cases i <;> simp [isoR_coord, swapYZ]

/-- **6-VIII has exactly six faces** -/
theorem goldberg6VIII_six (r s a : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (ha : 0 < a) :
    IsInter 6 (goldberg6VIII r s a) ∧ ¬ IsInter 5 (goldberg6VIII r s a) := by
  exact _root_.GoldbergRevisited.goldberg6VIII_six r s h1 h2 ha

/-- **6-XIV has exactly six faces** -/
theorem goldberg6XIV_six (a : ℝ) (ha0 : -1 < a) (ha1 : a < 0) :
    IsInter 6 (goldberg6XIV a) ∧ ¬ IsInter 5 (goldberg6XIV a) := by
  exact _root_.GoldbergRevisited.goldberg6XIV_six ha0 ha1

open DehnCanon (dehnSet IsPoly)
/-- **a convex polytope with a lattice-periodic tiling of space by congruent copies has Dehn invariant zero**: the copies
are `G (k, x)`, `k < m`, `x` an integer vector, `G (k, x)` being `G (k, 0)` moved by `∑ x r • v r`; `d`: the dual vectors -/
theorem periodicTiling_dehnSet (v d : Fin 3 → Space) (hvd : ∀ r s, inner ℝ (d r) (v s) = if r = s then (1 : ℝ) else 0)
    {m : ℕ} {P : Set Space} (hP : IsPoly P) (G : Fin m × (Fin 3 → ℤ) → Space ≃ᵃⁱ[ℝ] Space)
    (hG : ∀ k x z, G (k, x) z = (∑ r, (x r : ℝ) • v r) + G (k, 0) z) (ht : IsTiling P G) : dehnSet P = 0 :=
  dehnSet_eq_zero_of_isTiling ⟨v, d, hvd⟩ hP G hG ht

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
    (∀ lam : ℝ, 0 < lam → dehnSet (goldberg6XX0 lam) = 0) ∧ (∀ lam : ℝ, 0 < lam → dehnSet (goldberg6XXI lam) = 0) :=
  ⟨goldberg6I_dehnSet, goldberg6II1_dehnSet, goldberg6II0_dehnSet, goldberg6III1_dehnSet, goldberg6III0_dehnSet,
    goldberg6IV1_dehnSet, goldberg6IV0_dehnSet, goldberg6V1_dehnSet, goldberg6V0_dehnSet, goldberg6VI_dehnSet,
    goldberg6VII_dehnSet, goldberg6VIII_dehnSet, goldberg6IX_dehnSet, goldberg6X_dehnSet, goldberg6XI_dehnSet,
    goldberg6XII_dehnSet, truncOct_dehnSet, goldberg6XIII_dehnSet, goldberg6XIV_dehnSet,
    fun _ _ _ ha hh hζ => goldberg6XV_dehnSet ha hh hζ, goldberg6XVI_dehnSet, fun _ ht => goldberg6XVII_dehnSet ht,
    goldberg6XVIII_dehnSet, goldberg6XIX_dehnSet, goldberg6XX_dehnSet, goldberg6XX0_dehnSet, goldberg6XXI_dehnSet⟩

/-- **Proposition 6 at the second rational point** of the eight chiral representatives: the piece fills space by directly
congruent copies and its Dehn invariant is zero (6-I, 6-III-1, 6-III-0, 6-IV-1, 6-IV-0, 6-X, 6-XVIII, 6-XIX) -/
theorem goldbergHexahedra_second :
    (FillsSpaceDirect (goldberg6I 3 4 4 (-1) 2 2 (-1) 4) ∧ dehnSet (goldberg6I 3 4 4 (-1) 2 2 (-1) 4) = 0) ∧
    (FillsSpaceDirect (goldberg6III1 4 3 3 1 1) ∧ dehnSet (goldberg6III1 4 3 3 1 1) = 0) ∧ (FillsSpaceDirect (goldberg6III0 4 3 3 1) ∧ dehnSet (goldberg6III0 4 3 3 1) = 0) ∧
    (FillsSpaceDirect (goldberg6IV1 (1 / 3) (1 / 5) (3 / 2)) ∧ dehnSet (goldberg6IV1 (1 / 3) (1 / 5) (3 / 2)) = 0) ∧
    (FillsSpaceDirect (goldberg6IV0 (1 / 3) (1 / 5)) ∧ dehnSet (goldberg6IV0 (1 / 3) (1 / 5)) = 0) ∧ (FillsSpaceDirect (goldberg6X 3 1 (1 / 4)) ∧ dehnSet (goldberg6X 3 1 (1 / 4)) = 0) ∧
    (FillsSpaceDirect (goldberg6XVIII 2 1 3 2 1) ∧ dehnSet (goldberg6XVIII 2 1 3 2 1) = 0) ∧ (FillsSpaceDirect (goldberg6XIX 2 1 3 1 1) ∧ dehnSet (goldberg6XIX 2 1 3 1 1) = 0) :=
  ⟨⟨goldberg6I_second_direct, goldberg6I_second_dehnSet⟩, ⟨goldberg6III1_second_direct, goldberg6III1_second_dehnSet⟩,
    ⟨goldberg6III0_second_direct, goldberg6III0_second_dehnSet⟩, ⟨goldberg6IV1_second_direct, goldberg6IV1_second_dehnSet⟩,
    ⟨goldberg6IV0_second_direct, goldberg6IV0_second_dehnSet⟩, ⟨goldberg6X_second_direct, goldberg6X_second_dehnSet⟩,
    ⟨goldberg6XVIII_second_direct, goldberg6XVIII_second_dehnSet⟩, ⟨goldberg6XIX_second_direct, goldberg6XIX_second_dehnSet⟩⟩

end Hexahedra

end GoldbergRevisited
