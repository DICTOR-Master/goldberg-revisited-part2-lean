module

public import GoldbergRevisited.HexaCorners
public import GoldbergRevisited.DirectPenta

@[expose] public section

/-!
# The sixteen achiral hexahedra (paper #134, Proposition 6)

Each of 6-II-1, 6-II-0, 6-V-1, 6-V-0, 6-VI, 6-VII, 6-IX, 6-XI, 6-XII, 6-XIII, 6-XVI, 6-XX, 6-XX-0, 6-XXI is mapped
onto itself by a reflection for every value of its parameters, 6-VIII for `a = 1` and 6-XIV for `a = -1/2` (the
representatives of Table 4): the reflection permutes the corners `c…` (`achiral_perm`).
-/

namespace GoldbergRevisited

open Set

/-- the matrix of the reflection in the plane `y = z` -/
def mirYZ : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
/-- the matrix of the reflection in the plane `x = z` -/
def mirXZ : Fin 3 → Fin 3 → ℝ := ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]]

theorem mirYZ_ortho : OrthoR mirYZ := by simp only [OrthoR, mirYZ]; norm_num
theorem mirXZ_ortho : OrthoR mirXZ := by simp only [OrthoR, mirXZ]; norm_num

theorem idet_mirYZ (t : Space) : idet (isoR mirYZ mirYZ_ortho t) = -1 := by rw [idet_isoR]; simp [rdet, mirYZ]
theorem idet_mirXZ (t : Space) : idet (isoR mirXZ mirXZ_ortho t) = -1 := by rw [idet_isoR]; simp [rdet, mirXZ]

/-- **a reflection permuting the corners maps the hull onto itself** -/
theorem achiral_perm {n : ℕ} (c : Fin n → Space) (σ : Space ≃ᵃⁱ[ℝ] Space) (hσ : idet σ = -1) (π : Fin n → Fin n)
    (hπ : Function.Surjective π) (h : ∀ i, σ (c i) = c (π i)) {P : Set Space} (hP : P = convexHull ℝ (range c)) :
    Achiral P := by
  refine ⟨σ, hσ, ?_⟩
  subst hP
  rw [image_hull, ← range_comp]
  have e : σ ∘ c = c ∘ π := funext h
  rw [e, hπ.range_comp]

macro "mirror_corners" c:ident "," m:ident : tactic =>
  `(tactic| (intro i; fin_cases i <;> ext k <;> fin_cases k <;>
    simp [$c:ident, $m:ident, isoR_coord] <;> ring_nf))

/-- **6-II-1 is achiral**: the reflection in the plane `y = 0` -/
theorem g6II1_achiral (p q s h : ℝ) : Achiral (goldberg6II1 p q s h) :=
  achiral_perm (c6II1 p q s h) (isoR mirY mirY_ortho 0) (idet_mirY _) ![0, 3, 2, 1, 4, 7, 6, 5] (by decide)
    (by mirror_corners c6II1, mirY) (g6II1_hull _ _ _ _)

/-- **6-II-0 is achiral**: the reflection in the plane `y = 0` -/
theorem g6II0_achiral (p q s : ℝ) : Achiral (goldberg6II0 p q s) :=
  achiral_perm (c6II0 p q s) (isoR mirY mirY_ortho 0) (idet_mirY _) ![0, 3, 2, 1, 4, 6, 5] (by decide)
    (by mirror_corners c6II0, mirY) (g6II0_hull _ _ _)

/-- **6-V-1 is achiral**: the reflection in the plane `z = t` -/
theorem g6V1_achiral (α β t : ℝ) : Achiral (goldberg6V1 α β t) :=
  achiral_perm (c6V1 α β t) (isoR mirZ mirZ_ortho !₂[0, 0, 2 * t]) (idet_mirZ _) ![4, 5, 6, 7, 0, 1, 2, 3] (by decide)
    (by mirror_corners c6V1, mirZ) (g6V1_hull _ _ _)

/-- **6-V-0 is achiral**: the reflection in the plane `z = α + β` -/
theorem g6V0_achiral (α β : ℝ) : Achiral (goldberg6V0 α β) :=
  achiral_perm (c6V0 α β) (isoR mirZ mirZ_ortho !₂[0, 0, 2 * (α + β)]) (idet_mirZ _) ![0, 4, 5, 6, 1, 2, 3] (by decide)
    (by mirror_corners c6V0, mirZ) (g6V0_hull _ _)

/-- **6-VI is achiral**: the reflection in the plane `y = z` -/
theorem g6VI_achiral : Achiral (goldberg6VI) :=
  achiral_perm (c6VI) (isoR mirYZ mirYZ_ortho 0) (idet_mirYZ _) ![0, 1, 3, 2, 4] (by decide)
    (by mirror_corners c6VI, mirYZ) (g6VI_hull )

/-- **6-VII is achiral**: the reflection in the plane `x = y` -/
theorem g6VII_achiral (r s : ℝ) : Achiral (goldberg6VII r s) :=
  achiral_perm (c6VII r s) (isoR mirXY mirXY_ortho 0) (idet_mirXY _) ![0, 2, 1, 4, 3, 6, 5, 7] (by decide)
    (by mirror_corners c6VII, mirXY) (g6VII_hull _ _)

/-- **6-VIII is achiral**: the reflection in the plane `x = z` (at `a = 1`) -/
theorem g6VIII_achiral (r s : ℝ) : Achiral (goldberg6VIII r s 1) :=
  achiral_perm (c6VIII r s 1) (isoR mirXZ mirXZ_ortho 0) (idet_mirXZ _) ![0, 1, 4, 5, 2, 3, 6] (by decide)
    (by mirror_corners c6VIII, mirXZ) (g6VIII_hull _ _ _)

/-- **6-IX is achiral**: the reflection in the plane `x = y` -/
theorem g6IX_achiral : Achiral (goldberg6IX) :=
  achiral_perm (c6IX) (isoR mirXY mirXY_ortho 0) (idet_mirXY _) ![0, 1, 3, 2, 4] (by decide)
    (by mirror_corners c6IX, mirXY) (g6IX_hull )

/-- **6-XI is achiral**: the reflection in the plane `z = 0` -/
theorem g6XI_achiral (m : ℝ) : Achiral (goldberg6XI m) :=
  achiral_perm (c6XI m) (isoR mirZ mirZ_ortho 0) (idet_mirZ _) ![0, 1, 3, 2, 4] (by decide)
    (by mirror_corners c6XI, mirZ) (g6XI_hull _)

/-- **6-XII is achiral**: the reflection in the plane `x = 0` -/
theorem g6XII_achiral : Achiral (goldberg6XII) :=
  achiral_perm (c6XII) (isoR mirX mirX_ortho 0) (idet_mirX _) ![0, 1, 2, 4, 3, 6, 5, 7] (by decide)
    (by mirror_corners c6XII, mirX) (g6XII_hull )

/-- **6-XIII is achiral**: the reflection in the plane `x = z` -/
theorem g6XIII_achiral : Achiral (goldberg6XIII) :=
  achiral_perm (c6XIII) (isoR mirXZ mirXZ_ortho 0) (idet_mirXZ _) ![1, 0, 3, 2, 4, 6, 5, 7] (by decide)
    (by mirror_corners c6XIII, mirXZ) (g6XIII_hull )

/-- **6-XIV is achiral**: the reflection in the plane `x = y` (at `a = -1/2`) -/
theorem g6XIV_achiral : Achiral (goldberg6XIV (-1 / 2)) :=
  achiral_perm (c6XIV (-1 / 2)) (isoR mirXY mirXY_ortho 0) (idet_mirXY _) ![2, 3, 0, 1, 4, 5, 6] (by decide)
    (by mirror_corners c6XIV, mirXY) (g6XIV_hull _)

/-- **6-XVI is achiral**: the reflection in the plane `y = z` -/
theorem g6XVI_achiral : Achiral (goldberg6XVI) :=
  achiral_perm (c6XVI) (isoR mirYZ mirYZ_ortho 0) (idet_mirYZ _) ![0, 1, 2, 4, 3] (by decide)
    (by mirror_corners c6XVI, mirYZ) (g6XVI_hull )

/-- **6-XX is achiral**: the reflection in the plane `x = 0` -/
theorem g6XX_achiral : Achiral (goldberg6XX) :=
  achiral_perm (c6XX) (isoR mirX mirX_ortho 0) (idet_mirX _) ![1, 0, 2, 3, 4] (by decide)
    (by mirror_corners c6XX, mirX) (g6XX_hull )

/-- **6-XX-0 is achiral**: the reflection in the plane `x = 0` -/
theorem g6XX0_achiral (lam : ℝ) : Achiral (goldberg6XX0 lam) :=
  achiral_perm (c6XX0 lam) (isoR mirX mirX_ortho 0) (idet_mirX _) ![1, 0, 2, 3, 4] (by decide)
    (by mirror_corners c6XX0, mirX) (g6XX0_hull _)

/-- **6-XXI is achiral**: the reflection in the plane `x = y` -/
theorem g6XXI_achiral (lam : ℝ) : Achiral (goldberg6XXI lam) :=
  achiral_perm (c6XXI lam) (isoR mirXY mirXY_ortho 0) (idet_mirXY _) ![0, 3, 2, 1, 4, 7, 6, 5] (by decide)
    (by mirror_corners c6XXI, mirXY) (g6XXI_hull _)

end GoldbergRevisited
