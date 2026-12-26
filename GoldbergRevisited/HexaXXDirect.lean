module

public import GoldbergRevisited.DirectPenta
public import GoldbergRevisited.HexaXX2

@[expose] public section

/-!
# 6-XX-1 and 6-XX-2 by directly congruent copies

* `goldberg6XX1_achiral_direct`: 6-XX-1 is mapped onto itself by the mirror `x ↔ y` (its corners are exchanged in
  pairs and `D = (1/2, 1/2, H/2)` is fixed), so it is achiral, and by `fillsSpaceDirect_of_achiral` it fills space by
  directly congruent copies, for every member.
* `goldberg6XX2_fillsSpaceDirect`: the eight motions of the tiling of 6-XX-2 (`xx2_isTiling`) are proper (each linear
  part has determinant `1`), and translations are proper, so 6-XX-2 fills space by directly congruent copies, for
  every member.
-/

namespace GoldbergRevisited

open Set

theorem goldberg6XX1_achiral' (a H : ℝ) :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, idet σ = -1 ∧ σ '' goldberg6XX1 a H = goldberg6XX1 a H := by
  refine ⟨isoR mirXY mirXY_ortho 0, idet_mirXY _, ?_⟩
  set σ := isoR mirXY mirXY_ortho 0
  have e : ∀ x y z : ℝ, σ !₂[x, y, z] = !₂[y, x, z] := by
    intro x y z; ext j; fin_cases j <;> simp [σ, isoR_coord, mirXY]
  rw [goldberg6XX1, image_hull]
  congr 1
  simp only [image_insert_eq, image_singleton, e]
  ext w; simp only [mem_insert_iff, mem_singleton_iff]; tauto

theorem goldberg6XX2_fillsSpaceDirect' {k h : ℝ} (hk : 0 < k) (hh : 0 < h) : FillsSpaceDirect (goldberg6XX2 k h) := by
  refine ⟨_, _, xx2_isTiling hk hh, fun p => ?_⟩
  change idet _ = 1
  rw [idet_trans, idet_constVAdd, one_mul]
  obtain ⟨i, x⟩ := p
  fin_cases i <;> simp [xx2g, idet_refl, idet_isoR, rdet, xx2M1, xx2M2, xx2M3, xx2M4, xx2M5, xx2M6, xx2M7]

/-- **6-XX-1 is achiral, and fills space by directly congruent copies**, every member -/
theorem goldberg6XX1_achiral_direct {a H : ℝ} (hH : 0 < H) (h1 : H ≤ 2 * a) (h2 : a ≤ H) :
    Achiral (goldberg6XX1 a H) ∧ FillsSpaceDirect (goldberg6XX1 a H) := by
  obtain ⟨σ, hσ, hσP⟩ := goldberg6XX1_achiral' a H
  exact ⟨⟨σ, hσ, hσP⟩, fillsSpaceDirect_of_achiral (goldberg6XX1_fillsSpace hH h1 h2) σ hσ hσP⟩

end GoldbergRevisited

#print axioms GoldbergRevisited.goldberg6XX1_achiral_direct
#print axioms GoldbergRevisited.goldberg6XX2_fillsSpaceDirect'
