module

public import GoldbergRevisited.HexaXX1

@[expose] public section

/-!
# 6-XX-0 is the end member of Goldberg's 6-XX-1 family

M. Goldberg, On the space-filling hexahedra, Geom. Dedicata 6 (1977), table p. 103, draws 6-XX-1 ("doubly truncated
isosceles right triangle prism, 11 edges, 1/4 of square prism") and 6-XX-0 ("double triangular pyramid, 9 edges,
1/4 of square prism") on one page. At `a = H` the corners `L'`, `R'` of `goldberg6XX1 a H` meet `L`, `R`, and the
piece has five corners. The map `x ↦ M x + t` with `M = [[-1, 1, 0], [0, 0, -√2], [-1, -1, 0]]` (so `Mᵀ M = 2 I`)
and `t = (0, √2 H, 1)` carries `goldberg6XX1 H H` onto `goldberg6XX0 (√2 H)` (`goldberg6XX0_eq_image`), and it
multiplies every distance by `√2` (`xx0Map_dist`). So every member of 6-XX-0 is similar to the end member of
6-XX-1, and four copies of it fill a square prism (`goldberg6XX1_fillsSpace` at `a = H`): Goldberg's
"1/4 of square prism" holds for 6-XX-0.
-/

namespace GoldbergRevisited

open Set

/-- the similarity `x ↦ M x + (0, √2 H, 1)`, `M = [[-1, 1, 0], [0, 0, -√2], [-1, -1, 0]]` -/
noncomputable def xx0Map (H : ℝ) : Space →ᵃ[ℝ] Space :=
  (colMap !₂[-1, 0, -1] !₂[1, 0, -1] !₂[0, -√2, 0]).toAffineMap + AffineMap.const ℝ Space !₂[0, √2 * H, 1]

theorem xx0Map_apply (H : ℝ) (x : Space) :
    xx0Map H x = !₂[-x 0 + x 1, √2 * H - √2 * x 2, 1 - x 0 - x 1] := by
  ext i
  fin_cases i <;> simp [xx0Map, colMap_apply] <;> ring

theorem xx0Map_pt (H a b c : ℝ) : xx0Map H !₂[a, b, c] = !₂[-a + b, √2 * H - √2 * c, 1 - a - b] := by
  rw [xx0Map_apply]; simp

/-- **the map is a similarity with ratio `√2`** -/
theorem xx0Map_dist (H : ℝ) (x y : Space) : dist (xx0Map H x) (xx0Map H y) = √2 * dist x y := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, xx0Map_apply, xx0Map_apply, ← Real.sqrt_mul (by norm_num)]
  congr 1
  simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs]
  simp
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [h2]

/-- **6-XX-0 is the end member of 6-XX-1**: `goldberg6XX0 (√2 H)` is the image of `goldberg6XX1 H H` under the
similarity `xx0Map H` -/
theorem goldberg6XX0_eq_image (H : ℝ) : goldberg6XX0 (√2 * H) = xx0Map H '' goldberg6XX1 H H := by
  rw [goldberg6XX1, AffineMap.image_convexHull, goldberg6XX0]
  simp only [image_insert_eq, image_singleton, xx0Map_pt]
  congr 1
  have e1 : (!₂[-0 + 0, √2 * H - √2 * H, 1 - 0 - 0] : Space) = !₂[0, 0, 1] := pt3_eq (by ring) (by ring) (by ring)
  have e2 : (!₂[-1 + 0, √2 * H - √2 * H, 1 - 1 - 0] : Space) = !₂[-1, 0, 0] := pt3_eq (by ring) (by ring) (by ring)
  have e3 : (!₂[-0 + 1, √2 * H - √2 * H, 1 - 0 - 1] : Space) = !₂[1, 0, 0] := pt3_eq (by ring) (by ring) (by ring)
  have e4 : (!₂[-0 + 0, √2 * H - √2 * (H - H), 1 - 0 - 0] : Space) = !₂[0, √2 * H, 1] :=
    pt3_eq (by ring) (by ring) (by ring)
  have e5 : (!₂[-(1 / 2) + 1 / 2, √2 * H - √2 * (H / 2), 1 - 1 / 2 - 1 / 2] : Space) = !₂[0, √2 * H / 2, 0] :=
    pt3_eq (by ring) (by ring) (by ring)
  rw [e1, e2, e3, e4, e5]
  ext p
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

#print axioms xx0Map_dist
#print axioms goldberg6XX0_eq_image

end GoldbergRevisited
