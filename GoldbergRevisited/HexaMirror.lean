module

public import GoldbergRevisited.HexaPrisms
public import GoldbergRevisited.HexaWedge
public import GoldbergRevisited.HexaClam
public import GoldbergRevisited.HexaCube
public import GoldbergRevisited.HexaRhombo

@[expose] public section

/-!
# The members reached by mirror arguments, and the cuts of 6-III beyond the wide face

Section 3 of paper #134: the members of 6-VIII with `a < -1`, of 6-XI with `m < 0` and of 6-XVII with `t < 0` are
mirror images of stated members; so are 6-III-1 with `k < 0` and the 6-X cuts in the arcs outside `-1/2 < a < 1`.
Each is proved from its partner by one lemma, `fillsSpace_image` (`Transfer.lean`: an isometric image, mirrors
included, of a space-filler fills space), and an identification of corners in explicit coordinates:

* 6-XI, `-1 < m < 0`: the mirror `x ↔ y` of the member `-m` (`goldberg6XI_neg_eq`).
* 6-XVII, `t < 0`: the mirror `y ↔ z` of the member `-t` (`goldberg6XVIIneg_eq`).
* 6-III-1, `k < 0`, `-x₀ < k m`: the mirror `y ↦ -y` of the member `-k` (`goldberg6III1_neg_eq`).
* 6-VIII, `a < -1`: the mirror `x ↔ y` of the member `-1 - a` (`goldberg6VIIIneg_eq`).
* 6-X: for `a > 1` the mirror `x ↔ z` of the member `1 / a`; for `a < -2` the rotation `(x, y, z) ↦ (y, z, x)` about the
  3-fold axis of the member `-1 / (1 + a)`; for `-2 < a < -1/2` the mirror `x ↔ y` of the member `-1 - a`
  (`goldberg6XA_eq`, `goldberg6XB_eq`, `goldberg6XC_eq`).

The cuts `x = k y` of the trapezoidal prism with `k m ≥ X` (beyond the wide face) are not mirror images of stated
members; they follow by the route of 6-III-1 with the lateral direction along `y`: the piece is the truncated prism over
the trapezoid between `y = -m` and `y = x / k`, the half-turn about the `z`-axis carries it onto the other half, and
the two make the trapezoidal prism (`goldberg6IIIWide_fillsSpace`).
-/

namespace GoldbergRevisited

open Set

/-- the mirror `x ↔ y` -/
def swapXY : Fin 3 → Fin 3 → ℝ := ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]
/-- the mirror `x ↔ z` -/
def swapXZ : Fin 3 → Fin 3 → ℝ := ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]]
/-- the mirror `y ↦ -y` -/
def flipY : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, -1, 0], ![0, 0, 1]]
/-- the rotation `(x, y, z) ↦ (y, z, x)` about the line `x = y = z` -/
def cycYZX : Fin 3 → Fin 3 → ℝ := ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]

theorem swapXY_ortho : OrthoR swapXY := by simp only [OrthoR, swapXY]; norm_num
theorem swapXZ_ortho : OrthoR swapXZ := by simp only [OrthoR, swapXZ]; norm_num
theorem flipY_ortho : OrthoR flipY := by simp only [OrthoR, flipY]; norm_num
theorem cycYZX_ortho : OrthoR cycYZX := by simp only [OrthoR, cycYZX]; norm_num

theorem swapXY_pt (x y z : ℝ) : isoR swapXY swapXY_ortho 0 !₂[x, y, z] = !₂[y, x, z] := by
  ext i; fin_cases i <;> simp [isoR_coord, swapXY]
theorem swapXZ_pt (x y z : ℝ) : isoR swapXZ swapXZ_ortho 0 !₂[x, y, z] = !₂[z, y, x] := by
  ext i; fin_cases i <;> simp [isoR_coord, swapXZ]
theorem swapYZ_pt (x y z : ℝ) : isoR swapYZ swapYZ_ortho 0 !₂[x, y, z] = !₂[x, z, y] := by
  ext i; fin_cases i <;> simp [isoR_coord, swapYZ]
theorem flipY_pt (x y z : ℝ) : isoR flipY flipY_ortho 0 !₂[x, y, z] = !₂[x, -y, z] := by
  ext i; fin_cases i <;> simp [isoR_coord, flipY]
theorem cycYZX_pt (x y z : ℝ) : isoR cycYZX cycYZX_ortho 0 !₂[x, y, z] = !₂[y, z, x] := by
  ext i; fin_cases i <;> simp [isoR_coord, cycYZX]

/-! ## 6-XI, 6-XVII, 6-III-1: the mirrored ranges -/

theorem goldberg6XI_neg_eq (m : ℝ) : goldberg6XI m = isoR swapXY swapXY_ortho 0 '' goldberg6XI (-m) := by
  simp only [goldberg6XI, image_hull, image_insert_eq, image_singleton, swapXY_pt, neg_neg]
  congr 1
  ext p; simp only [mem_insert_iff, mem_singleton_iff]; tauto

/-- **6-XI with `-1 < m < 0` fills space**: the mirror `x ↔ y` of the member `-m` -/
theorem goldberg6XI_neg_fillsSpace {m : ℝ} (hm0 : -1 < m) (hm1 : m < 0) : FillsSpace (goldberg6XI m) := by
  rw [goldberg6XI_neg_eq]
  exact fillsSpace_image _ (goldberg6XI_fillsSpace (m := -m) (by linarith) (by linarith))

theorem goldberg6XVIIneg_eq (t : ℝ) : goldberg6XVIIneg t = isoR swapYZ swapYZ_ortho 0 '' goldberg6XVII (-t) := by
  rw [goldberg6XVIIneg, goldberg6XVII, image_hull]
  simp only [image_insert_eq, image_singleton, swapYZ_pt]
  have e : -t + 2 = 2 - t := by ring
  simp only [e, neg_neg]
  try rfl

/-- **6-XVII with `t < 0` fills space**: the mirror `y ↔ z` of the member `-t` -/
theorem goldberg6XVIIneg_fillsSpace {t : ℝ} (ht : t < 0) : FillsSpace (goldberg6XVIIneg t) := by
  rw [goldberg6XVIIneg_eq]
  exact fillsSpace_image _ (goldberg6XVII_fillsSpace (t := -t) (by linarith))

theorem goldberg6III1_neg_eq (X x₀ H m k : ℝ) :
    goldberg6III1 X x₀ H m k = isoR flipY flipY_ortho 0 '' goldberg6III1 X x₀ H m (-k) := by
  simp only [goldberg6III1, image_hull, image_insert_eq, image_singleton, flipY_pt]
  have e1 : -(-k * m) = k * m := by ring
  have e2 : -k * m = -(k * m) := by ring
  simp only [e1, e2, neg_neg]
  congr 1
  ext p; simp only [mem_insert_iff, mem_singleton_iff]; tauto

/-- **6-III-1 with `k < 0`, `-x₀ < k m` fills space**: the mirror `y ↦ -y` of the member `-k` -/
theorem goldberg6III1_neg_fillsSpace (X x₀ H m k : ℝ) (hx : 0 < x₀) (hX : x₀ < X) (hH : 0 < H) (hm : 0 < m)
    (hk : k < 0) (hkm : -x₀ < k * m) : FillsSpace (goldberg6III1 X x₀ H m k) := by
  rw [goldberg6III1_neg_eq]
  exact fillsSpace_image _ (goldberg6III1_fillsSpace X x₀ H m (-k) hx hX hH hm (by linarith) (by linarith))

/-! ## 6-VIII with `a < -1` -/

theorem goldberg6VIIIneg_eq (r s a : ℝ) (ha : a ≠ 0) :
    goldberg6VIIIneg r s a = isoR swapXY swapXY_ortho 0 '' goldberg6VIII r s (-1 - a) := by
  have ha' : -a ≠ 0 := neg_ne_zero.mpr ha
  rw [goldberg6VIIIneg, goldberg6VIII, image_hull]
  simp only [image_insert_eq, image_singleton, swapXY_pt]
  have e : -1 - a + 1 = -a := by ring
  simp only [e]
  congr 1
  repeat' first | apply insert_eq_of | apply singleton_eq_of
  all_goals (apply pt3_eq <;> first | rfl | ring1 | (field_simp; ring1) | field_simp)

/-- **6-VIII with `a < -1` fills space**: the mirror `x ↔ y` of the member `-1 - a` -/
theorem goldberg6VIIIneg_fillsSpace {r s a : ℝ} (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (ha : a < -1) :
    FillsSpace (goldberg6VIIIneg r s a) := by
  rw [goldberg6VIIIneg_eq r s a (by linarith : a < 0).ne]
  exact fillsSpace_image _ (goldberg6VIII_fillsSpace h1 h2 (by linarith))

/-- **control**: the corner formula of `goldberg6VIII` does not give the member for `a < -1`: at `r, s, a = 1, 0, -3`
(the unit cube) its fourth corner has `y = 5/4`, outside the cube -/
theorem ctrl_6VIII_formula_neg :
    (1 : ℝ) < ((-3) * 1 + (-3) * 0 / 2 + 1 / 2 + 0) / ((-3) + 1) := by norm_num

/-! ## 6-X in the other arcs -/

theorem goldberg6XA_eq (r s a : ℝ) (ha : 1 < a) :
    goldberg6XA r s a = isoR swapXZ swapXZ_ortho 0 '' goldberg6X r s (1 / a) := by
  have ha0 : a ≠ 0 := by positivity
  have h3 : 1 + 2 * a ≠ 0 := by positivity
  have h3' : 2 * a + 1 ≠ 0 := by positivity
  have h4 : 1 / a + 2 ≠ 0 := by positivity
  rw [goldberg6XA, goldberg6X, image_hull]
  simp only [image_insert_eq, image_singleton, swapXZ_pt]
  congr 1
  repeat' first | apply insert_eq_of | apply singleton_eq_of
  all_goals (apply pt3_eq <;> first | rfl | ring1 | (field_simp; ring1) | field_simp)

/-- **6-X with `a > 1` fills space**: the mirror `x ↔ z` of the member `1 / a` -/
theorem goldberg6XA_fillsSpace {r s a : ℝ} (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (ha : 1 < a) :
    FillsSpace (goldberg6XA r s a) := by
  rw [goldberg6XA_eq r s a ha]
  have hp : 0 < 1 / a := one_div_pos.mpr (by linarith)
  exact fillsSpace_image _ (goldberg6X_fillsSpace h1 h2 (by linarith) ((div_lt_one (by linarith)).mpr ha))

theorem goldberg6XB_eq (r s a : ℝ) (ha : a < -2) :
    goldberg6XB r s a = isoR cycYZX cycYZX_ortho 0 '' goldberg6X r s (-1 / (1 + a)) := by
  have hA : 1 + a ≠ 0 := by intro h; linarith
  have hA' : a + 1 ≠ 0 := by intro h; linarith
  have h3 : 1 + 2 * a ≠ 0 := by intro h; linarith
  have h3' : 2 * a + 1 ≠ 0 := by intro h; linarith
  have hp : 0 < -1 / (1 + a) := div_pos_of_neg_of_neg (by norm_num) (by linarith)
  have h4 : -1 / (1 + a) + 2 ≠ 0 := by intro h; linarith
  have h5 : -1 + 2 * (1 + a) ≠ 0 := by intro h; linarith
  have h6 : 2 * (1 + a) - 1 ≠ 0 := by intro h; linarith
  have h7 : 1 + a * 2 ≠ 0 := by intro h; linarith
  have h8 : -1 + (1 + a) * 2 ≠ 0 := by intro h; linarith
  rw [goldberg6XB, goldberg6X, image_hull]
  simp only [image_insert_eq, image_singleton, cycYZX_pt]
  congr 1
  repeat' first | apply insert_eq_of | apply singleton_eq_of
  all_goals (apply pt3_eq <;> first | rfl | ring1 | (field_simp; ring1) | field_simp)

/-- **6-X with `a < -2` fills space**: the rotation `(x, y, z) ↦ (y, z, x)` of the member `-1 / (1 + a)` -/
theorem goldberg6XB_fillsSpace {r s a : ℝ} (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (ha : a < -2) :
    FillsSpace (goldberg6XB r s a) := by
  rw [goldberg6XB_eq r s a ha]
  have hp : 0 < -1 / (1 + a) := div_pos_of_neg_of_neg (by norm_num) (by linarith)
  have hl : -1 / (1 + a) < 1 := (div_lt_one_of_neg (by linarith)).mpr (by linarith)
  exact fillsSpace_image _ (goldberg6X_fillsSpace h1 h2 (by linarith) hl)

theorem goldberg6XC_eq (r s a : ℝ) (ha0 : -2 < a) (ha1 : a < -1 / 2) :
    goldberg6XC r s a = isoR swapXY swapXY_ortho 0 '' goldberg6X r s (-1 - a) := by
  have h1 : 1 - a ≠ 0 := by intro h; linarith
  have h2 : -1 - a + 2 ≠ 0 := by intro h; linarith
  rw [goldberg6XC, goldberg6X, image_hull]
  simp only [image_insert_eq, image_singleton, swapXY_pt]
  congr 1
  repeat' first | apply insert_eq_of | apply singleton_eq_of
  all_goals (apply pt3_eq <;> first | rfl | ring1 | (field_simp; ring1) | field_simp)

/-- **6-X with `-2 < a < -1/2` fills space**: the mirror `x ↔ y` of the member `-1 - a` -/
theorem goldberg6XC_fillsSpace {r s a : ℝ} (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (ha0 : -2 < a) (ha1 : a < -1 / 2) :
    FillsSpace (goldberg6XC r s a) := by
  rw [goldberg6XC_eq r s a ha0 ha1]
  exact fillsSpace_image _ (goldberg6X_fillsSpace h1 h2 (by linarith) (by linarith))

/-! ## 6-III: the cuts beyond the wide face -/

/-- the isosceles trapezoid in the plane `y = 0`, corners in cyclic order -/
def trB (X x₀ H : ℝ) : Set Space := {!₂[x₀, 0, 0], !₂[-x₀, 0, 0], !₂[-X, 0, H], !₂[X, 0, H]}

/-- the unit vector along `y` -/
def dyv : Space := !₂[0, 1, 0]

section Wide

variable (X x₀ H m : ℝ)

/-- the trapezoidal prism, as a prism along `y` over the trapezoid, fills space -/
theorem g6IIIW_full (hx : 0 < x₀) (hX : x₀ < X) (hH : 0 < H) (hm : 0 < m) :
    FillsSpace (pr (trB X x₀ H) dyv (-m) 0 m 0) := by
  have hH' : H ≠ 0 := hH.ne'
  have hc : slc X x₀ H * H = X - x₀ := by rw [slc]; field_simp
  have e1 : pr (trB X x₀ H) dyv (-m) 0 m 0 = convexHull ℝ {!₂[x₀, -m, 0], !₂[-x₀, -m, 0], !₂[-X, -m, H],
      !₂[X, -m, H], !₂[x₀, m, 0], !₂[-x₀, m, 0], !₂[-X, m, H], !₂[X, m, H]} := by
    rw [trB, pr4_eq_hull (by simp [hgt]; linarith) (by simp [hgt]; linarith) (by simp [hgt]; linarith)
      (by simp [hgt]; linarith)]
    congr 1
    repeat' first | apply insert_eq_of | apply singleton_eq_of
    all_goals (ext i; fin_cases i <;> simp [lift, hgt, dyv] <;> ring1)
  have e2 : pr (reB m H) dx (-x₀) !₂[0, 0, -slc X x₀ H] x₀ !₂[0, 0, slc X x₀ H] = convexHull ℝ
      {!₂[-x₀, m, 0], !₂[-x₀, -m, 0], !₂[-X, -m, H], !₂[-X, m, H], !₂[x₀, m, 0], !₂[x₀, -m, 0], !₂[X, -m, H],
        !₂[X, m, H]} := by
    rw [reB_def, pr4_eq_hull (by simp [hgt, inner3]; nlinarith) (by simp [hgt, inner3]; nlinarith)
      (by simp [hgt, inner3]; nlinarith) (by simp [hgt, inner3]; nlinarith)]
    congr 1
    repeat' first | apply insert_eq_of | apply singleton_eq_of
    all_goals (ext i; fin_cases i <;> simp [lift, hgt, inner3, dx] <;> first | ring1 | linarith [hc])
  have h := g6III_prism X x₀ H m hx hX hH hm
  rw [e2] at h
  rw [e1]
  convert h using 2
  ext p; simp only [mem_insert_iff, mem_singleton_iff]; tauto

/-- the cut beyond the wide face as a truncated prism along `y`: between `y = -m` and `y = x / k` -/
theorem g6IIIW_eq (k : ℝ) (hx : 0 < x₀) (hX : x₀ < X) (hm : 0 < m) (hk : X ≤ k * m) :
    goldberg6IIIWide X x₀ H m k = pr (trB X x₀ H) dyv (-m) 0 0 !₂[1 / k, 0, 0] := by
  have hk0 : 0 < k := by by_contra h; push_neg at h; nlinarith
  have hki : 0 < k⁻¹ := inv_pos.mpr hk0
  have hXk : k⁻¹ * X ≤ m := by
    have := mul_le_mul_of_nonneg_left hk hki.le
    rwa [← mul_assoc, inv_mul_cancel₀ hk0.ne', one_mul] at this
  have hxk : k⁻¹ * x₀ ≤ k⁻¹ * X := mul_le_mul_of_nonneg_left hX.le hki.le
  have hx0 : 0 < k⁻¹ * x₀ := mul_pos hki hx
  rw [trB, pr4_eq_hull (by simp [hgt, inner3]; linarith) (by simp [hgt, inner3]; linarith)
    (by simp [hgt, inner3]; linarith) (by simp [hgt, inner3]; linarith), goldberg6IIIWide]
  congr 1
  repeat' first | apply insert_eq_of | apply singleton_eq_of
  all_goals (ext i; fin_cases i <;> simp [lift, hgt, inner3, dyv] <;> ring1)

/-- the cut beyond the wide face fills space: the half-turn about the `z`-axis carries it onto the other half -/
theorem g6IIIW_half (k : ℝ) (hx : 0 < x₀) (hX : x₀ < X) (hH : 0 < H) (hm : 0 < m) (hk : X ≤ k * m) :
    FillsSpace (pr (trB X x₀ H) dyv (-m) 0 0 !₂[1 / k, 0, 0]) := by
  have hk0 : 0 < k := by by_contra h; push_neg at h; nlinarith
  have hki : 0 < k⁻¹ := inv_pos.mpr hk0
  have hXk : k⁻¹ * X ≤ m := by
    have := mul_le_mul_of_nonneg_left hk hki.le
    rwa [← mul_assoc, inv_mul_cancel₀ hk0.ne', one_mul] at this
  have hxk : k⁻¹ * x₀ ≤ k⁻¹ * X := mul_le_mul_of_nonneg_left hX.le hki.le
  have hx0 : 0 < k⁻¹ * x₀ := mul_pos hki hx
  set ρ := isoR halfTurnZ halfTurnZ_ortho !₂[0, 0, 0]
  have hρ : ρ '' pr (trB X x₀ H) dyv (-m) 0 0 !₂[1 / k, 0, 0] = pr (trB X x₀ H) dyv 0 !₂[1 / k, 0, 0] m 0 := by
    have e : trB X x₀ H = {!₂[-x₀, 0, 0], !₂[x₀, 0, 0], !₂[X, 0, H], !₂[-X, 0, H]} := by
      ext z; simp only [trB, mem_insert_iff, mem_singleton_iff]; tauto
    conv_rhs => rw [e]
    rw [trB, pr4_eq_hull (by simp [hgt, inner3]; linarith) (by simp [hgt, inner3]; linarith)
      (by simp [hgt, inner3]; linarith) (by simp [hgt, inner3]; linarith),
      pr4_eq_hull' (by simp [hgt, inner3]; linarith) (by simp [hgt, inner3]; linarith)
      (by simp [hgt, inner3]; linarith) (by simp [hgt, inner3]; linarith), image_hull]
    simp only [image_insert_eq, image_singleton]
    congr 1
    repeat' first | apply insert_eq_of | apply singleton_eq_of
    all_goals (ext i; fin_cases i <;> simp [ρ, lift, hgt, inner3, dyv, isoR_coord, halfTurnZ] <;> ring1)
  refine pr_stack2_fillsSpace (B := trB X x₀ H) (by simp only [trB]; exact Set.toFinite _) (ν := dyv) ?_
    (by simp [dyv, inner3]) (c₂ := m) (w₂ := 0) ?_ ?_ (g6IIIW_full X x₀ H m hx hX hH hm) ρ hρ
  · intro b hb
    simp only [trB, mem_insert_iff, mem_singleton_iff] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> simp [dyv, inner3]
  · intro b hb
    simp only [trB, mem_insert_iff, mem_singleton_iff] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> simp [hgt, inner3] <;> linarith
  · intro b hb
    simp only [trB, mem_insert_iff, mem_singleton_iff] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> simp [hgt, inner3] <;> linarith

/-- **the cuts `x = k y` of the trapezoidal prism beyond its wide face (`k m ≥ X`) fill space** -/
theorem goldberg6IIIWide_fillsSpace (k : ℝ) (hx : 0 < x₀) (hX : x₀ < X) (hH : 0 < H) (hm : 0 < m)
    (hk : X ≤ k * m) : FillsSpace (goldberg6IIIWide X x₀ H m k) := by
  rw [g6IIIW_eq X x₀ H m k hx hX hm hk]
  exact g6IIIW_half X x₀ H m k hx hX hH hm hk

end Wide

/-! ## The mirror identifications, with the mirrors written as point maps (compared) -/

theorem isoR_swapXY_apply (p : Space) : isoR swapXY swapXY_ortho 0 p = !₂[p 1, p 0, p 2] := by
  ext i; fin_cases i <;> simp [isoR_coord, swapXY]

theorem isoR_swapXZ_apply (p : Space) : isoR swapXZ swapXZ_ortho 0 p = !₂[p 2, p 1, p 0] := by
  ext i; fin_cases i <;> simp [isoR_coord, swapXZ]

theorem isoR_swapYZ_apply (p : Space) : isoR swapYZ swapYZ_ortho 0 p = !₂[p 0, p 2, p 1] := by
  ext i; fin_cases i <;> simp [isoR_coord, swapYZ]

theorem isoR_flipY_apply (p : Space) : isoR flipY flipY_ortho 0 p = !₂[p 0, -p 1, p 2] := by
  ext i; fin_cases i <;> simp [isoR_coord, flipY]

theorem isoR_cycYZX_apply (p : Space) : isoR cycYZX cycYZX_ortho 0 p = !₂[p 1, p 2, p 0] := by
  ext i; fin_cases i <;> simp [isoR_coord, cycYZX]

/-- **6-XI with `m` and `-m`**: `goldberg6XI m` is the mirror `x ↔ y` of `goldberg6XI (-m)` -/
theorem goldberg6XI_neg_image (m : ℝ) :
    goldberg6XI m = (fun p : Space => !₂[p 1, p 0, p 2]) '' goldberg6XI (-m) := by
  rw [goldberg6XI_neg_eq m]
  congr 1
  funext p
  exact isoR_swapXY_apply p

/-- **6-XVII with `t < 0` as an image**: `goldberg6XVIIneg t` is the mirror `y ↔ z` of `goldberg6XVII (-t)` -/
theorem goldberg6XVIIneg_image (t : ℝ) :
    goldberg6XVIIneg t = (fun p : Space => !₂[p 0, p 2, p 1]) '' goldberg6XVII (-t) := by
  rw [goldberg6XVIIneg_eq t]
  congr 1
  funext p
  exact isoR_swapYZ_apply p

/-- **6-III-1 with `k` and `-k`**: `goldberg6III1 X x₀ H m k` is the mirror `y ↦ -y` of the cut with `-k` -/
theorem goldberg6III1_neg_image (X x₀ H m k : ℝ) :
    goldberg6III1 X x₀ H m k = (fun p : Space => !₂[p 0, -p 1, p 2]) '' goldberg6III1 X x₀ H m (-k) := by
  rw [goldberg6III1_neg_eq X x₀ H m k]
  congr 1
  funext p
  exact isoR_flipY_apply p

/-- **6-VIII with `a < -1` as an image**: `goldberg6VIIIneg r s a` is the mirror `x ↔ y` of the member `-1 - a` -/
theorem goldberg6VIIIneg_image (r s a : ℝ) (ha : a ≠ 0) :
    goldberg6VIIIneg r s a = (fun p : Space => !₂[p 1, p 0, p 2]) '' goldberg6VIII r s (-1 - a) := by
  rw [goldberg6VIIIneg_eq r s a ha]
  congr 1
  funext p
  exact isoR_swapXY_apply p

/-- **6-X with `a > 1` as an image**: `goldberg6XA r s a` is the mirror `x ↔ z` of the member `1 / a` -/
theorem goldberg6XA_image (r s a : ℝ) (ha : 1 < a) :
    goldberg6XA r s a = (fun p : Space => !₂[p 2, p 1, p 0]) '' goldberg6X r s (1 / a) := by
  rw [goldberg6XA_eq r s a ha]
  congr 1
  funext p
  exact isoR_swapXZ_apply p

/-- **6-X with `a < -2` as an image**: `goldberg6XB r s a` is the turn `(x, y, z) ↦ (y, z, x)` of the member
`-1 / (1 + a)` -/
theorem goldberg6XB_image (r s a : ℝ) (ha : a < -2) :
    goldberg6XB r s a = (fun p : Space => !₂[p 1, p 2, p 0]) '' goldberg6X r s (-1 / (1 + a)) := by
  rw [goldberg6XB_eq r s a ha]
  congr 1
  funext p
  exact isoR_cycYZX_apply p

/-- **6-X with `-2 < a < -1/2` as an image**: `goldberg6XC r s a` is the mirror `x ↔ y` of the member `-1 - a` -/
theorem goldberg6XC_image (r s a : ℝ) (ha0 : -2 < a) (ha1 : a < -1 / 2) :
    goldberg6XC r s a = (fun p : Space => !₂[p 1, p 0, p 2]) '' goldberg6X r s (-1 - a) := by
  rw [goldberg6XC_eq r s a ha0 ha1]
  congr 1
  funext p
  exact isoR_swapXY_apply p

end GoldbergRevisited
