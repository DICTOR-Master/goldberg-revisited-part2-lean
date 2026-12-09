module

public import GoldbergRevisited.HexaHexagon
public import GoldbergRevisited.HexaPrisms
public import GoldbergRevisited.Statement

@[expose] public section

/-!
# Goldberg's 6-XVIII (truncated pentagonal prism): every member fills space

M. Goldberg, On the space-filling hexahedra, Geom. Dedicata 6 (1977) §4 and table p. 102, 6-XVIII: the prism (right,
or inclined along the base edge) over the house pentagon `(w, 0)`, `(w, b)`, `(0, b + c)`, `(-w, b)`, `(-w, 0)` with
lateral vector `(dx, 0, L)`, cut through its axis of symmetry by the plane through the two wall edges; the half is
the truncated prism between the base `z = 0` and the plane through the wall edge at `x = -w` (height 0) and the top
of the wall edge at `x = w` (height 1), i.e. heights `0` and `1/2 + x/(2w)` along `(dx, 0, L)`.

**The pentagonal prism fills space.** Its point reflection in the midpoint of its lateral vector (`z ↦ (dx, 0, L) - z`)
is the prism over the reflected pentagon; the two together form the prism over the centrally symmetric hexagon
`(w, ±b)`, `(0, ±(b + c))`, `(-w, ±b)` (edge vectors `(-w, c)`, `(-w, -c)`, `(0, -2b)`), which tiles space by the lattice
`(-2w, 0, 0)`, `(-w, -c - 2b, 0)`, `(dx, 0, L)` (`HexData.fillsSpace`; covolume `2 w L (2b + c)`, twice the volume of the
pentagonal prism, bounded below by three triangular prisms).

**The half fills space.** The half-turn about the line `x = dx/2`, `z = L/2` (parallel to `y`) maps the prism to
itself and exchanges the two halves (`pr_stack2_fillsSpace`). Range: `w, b, c, L > 0`, `dx` any real.
-/

namespace GoldbergRevisited

open Set MeasureTheory
open scoped Pointwise

/-! ## Tools -/

theorem convex_slab (N : Space) (c : ℝ) : Convex ℝ (slab N c) := by
  intro x hx y hy s t hs ht hst
  rw [mem_slab] at hx hy ⊢
  have e : inner ℝ N (s • x + t • y) - c = s * (inner ℝ N x - c) + t * (inner ℝ N y - c) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    linear_combination c * hst
  rw [e]
  calc |s * (inner ℝ N x - c) + t * (inner ℝ N y - c)| ≤ |s * (inner ℝ N x - c)| + |t * (inner ℝ N y - c)| :=
        abs_add_le _ _
    _ = s * |inner ℝ N x - c| + t * |inner ℝ N y - c| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
    _ ≤ s * (1 / 2) + t * (1 / 2) := by gcongr
    _ = 1 / 2 := by rw [← add_mul, hst, one_mul]

theorem HexData.convex_box (H : HexData) : Convex ℝ H.box := convex_iInter fun i => convex_slab _ _

theorem hull_inner_le {S : Set Space} {N : Space} {c : ℝ} (h : ∀ v ∈ S, inner ℝ N v ≤ c) :
    ∀ z ∈ convexHull ℝ S, inner ℝ N z ≤ c := fun _ hz =>
  convexHull_min h (convex_halfSpace_le (isLinearMap_inner N) c) hz

theorem hull_inner_ge {S : Set Space} {N : Space} {c : ℝ} (h : ∀ v ∈ S, c ≤ inner ℝ N v) :
    ∀ z ∈ convexHull ℝ S, c ≤ inner ℝ N z := fun _ hz =>
  convexHull_min h (convex_halfSpace_ge (isLinearMap_inner N) c) hz

/-- the point reflection `z ↦ t - z` preserves volume -/
theorem volume_negI_image (t : Space) (X : Set Space) : volume (isoR negI negI_ortho t '' X) = volume X := by
  have e : isoR negI negI_ortho t '' X = t +ᵥ (matL negI '' X) := by
    ext z
    simp only [mem_image, Set.mem_vadd_set, isoR_apply, vadd_eq_add]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  have hm : matL negI = (-1 : ℝ) • LinearMap.id := by
    ext z i
    fin_cases i <;> simp [matL_apply, negI]
  rw [e, measure_vadd, Measure.addHaar_image_linearMap, hm, LinearMap.det_smul, LinearMap.det_id]
  simp

theorem pr5_eq_hull {b₀ b₁ b₂ b₃ b₄ d : Space} {c c' : ℝ} {w w' : Space}
    (h₀ : hgt c w b₀ ≤ hgt c' w' b₀) (h₁ : hgt c w b₁ ≤ hgt c' w' b₁) (h₂ : hgt c w b₂ ≤ hgt c' w' b₂)
    (h₃ : hgt c w b₃ ≤ hgt c' w' b₃) (h₄ : hgt c w b₄ ≤ hgt c' w' b₄) :
    pr {b₀, b₁, b₂, b₃, b₄} d c w c' w' = convexHull ℝ {lift d c w b₀, lift d c w b₁, lift d c w b₂,
      lift d c w b₃, lift d c w b₄, lift d c' w' b₀, lift d c' w' b₁, lift d c' w' b₂, lift d c' w' b₃,
      lift d c' w' b₄} := by
  rw [← pr_eq_hull]
  · simp only [image_insert_eq, image_singleton, insert_union, singleton_union]
  · intro b hb
    simp only [mem_insert_iff, mem_singleton_iff] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> assumption

theorem pr5_eq_hull' {b₀ b₁ b₂ b₃ b₄ d : Space} {c c' : ℝ} {w w' : Space}
    (h₀ : hgt c w b₀ ≤ hgt c' w' b₀) (h₁ : hgt c w b₁ ≤ hgt c' w' b₁) (h₂ : hgt c w b₂ ≤ hgt c' w' b₂)
    (h₃ : hgt c w b₃ ≤ hgt c' w' b₃) (h₄ : hgt c w b₄ ≤ hgt c' w' b₄) :
    pr {b₀, b₁, b₂, b₃, b₄} d c w c' w' = convexHull ℝ {lift d c' w' b₀, lift d c' w' b₁, lift d c' w' b₂,
      lift d c' w' b₃, lift d c' w' b₄, lift d c w b₀, lift d c w b₁, lift d c w b₂, lift d c w b₃,
      lift d c w b₄} := by
  rw [← pr_eq_hull, union_comm]
  · simp only [image_insert_eq, image_singleton, insert_union, singleton_union]
  · intro b hb
    simp only [mem_insert_iff, mem_singleton_iff] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> assumption

/-! ## The house prism -/

section House

variable (w b c L dx : ℝ)

/-- the house pentagon in the plane `z = 0`, corners in cyclic order -/
def houseB : Set Space := {!₂[w, 0, 0], !₂[w, b, 0], !₂[0, b + c, 0], !₂[-w, b, 0], !₂[-w, 0, 0]}

/-- the lateral vector -/
def dL : Space := !₂[dx, 0, L]

theorem houseB_def : houseB w b c = {!₂[w, 0, 0], !₂[w, b, 0], !₂[0, b + c, 0], !₂[-w, b, 0], !₂[-w, 0, 0]} := rfl

/-- the ten corners of the pentagonal prism -/
def houseQpts : Set Space :=
  {!₂[w, 0, 0], !₂[w, b, 0], !₂[0, b + c, 0], !₂[-w, b, 0], !₂[-w, 0, 0], !₂[w + dx, 0, L], !₂[w + dx, b, L],
    !₂[dx, b + c, L], !₂[-w + dx, b, L], !₂[-w + dx, 0, L]}

theorem houseQpts_finite : (houseQpts w b c L dx).Finite := by
  unfold houseQpts; exact Set.toFinite _

theorem houseQ_eq : pr (houseB w b c) (dL L dx) 0 0 1 0 = convexHull ℝ (houseQpts w b c L dx) := by
  rw [houseB_def, pr5_eq_hull (by simp [hgt]) (by simp [hgt]) (by simp [hgt]) (by simp [hgt]) (by simp [hgt]),
    houseQpts]
  congr 1
  repeat' first | apply insert_eq_of | apply singleton_eq_of
  all_goals (ext i; fin_cases i <;> simp [lift, hgt, dL])

variable {w b c L}

/-- the slab data of the hexagonal prism `pentagon ∪ reflected pentagon` -/
noncomputable def houseH (hw : 0 < w) (hb : 0 < b) (hc : 0 < c) (hL : 0 < L) : HexData where
  b := ![!₂[-2 * w, 0, 0], !₂[-w, -c - 2 * b, 0], !₂[dx, 0, L]]
  N := ![!₂[-c / (2 * w * (b + c)), -1 / (2 * b + 2 * c), c * dx / (2 * L * w * (b + c))],
    !₂[-c / (2 * w * (b + c)), 1 / (2 * (b + c)), c * dx / (2 * L * w * (b + c))],
    !₂[-1 / (2 * w), 0, dx / (2 * L * w)], !₂[0, 0, 1 / L]]
  c := ![0, 0, 0, 1 / 2]
  a := c / (b + c)
  u := c / (b + c)
  β := 1 / 2
  ha := by positivity
  hu0 := by positivity
  hu1 := by rw [div_le_one (by positivity)]; linarith
  v0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [inner3] <;> field_simp <;> ring
  v1 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [inner3] <;> field_simp <;> ring
  v2 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [inner3] <;> field_simp <;> ring
  v3 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [inner3] <;> field_simp

/-- the point reflection in the midpoint of the lateral vector -/
noncomputable def houseRho (L dx : ℝ) : Space ≃ᵃⁱ[ℝ] Space := isoR negI negI_ortho (dL L dx)

theorem houseQ_box (hw : 0 < w) (hb : 0 < b) (hc : 0 < c) (hL : 0 < L) :
    convexHull ℝ (houseQpts w b c L dx) ⊆ (houseH dx hw hb hc hL).box := by
  apply convexHull_min _ (HexData.convex_box _)
  intro v hv
  simp only [houseQpts, mem_insert_iff, mem_singleton_iff] at hv
  simp only [HexData.box, mem_iInter]
  intro i
  rw [mem_slab, abs_le]
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;>
    refine ⟨?_, ?_⟩ <;> simp [houseH, inner3] <;> (try field_simp) <;> nlinarith [mul_pos hb hc]

theorem houseRhoQ_box (hw : 0 < w) (hb : 0 < b) (hc : 0 < c) (hL : 0 < L) :
    houseRho L dx '' convexHull ℝ (houseQpts w b c L dx) ⊆ (houseH dx hw hb hc hL).box := by
  rw [houseRho, image_hull]
  apply convexHull_min _ (HexData.convex_box _)
  rintro _ ⟨v, hv, rfl⟩
  simp only [houseQpts, mem_insert_iff, mem_singleton_iff] at hv
  simp only [HexData.box, mem_iInter]
  intro i
  rw [mem_slab, abs_le]
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;>
    refine ⟨?_, ?_⟩ <;> simp [houseH, inner3, isoR_coord, negI, dL] <;> (try field_simp) <;>
    nlinarith [mul_pos hb hc]

/-- the prism and its reflection lie on the two sides of the plane `y = 0` -/
theorem houseQ_rho_null (hb : 0 < b) (hc : 0 < c) :
    volume (convexHull ℝ (houseQpts w b c L dx) ∩ houseRho L dx '' convexHull ℝ (houseQpts w b c L dx)) = 0 := by
  have hN : (!₂[0, 1, 0] : Space) ≠ 0 := by
    intro h; have := congrArg (fun z : Space => z 1) h; simp at this
  rw [inter_comm, houseRho, image_hull]
  apply null_of_sides hN (c := 0)
  · apply hull_inner_le
    rintro _ ⟨v, hv, rfl⟩
    simp only [houseQpts, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [inner3, isoR_coord, negI, dL] <;> linarith
  · apply hull_inner_ge
    intro v hv
    simp only [houseQpts, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [inner3] <;> linarith

theorem tp_sub_pr {O : Fin 3 → Space} {B : Set Space} {d : Space} (hO : ∀ i, O i ∈ B) :
    tp O d (fun _ => 0) (fun i => (fun _ => (0 : ℝ)) i + 1) ⊆ pr B d 0 0 1 0 := by
  apply convexHull_min _ (convex_pr _ _ _ _ _ _)
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact ⟨O i, subset_convexHull ℝ B (hO i), 0, by simp [hgt], by simp [hgt], by simp⟩
  · exact ⟨O i, subset_convexHull ℝ B (hO i), 1, by simp [hgt], by simp [hgt], by simp⟩

theorem houseQ_volume (hw : 0 < w) (hb : 0 < b) (hc : 0 < c) (hL : 0 < L) :
    ENNReal.ofReal (w * L * (2 * b + c)) ≤ volume (pr (houseB w b c) (dL L dx) 0 0 1 0) := by
  set d := dL L dx
  set O1 : Fin 3 → Space := ![!₂[-w, 0, 0], !₂[w, 0, 0], !₂[w, b, 0]]
  set O2 : Fin 3 → Space := ![!₂[-w, 0, 0], !₂[w, b, 0], !₂[0, b + c, 0]]
  set O3 : Fin 3 → Space := ![!₂[-w, 0, 0], !₂[0, b + c, 0], !₂[-w, b, 0]]
  set T1 := tp O1 d (fun _ => 0) (fun i => (fun _ => (0 : ℝ)) i + 1)
  set T2 := tp O2 d (fun _ => 0) (fun i => (fun _ => (0 : ℝ)) i + 1)
  set T3 := tp O3 d (fun _ => 0) (fun i => (fun _ => (0 : ℝ)) i + 1)
  have hsub : T1 ∪ T2 ∪ T3 ⊆ pr (houseB w b c) d 0 0 1 0 := by
    refine union_subset (union_subset (tp_sub_pr ?_) (tp_sub_pr ?_)) (tp_sub_pr ?_) <;>
      intro i <;> fin_cases i <;> simp [houseB, O1, O2, O3]
  have hN12 : crossR d !₂[2 * w, b, 0] ≠ 0 := by
    intro h; have := congrArg (fun z : Space => z 1) h; simp [crossR, d, dL] at this
    rcases this with h | h <;> linarith
  have hN13 : crossR d !₂[w, b + c, 0] ≠ 0 := by
    intro h; have := congrArg (fun z : Space => z 1) h; simp [crossR, d, dL] at this
    rcases this with h | h <;> linarith
  have n12 : volume (T1 ∩ T2) = 0 := by
    apply null_of_sides hN12 (c := b * L * w)
    · intro z hz; refine hull_inner_le ?_ z hz
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i <;> simp [O1, inner3, crossR, d, dL] <;>
        nlinarith [mul_pos (mul_pos hb hL) hw, mul_pos (mul_pos hc hL) hw, mul_pos hw hL]
    · intro z hz; refine hull_inner_ge ?_ z hz
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i <;> simp [O2, inner3, crossR, d, dL] <;>
        nlinarith [mul_pos (mul_pos hb hL) hw, mul_pos (mul_pos hc hL) hw, mul_pos hw hL]
  have n23 : volume (T2 ∩ T3) = 0 := by
    apply null_of_sides hN13 (c := (b + c) * L * w)
    · intro z hz; refine hull_inner_le ?_ z hz
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i <;> simp [O2, inner3, crossR, d, dL] <;>
        nlinarith [mul_pos (mul_pos hb hL) hw, mul_pos (mul_pos hc hL) hw, mul_pos hw hL]
    · intro z hz; refine hull_inner_ge ?_ z hz
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i <;> simp [O3, inner3, crossR, d, dL] <;>
        nlinarith [mul_pos (mul_pos hb hL) hw, mul_pos (mul_pos hc hL) hw, mul_pos hw hL]
  have n13 : volume (T1 ∩ T3) = 0 := by
    apply null_of_sides hN13 (c := (b + c) * L * w)
    · intro z hz; refine hull_inner_le ?_ z hz
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i <;> simp [O1, inner3, crossR, d, dL] <;>
        nlinarith [mul_pos (mul_pos hb hL) hw, mul_pos (mul_pos hc hL) hw, mul_pos hw hL]
    · intro z hz; refine hull_inner_ge ?_ z hz
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i <;> simp [O3, inner3, crossR, d, dL] <;>
        nlinarith [mul_pos (mul_pos hb hL) hw, mul_pos (mul_pos hc hL) hw, mul_pos hw hL]
  have hU : volume (T1 ∪ T2 ∪ T3) = volume T1 + volume T2 + volume T3 := by
    rw [measure_union₀ (isCompact_tp _ _ _ _).isClosed.measurableSet.nullMeasurableSet,
      measure_union₀ (isCompact_tp _ _ _ _).isClosed.measurableSet.nullMeasurableSet]
    · exact n12
    · show volume ((T1 ∪ T2) ∩ T3) = 0
      rw [union_inter_distrib_right]
      exact measure_union_null n13 n23
  have v1 := volume_tp_par_ge O1 d (fun _ => 0) 1
  have v2 := volume_tp_par_ge O2 d (fun _ => 0) 1
  have v3 := volume_tp_par_ge O3 d (fun _ => 0) 1
  have r1 : rdet (O1 1 - O1 0) (O1 2 - O1 0) d = 2 * w * b * L := by simp [rdet, O1, d, dL]; ring
  have r2 : rdet (O2 1 - O2 0) (O2 2 - O2 0) d = w * L * (b + 2 * c) := by simp [rdet, O2, d, dL]; ring
  have r3 : rdet (O3 1 - O3 0) (O3 2 - O3 0) d = w * b * L := by simp [rdet, O3, d, dL]; ring
  rw [r1, one_mul, abs_of_pos (by positivity)] at v1
  rw [r2, one_mul, abs_of_pos (by positivity)] at v2
  rw [r3, one_mul, abs_of_pos (by positivity)] at v3
  refine le_trans ?_ (measure_mono hsub)
  rw [hU]
  have e : w * L * (2 * b + c) = 2 * w * b * L / 2 + w * L * (b + 2 * c) / 2 + w * b * L / 2 := by ring
  rw [e, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
  gcongr

theorem houseH_det (hw : 0 < w) (hb : 0 < b) (hc : 0 < c) (hL : 0 < L) :
    rdet ((houseH dx hw hb hc hL).b 0) ((houseH dx hw hb hc hL).b 1) ((houseH dx hw hb hc hL).b 2) =
      2 * w * L * (2 * b + c) := by
  simp [houseH, rdet]; ring

/-- **the pentagonal prism over the house fills space** -/
theorem houseQ_fillsSpace (hw : 0 < w) (hb : 0 < b) (hc : 0 < c) (hL : 0 < L) :
    FillsSpace (pr (houseB w b c) (dL L dx) 0 0 1 0) := by
  have hvol := houseQ_volume dx hw hb hc hL
  rw [houseQ_eq] at hvol ⊢
  have hdet := houseH_det dx hw hb hc hL
  refine (houseH dx hw hb hc hL).fillsSpace (m := 2) (by rw [hdet]; positivity)
    ((houseQpts_finite w b c L dx).isCompact_convexHull (𝕜 := ℝ)) (convex_convexHull ℝ _)
    ![AffineIsometryEquiv.refl ℝ Space, houseRho L dx] ?_ ?_ ?_
  · intro k
    fin_cases k
    · simpa using houseQ_box dx hw hb hc hL
    · simpa using houseRhoQ_box dx hw hb hc hL
  · intro k k' hkk
    fin_cases k <;> fin_cases k'
    · exact absurd rfl hkk
    · simpa using houseQ_rho_null dx hb hc
    · simpa [inter_comm] using houseQ_rho_null dx hb hc
    · exact absurd rfl hkk
  · rw [hdet, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, AffineIsometryEquiv.coe_refl,
      image_id, houseRho, volume_negI_image]
    rw [abs_of_pos (by positivity), show 2 * w * L * (2 * b + c) = w * L * (2 * b + c) + w * L * (2 * b + c) by ring,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr

/-! ## The half: Goldberg's 6-XVIII -/

theorem houseB_plane : ∀ v ∈ houseB w b c, inner ℝ dz v = 0 := by
  intro v hv
  simp only [houseB_def, mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp [dz, inner3]

theorem houseB_finite : (houseB w b c).Finite := by
  rw [houseB_def]; exact Set.toFinite _

theorem g6XVIII_eq (hw : 0 < w) :
    goldberg6XVIII w b c L dx = pr (houseB w b c) (dL L dx) 0 0 (1 / 2) !₂[1 / (2 * w), 0, 0] := by
  have hw' : w ≠ 0 := hw.ne'
  have e1 : goldberg6XVIII w b c L dx = convexHull ℝ {!₂[w, 0, 0], !₂[w, b, 0], !₂[0, b + c, 0], !₂[-w, b, 0],
      !₂[-w, 0, 0], !₂[dx + w, 0, L], !₂[dx + w, b, L], !₂[dx / 2, b + c, L / 2], !₂[-w, b, 0], !₂[-w, 0, 0]} := by
    rw [goldberg6XVIII]
    congr 1
    ext z
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  rw [e1, houseB_def, pr5_eq_hull (by simp [hgt, inner3] <;> (try field_simp) <;> (try norm_num) <;> linarith)
    (by simp [hgt, inner3] <;> (try field_simp) <;> (try norm_num) <;> linarith) (by simp [hgt, inner3] <;> (try norm_num)) (by simp [hgt, inner3] <;> (try field_simp) <;> (try norm_num) <;> linarith)
    (by simp [hgt, inner3] <;> (try field_simp) <;> (try norm_num) <;> linarith)]
  congr 1
  repeat' first | apply insert_eq_of | apply singleton_eq_of
  all_goals (ext i; fin_cases i <;> simp [lift, hgt, inner3, dL] <;> (try field_simp) <;> (try ring_nf) <;> simp)

/-- **every member of Goldberg's 6-XVIII fills space** (`w, b, c, L > 0`, `dx` any) -/
theorem goldberg6XVIII_fillsSpace (hw : 0 < w) (hb : 0 < b) (hc : 0 < c) (hL : 0 < L) :
    FillsSpace (goldberg6XVIII w b c L dx) := by
  have hw' : w ≠ 0 := hw.ne'
  rw [g6XVIII_eq dx hw]
  refine pr_stack2_fillsSpace houseB_finite houseB_plane (by simp [dz, dL, inner3]; exact hL.ne') (c₂ := 1) (w₂ := 0)
    ?_ ?_ (houseQ_fillsSpace dx hw hb hc hL) (isoR halfTurnY halfTurnY_ortho (dL L dx)) ?_
  · intro v hv
    simp only [houseB_def, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp [hgt, inner3] <;> (try field_simp) <;> (try norm_num) <;> linarith
  · intro v hv
    simp only [houseB_def, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp [hgt, inner3] <;> (try field_simp) <;> (try norm_num) <;> linarith
  · have e : houseB w b c = {!₂[-w, 0, 0], !₂[-w, b, 0], !₂[0, b + c, 0], !₂[w, b, 0], !₂[w, 0, 0]} := by
      ext z; simp only [houseB_def, mem_insert_iff, mem_singleton_iff]; tauto
    conv_rhs => rw [e]
    rw [houseB_def, pr5_eq_hull (by simp [hgt, inner3] <;> (try field_simp) <;> (try norm_num) <;> linarith)
      (by simp [hgt, inner3] <;> (try field_simp) <;> (try norm_num) <;> linarith) (by simp [hgt, inner3] <;> (try norm_num)) (by simp [hgt, inner3] <;> (try field_simp) <;> (try norm_num) <;> linarith)
      (by simp [hgt, inner3] <;> (try field_simp) <;> (try norm_num) <;> linarith),
      pr5_eq_hull' (by simp [hgt, inner3] <;> (try field_simp) <;> (try norm_num) <;> linarith)
      (by simp [hgt, inner3] <;> (try field_simp) <;> (try norm_num) <;> linarith) (by simp [hgt, inner3] <;> (try norm_num)) (by simp [hgt, inner3] <;> (try field_simp) <;> (try norm_num) <;> linarith)
      (by simp [hgt, inner3] <;> (try field_simp) <;> (try norm_num) <;> linarith), image_hull]
    simp only [image_insert_eq, image_singleton]
    congr 1
    repeat' first | apply insert_eq_of | apply singleton_eq_of
    all_goals (ext i; fin_cases i <;> simp [lift, hgt, inner3, dL, isoR_coord, halfTurnY] <;> (try field_simp) <;>
      (try ring_nf) <;> simp)

end House

end GoldbergRevisited
