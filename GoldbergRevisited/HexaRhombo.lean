module

public import GoldbergRevisited.HexaCube

@[expose] public section

/-!
# Goldberg's 6-VIII (1/6 of a rhombohedron): every member fills space

M. Goldberg, On the space-filling hexahedra, Geom. Dedicata 6 (1977) §4 and table p. 101, 6-VIII: the rhombohedron is
halved by the plane through its centre perpendicular to its 3-fold axis, and the half is cut by three half-planes
about the axis (not cutting the small triangles). In the cube frame (`r, s = 1, 0`) the piece is
`hull {O, A (0, 1, 0), B (1/2, 1, 0), X (3/2 - k, k, 0), D (0, 1, 1/2), Y (0, 3/2 - k, k), C (1/2, 1/2, 1/2)}`,
`k = (a + 1/2)/(a + 1) ∈ (1/2, 1)`. Its six copies (the rotations about the axis, and their products with the point
reflection in the centre `C`) lie in the unit cube, in the six sectors (the plane `x + y + z = 3/2` and the planes
through the axis and `X` or its rotations separate them), and the piece contains five tetrahedra with apex `C` of
total volume `1/6`. The volume route (`cube_cells_tiling`) gives the tiling of the cube frame; the circulant map
carries it to every trigonal rhombohedron (the point reflection has linear part `-I`).
-/

namespace GoldbergRevisited

open Set MeasureTheory
open scoped Pointwise

/-- the six motions: rotations about `x = y = z`, and the same followed by the point reflection in the centre -/
def m8 (j : Fin 3) (e : Fin 2) : Fin 3 → Fin 3 → ℝ := if e = 0 then cycM j else fun a b => -cycM j a b

theorem m8_ortho (j : Fin 3) (e : Fin 2) : OrthoR (m8 j e) := by
  fin_cases j <;> fin_cases e <;> simp [OrthoR, m8, cycM]

noncomputable def g8 (p : Fin 3 × Fin 2) : Space ≃ᵃⁱ[ℝ] Space :=
  isoR (m8 p.1 p.2) (m8_ortho p.1 p.2) (if p.2 = 0 then 0 else !₂[1, 1, 1])

theorem m8_circL (j : Fin 3) (e : Fin 2) (r s : ℝ) (z : Space) :
    matL (m8 j e) (circL r s z) = circL r s (matL (m8 j e) z) := by
  ext i
  fin_cases j <;> fin_cases e <;> fin_cases i <;> simp [m8, cycM, matL_apply, circL_apply] <;> ring_nf <;> simp

/-- a tiling of the cube frame by the motions `isoR (A i) (t i)` and `ℤ³` is carried to every trigonal rhombohedron
when the linear parts commute with the circulant maps -/
theorem circ_transfer' {ι κ : Type} (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) {P : Set Space}
    (A : κ → Fin 3 → Fin 3 → ℝ) (hA : ∀ i, OrthoR (A i)) (t : κ → Space)
    (hcomm : ∀ i z, matL (A i) (circL r s z) = circL r s (matL (A i) z)) (c : ι → κ)
    (ht : IsTiling P (fun p : ι × (Fin 3 → ℤ) =>
      (isoR (A (c p.1)) (hA (c p.1)) (t (c p.1))).trans (AffineIsometryEquiv.constVAdd ℝ Space (latR unitB p.2)))) :
    FillsSpace (circE r s h1 h2 '' P) := by
  refine ⟨_, _, tiles_map (circE r s h1 h2) (h := fun p : ι × (Fin 3 → ℤ) =>
    (isoR (A (c p.1)) (hA (c p.1)) (circE r s h1 h2 (t (c p.1)))).trans
      (AffineIsometryEquiv.constVAdd ℝ Space (circE r s h1 h2 (latR unitB p.2)))) ?_ ht⟩
  intro p z
  simp only [AffineIsometryEquiv.coe_trans, Function.comp_apply, AffineIsometryEquiv.coe_constVAdd, vadd_eq_add,
    isoR_apply, map_add, circE_apply, hcomm]

/-- two isometric images of one hull on the two sides of a plane meet in a null set -/
theorem img_hull_null {S : Set Space} {G G' : Space ≃ᵃⁱ[ℝ] Space} {N : Space} (hN : N ≠ 0) {c : ℝ}
    (h : ∀ v ∈ S, inner ℝ N (G v) ≤ c) (h' : ∀ v ∈ S, c ≤ inner ℝ N (G' v)) :
    volume (G '' convexHull ℝ S ∩ G' '' convexHull ℝ S) = 0 := by
  rw [image_hull, image_hull]
  apply hull_null hN
  · rintro _ ⟨v, hv, rfl⟩; exact h v hv
  · rintro _ ⟨v, hv, rfl⟩; exact h' v hv

/-- the piece of 6-VIII in the cube frame -/
def cubeVIII (k : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, 1, 0], !₂[1 / 2, 1, 0], !₂[3 / 2 - k, k, 0], !₂[0, 1, 1 / 2],
    !₂[0, 3 / 2 - k, k], !₂[1 / 2, 1 / 2, 1 / 2]}

section CubeVIII

variable {k : ℝ} (hk0 : 1 / 2 ≤ k) (hk1 : k ≤ 1)
include hk0 hk1

theorem cubeVIII_box (p : Fin 3 × Fin 2) : g8 p '' cubeVIII k ⊆ unitBox := by
  rw [cubeVIII, image_hull]
  apply hull_sub_unitBox
  rintro _ ⟨v, hv, rfl⟩ i
  obtain ⟨j, e⟩ := p
  simp only [mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases j <;> fin_cases e <;> fin_cases i <;>
    simp [g8, m8, isoR_coord, cycM] <;>
    first | (constructor <;> ((try norm_num) <;> linarith)) | ((try norm_num) <;> linarith)

set_option maxHeartbeats 2000000 in
theorem cubeVIII_null {p q : Fin 3 × Fin 2} (h : p ≠ q) : volume (g8 p '' cubeVIII k ∩ g8 q '' cubeVIII k) = 0 := by
  have hc0 : (!₂[-k, 3 / 2 - k, 2 * k - 3 / 2] : Space) ≠ 0 := by
    intro h; have h0 := congrArg (fun z : Space => z 0) h; have h1 := congrArg (fun z : Space => z 1) h
    simp at h0 h1; linarith
  have hc1 : (!₂[2 * k - 3 / 2, -k, 3 / 2 - k] : Space) ≠ 0 := by
    intro h; have h0 := congrArg (fun z : Space => z 1) h; have h1 := congrArg (fun z : Space => z 2) h
    simp at h0 h1; linarith
  have hc2 : (!₂[3 / 2 - k, 2 * k - 3 / 2, -k] : Space) ≠ 0 := by
    intro h; have h0 := congrArg (fun z : Space => z 0) h; have h1 := congrArg (fun z : Space => z 2) h
    simp at h0 h1; linarith
  have hd0 : (!₂[k, -(3 / 2 - k), -(2 * k - 3 / 2)] : Space) ≠ 0 := by
    intro h; have h0 := congrArg (fun z : Space => z 0) h; have h1 := congrArg (fun z : Space => z 1) h
    simp at h0 h1; linarith
  have hd1 : (!₂[-(2 * k - 3 / 2), k, -(3 / 2 - k)] : Space) ≠ 0 := by
    intro h; have h0 := congrArg (fun z : Space => z 1) h; have h1 := congrArg (fun z : Space => z 2) h
    simp at h0 h1; linarith
  have hd2 : (!₂[-(3 / 2 - k), -(2 * k - 3 / 2), k] : Space) ≠ 0 := by
    intro h; have h0 := congrArg (fun z : Space => z 0) h; have h1 := congrArg (fun z : Space => z 2) h
    simp at h0 h1; linarith
  have h111 : (!₂[1, 1, 1] : Space) ≠ 0 := by intro h; have := congrArg (fun z : Space => z 0) h; simp at this
  have hm111 : (!₂[-1, -1, -1] : Space) ≠ 0 := by intro h; have := congrArg (fun z : Space => z 0) h; simp at this
  rw [cubeVIII]
  obtain ⟨j, e⟩ := p
  obtain ⟨j', e'⟩ := q
  fin_cases j <;> fin_cases e <;> fin_cases j' <;> fin_cases e'
  · exact absurd rfl h
  · exact img_hull_null hd0 (c := 0) (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
      (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
  · exact img_hull_null hc1 (c := 0) (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
      (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
  · exact img_hull_null h111 (c := 3 / 2) (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
      (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
  · exact img_hull_null hd0 (c := 0) (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
      (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
  · exact img_hull_null h111 (c := 3 / 2) (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
      (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
  · exact img_hull_null hc0 (c := 0) (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
      (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
  · exact absurd rfl h
  · exact img_hull_null hm111 (c := -3 / 2) (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
      (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
  · exact img_hull_null hd1 (c := 0) (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
      (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
  · exact img_hull_null hm111 (c := -3 / 2) (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
      (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
  · exact img_hull_null hc0 (c := 0) (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
      (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
  · exact img_hull_null hd1 (c := 0) (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
      (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
  · exact img_hull_null h111 (c := 3 / 2) (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
      (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
  · exact absurd rfl h
  · exact img_hull_null hd1 (c := 0) (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
      (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
  · exact img_hull_null hc2 (c := 0) (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
      (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
  · exact img_hull_null h111 (c := 3 / 2) (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
      (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
  · exact img_hull_null hm111 (c := -3 / 2) (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
      (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
  · exact img_hull_null hc1 (c := 0) (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
      (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
  · exact img_hull_null hc1 (c := 0) (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
      (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
  · exact absurd rfl h
  · exact img_hull_null hm111 (c := -3 / 2) (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
      (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
  · exact img_hull_null hd2 (c := 0) (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
      (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
  · exact img_hull_null hc0 (c := 0) (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
      (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
  · exact img_hull_null h111 (c := 3 / 2) (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
      (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
  · exact img_hull_null hd2 (c := 0) (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
      (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
  · exact img_hull_null h111 (c := 3 / 2) (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
      (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
  · exact absurd rfl h
  · exact img_hull_null hc0 (c := 0) (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
      (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
  · exact img_hull_null hm111 (c := -3 / 2) (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
      (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
  · exact img_hull_null hd0 (c := 0) (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
      (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
  · exact img_hull_null hm111 (c := -3 / 2) (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
      (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
  · exact img_hull_null hc2 (c := 0) (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
      (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
  · exact img_hull_null hd0 (c := 0) (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
      (by
      intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [g8, m8, cycM, isoR_coord, inner3] <;> nlinarith)
  · exact absurd rfl h

theorem volume_cubeVIII : ENNReal.ofReal (1 / 6) ≤ volume (cubeVIII k) := by
  set O : Space := !₂[0, 0, 0]; set A : Space := !₂[0, 1, 0]; set B : Space := !₂[1 / 2, 1, 0]
  set X : Space := !₂[3 / 2 - k, k, 0]; set D : Space := !₂[0, 1, 1 / 2]; set Y : Space := !₂[0, 3 / 2 - k, k]
  set C : Space := !₂[1 / 2, 1 / 2, 1 / 2]
  have hc : Convex ℝ (cubeVIII k) := convex_convexHull ℝ _
  have m : ∀ v ∈ ({O, A, B, X, D, Y, C} : Set Space), v ∈ cubeVIII k := fun v hv => subset_convexHull ℝ _ hv
  set T1 := convexHull ℝ {C, O, X, B}
  set T2 := convexHull ℝ {C, O, B, A}
  set T3 := convexHull ℝ {C, O, A, D}
  set T4 := convexHull ℝ {C, O, D, Y}
  set T5 := convexHull ℝ {C, A, B, D}
  have hsub : T1 ∪ T2 ∪ T3 ∪ T4 ∪ T5 ⊆ cubeVIII k := by
    refine union_subset (union_subset (union_subset (union_subset ?_ ?_) ?_) ?_) ?_ <;>
      exact tet_sub hc (m _ (by simp)) (m _ (by simp)) (m _ (by simp)) (m _ (by simp))
  have axB : (!₂[-1, 1 / 2, 1 / 2] : Space) ≠ 0 := by intro h; have := congrArg (fun z : Space => z 0) h; simp at this
  have axA : (!₂[-1, 0, 1] : Space) ≠ 0 := by intro h; have := congrArg (fun z : Space => z 0) h; simp at this
  have axD : (!₂[-1 / 2, -1 / 2, 1] : Space) ≠ 0 := by intro h; have := congrArg (fun z : Space => z 2) h; simp at this
  have pAB : (!₂[0, 1, 1] : Space) ≠ 0 := by intro h; have := congrArg (fun z : Space => z 1) h; simp at this
  have pAD : (!₂[1, 1, 0] : Space) ≠ 0 := by intro h; have := congrArg (fun z : Space => z 0) h; simp at this
  have tl : ∀ {N : Space} (hN : N ≠ 0) (c : ℝ) {a b c' d a' b' c'' d' : Space},
      (∀ v ∈ ({a, b, c', d} : Set Space), inner ℝ N v ≤ c) → (∀ v ∈ ({a', b', c'', d'} : Set Space), c ≤ inner ℝ N v) →
      volume (convexHull ℝ {a, b, c', d} ∩ convexHull ℝ {a', b', c'', d'}) = 0 :=
    by intro N hN c a b c' d a' b' c'' d' h h'; exact hull_null hN h h'
  have pts : ∀ {P : Space → Prop} {a b c' d : Space}, P a → P b → P c' → P d → ∀ v ∈ ({a, b, c', d} : Set Space), P v := by
    intro P a b c' d ha hb hc hd v hv
    simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have n12 : volume (T1 ∩ T2) = 0 := tl axB 0 (pts (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith)
    (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith))
    (pts (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith))
  have n13 : volume (T1 ∩ T3) = 0 := tl axB 0 (pts (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith)
    (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith))
    (pts (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith))
  have n14 : volume (T1 ∩ T4) = 0 := tl axB 0 (pts (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith)
    (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith))
    (pts (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith))
  have n15 : volume (T1 ∩ T5) = 0 := tl axB 0 (pts (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith)
    (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith))
    (pts (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith))
  have n23 : volume (T2 ∩ T3) = 0 := tl axA 0 (pts (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith)
    (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith))
    (pts (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith))
  have n24 : volume (T2 ∩ T4) = 0 := tl axA 0 (pts (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith)
    (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith))
    (pts (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith))
  have n25 : volume (T2 ∩ T5) = 0 := by
    skip
    exact tl pAB 1 (pts (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith)
      (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith))
      (pts (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith))
  have n34 : volume (T3 ∩ T4) = 0 := tl axD 0 (pts (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith)
    (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith))
    (pts (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith))
  have n35 : volume (T3 ∩ T5) = 0 := tl pAD 1 (pts (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith)
    (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith))
    (pts (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith))
  have n45 : volume (T4 ∩ T5) = 0 := by
    rw [inter_comm]
    exact tl axD 0 (pts (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith)
      (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith))
      (pts (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith) (by simp [O, A, B, X, D, Y, C, inner3] <;> linarith))
  have hU : volume (T1 ∪ T2 ∪ T3 ∪ T4 ∪ T5) =
      volume T1 + volume T2 + volume T3 + volume T4 + volume T5 := by
    rw [measure_union₀ (tet_nullmeas _ _ _ _), measure_union₀ (tet_nullmeas _ _ _ _),
      measure_union₀ (tet_nullmeas _ _ _ _), measure_union₀ (tet_nullmeas _ _ _ _)]
    · exact n12
    · rw [AEDisjoint, union_inter_distrib_right]; exact measure_union_null n13 n23
    · rw [AEDisjoint, union_inter_distrib_right, union_inter_distrib_right]
      exact measure_union_null (measure_union_null n14 n24) n34
    · rw [AEDisjoint, union_inter_distrib_right, union_inter_distrib_right, union_inter_distrib_right]
      exact measure_union_null (measure_union_null (measure_union_null n15 n25) n35) n45
  have v1 := volume_tet_ge C O X B
  have v2 := volume_tet_ge C O B A
  have v3 := volume_tet_ge C O A D
  have v4 := volume_tet_ge C O D Y
  have v5 := volume_tet_ge C A B D
  rw [show |rdet (O - C) (X - O) (B - X)| / 6 = (1 - k) / 8 by
    rw [show rdet (O - C) (X - O) (B - X) = -(3 / 4 * (1 - k)) by simp [C, O, X, B, rdet]; ring, abs_neg,
      abs_of_nonneg (by linarith)]; ring] at v1
  rw [show |rdet (O - C) (B - O) (A - B)| / 6 = 1 / 24 by
    rw [show rdet (O - C) (B - O) (A - B) = -(1 / 4) by simp [C, O, A, B, rdet]; ring]; norm_num] at v2
  rw [show |rdet (O - C) (A - O) (D - A)| / 6 = 1 / 24 by
    rw [show rdet (O - C) (A - O) (D - A) = -(1 / 4) by simp [C, O, A, D, rdet]; ring]; norm_num] at v3
  rw [show |rdet (O - C) (D - O) (Y - D)| / 6 = (2 * k - 1) / 16 by
    rw [show rdet (O - C) (D - O) (Y - D) = -(3 / 8 * (2 * k - 1)) by simp [C, O, D, Y, rdet]; ring, abs_neg,
      abs_of_nonneg (by linarith)]; ring] at v4
  rw [show |rdet (A - C) (B - A) (D - B)| / 6 = 1 / 48 by
    rw [show rdet (A - C) (B - A) (D - B) = -(1 / 8) by simp [C, A, B, D, rdet]; ring]; norm_num] at v5
  refine le_trans ?_ (measure_mono hsub)
  rw [hU, show (1 / 6 : ℝ) = (1 - k) / 8 + 1 / 24 + 1 / 24 + (2 * k - 1) / 16 + 1 / 48 by ring,
    ENNReal.ofReal_add (by linarith) (by norm_num), ENNReal.ofReal_add (by linarith) (by linarith),
    ENNReal.ofReal_add (by linarith) (by norm_num), ENNReal.ofReal_add (by linarith) (by norm_num)]
  gcongr

theorem cubeVIII_tiling : IsTiling (cubeVIII k) (fun p : (Fin 3 × Fin 2) × (Fin 3 → ℤ) =>
    (g8 p.1).trans (AffineIsometryEquiv.constVAdd ℝ Space (latR unitB p.2))) := by
  refine cube_cells_tiling (P := cubeVIII k) (by unfold cubeVIII; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ))
    (convex_convexHull ℝ _) g8 (cubeVIII_box hk0 hk1) (fun p q h => cubeVIII_null hk0 hk1 h) ?_
  have hv : ∀ p, volume (g8 p '' cubeVIII k) = volume (cubeVIII k) := fun p => volume_isometry_image _ _
  rw [Finset.sum_congr rfl (fun p _ => hv p)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  calc ENNReal.ofReal 1 = (3 * 2 : ℕ) • ENNReal.ofReal (1 / 6) := by
        rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    _ ≤ (3 * 2 : ℕ) • volume (cubeVIII k) := by gcongr; exact volume_cubeVIII hk0 hk1

end CubeVIII

/-- **every member of Goldberg's 6-VIII fills space** (`r ≠ s`, `r + 2 s ≠ 0`, `a > 0`) -/
theorem goldberg6VIII_fillsSpace {r s a : ℝ} (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (ha : 0 < a) :
    FillsSpace (goldberg6VIII r s a) := by
  have ha1 : 0 < a + 1 := by linarith
  set k := (a + 1 / 2) / (a + 1)
  have hk0 : 1 / 2 ≤ k := by rw [le_div_iff₀ ha1]; linarith
  have hk1 : k ≤ 1 := by rw [div_le_one ha1]; linarith
  have h := circ_transfer' r s h1 h2 (fun p : Fin 3 × Fin 2 => m8 p.1 p.2) (fun p => m8_ortho p.1 p.2)
    (fun p : Fin 3 × Fin 2 => if p.2 = 0 then 0 else !₂[1, 1, 1]) (fun p z => m8_circL p.1 p.2 r s z) id
    (cubeVIII_tiling hk0 hk1)
  convert h using 1
  rw [cubeVIII, ← ContinuousLinearEquiv.coe_toLinearEquiv, ← LinearEquiv.coe_toLinearMap,
    LinearMap.image_convexHull, goldberg6VIII]
  congr 1
  simp only [image_insert_eq, image_singleton, LinearEquiv.coe_toLinearMap,
    ContinuousLinearEquiv.coe_toLinearEquiv, circE_apply]
  have ha1' : a + 1 ≠ 0 := ha1.ne'
  repeat' first | apply insert_eq_of | apply singleton_eq_of
  all_goals (ext i; fin_cases i <;> simp [circL_apply, k] <;> field_simp <;> ring)

/-! ## 6-XIV: the 6-VIII piece of the rhombohedron `(-1, 1, 1)`, `(1, -1, 1)`, `(1, 1, -1)`, mirrored -/

/-- a tiling by motions whose linear parts commute with a circulant map is carried by it -/
theorem circ_transfer_gen {ι : Type} (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) {P : Set Space}
    (A : ι → Fin 3 → Fin 3 → ℝ) (hA : ∀ i, OrthoR (A i)) (t : ι → Space)
    (hcomm : ∀ i z, matL (A i) (circL r s z) = circL r s (matL (A i) z))
    (ht : IsTiling P (fun i => isoR (A i) (hA i) (t i))) : FillsSpace (circE r s h1 h2 '' P) := by
  refine ⟨_, _, tiles_map (circE r s h1 h2) (h := fun i => isoR (A i) (hA i) (circE r s h1 h2 (t i))) ?_ ht⟩
  intro i z
  simp only [isoR_apply, map_add, circE_apply, hcomm]

/-- the swap of `y` and `z` as a linear equivalence -/
noncomputable def swapE : Space ≃L[ℝ] Space :=
  (LinearEquiv.ofInvolutive (matL swapYZ) (fun z => by ext i; fin_cases i <;> simp [matL_apply, swapYZ])).toContinuousLinearEquiv

theorem swapE_apply (z : Space) : swapE z = matL swapYZ z := rfl

/-- the conjugated motion matrices -/
def m14 (p : Fin 3 × Fin 2) : Fin 3 → Fin 3 → ℝ := fun a b => ∑ c, ∑ d, swapYZ a c * m8 p.1 p.2 c d * swapYZ d b

theorem m14_ortho (p : Fin 3 × Fin 2) : OrthoR (m14 p) := by
  obtain ⟨j, e⟩ := p
  fin_cases j <;> fin_cases e <;> simp [OrthoR, m14, m8, cycM, swapYZ, Fin.sum_univ_three]

/-- **every member of Goldberg's 6-XIV fills space** (`-1 < a < 0`) -/
theorem goldberg6XIV_fillsSpace {a : ℝ} (ha0 : -1 < a) (ha1 : a < 0) : FillsSpace (goldberg6XIV a) := by
  set k := (1 - a) / 2
  have hk0 : 1 / 2 ≤ k := by simp only [k]; linarith
  have hk1 : k ≤ 1 := by simp only [k]; linarith
  have ht := cubeVIII_tiling hk0 hk1
  -- the mirrored tiling
  have ht' : IsTiling (swapE '' cubeVIII k) (fun p : (Fin 3 × Fin 2) × (Fin 3 → ℤ) =>
      isoR (m14 p.1) (m14_ortho p.1)
        (swapE ((if p.1.2 = 0 then (0 : Space) else !₂[1, 1, 1]) + latR unitB p.2))) := by
    refine tiles_map swapE ?_ ht
    rintro ⟨⟨j, e⟩, x⟩ z
    simp only [AffineIsometryEquiv.coe_trans, Function.comp_apply, AffineIsometryEquiv.coe_constVAdd,
      vadd_eq_add, isoR_apply, swapE_apply, g8, map_add]
    ext i
    fin_cases j <;> fin_cases e <;> fin_cases i <;>
      simp [matL_apply, m14, m8, cycM, swapYZ, Fin.sum_univ_three] <;> ring
  have h12 : (-1 : ℝ) ≠ 1 := by norm_num
  have h22 : (-1 : ℝ) + 2 * 1 ≠ 0 := by norm_num
  have h := circ_transfer_gen (-1) 1 h12 h22 (fun p : (Fin 3 × Fin 2) × (Fin 3 → ℤ) => m14 p.1)
    (fun p => m14_ortho p.1) _ (by
      rintro ⟨⟨j, e⟩, x⟩ z
      ext i
      fin_cases j <;> fin_cases e <;> fin_cases i <;>
        simp [matL_apply, m14, m8, cycM, swapYZ, Fin.sum_univ_three, circL_apply] <;> ring) ht'
  convert h using 1
  have lin_hull : ∀ (L : Space ≃L[ℝ] Space) (S : Set Space), L '' convexHull ℝ S = convexHull ℝ (L '' S) :=
    fun L S => by
      rw [← ContinuousLinearEquiv.coe_toLinearEquiv, ← LinearEquiv.coe_toLinearMap, LinearMap.image_convexHull]
  rw [cubeVIII, lin_hull, lin_hull, goldberg6XIV, image_image]
  congr 1
  simp only [image_insert_eq, image_singleton, circE_apply, swapE_apply]
  have e1 : circL (-1) 1 (matL swapYZ !₂[0, 0, 0]) = !₂[0, 0, 0] := by
    ext i; fin_cases i <;> simp [circL_apply, matL_apply, swapYZ]
  have e2 : circL (-1) 1 (matL swapYZ !₂[0, 1, 0]) = !₂[1, 1, -1] := by
    ext i; fin_cases i <;> simp [circL_apply, matL_apply, swapYZ] <;> norm_num
  have e3 : circL (-1) 1 (matL swapYZ !₂[1 / 2, 1, 0]) = !₂[1 / 2, 3 / 2, -1 / 2] := by
    ext i; fin_cases i <;> simp [circL_apply, matL_apply, swapYZ] <;> norm_num
  have e4 : circL (-1) 1 (matL swapYZ !₂[3 / 2 - k, k, 0]) = !₂[-a - 1 / 2, 3 / 2, a + 1 / 2] := by
    ext i; fin_cases i <;> simp [circL_apply, matL_apply, swapYZ, k] <;> ring
  have e5 : circL (-1) 1 (matL swapYZ !₂[0, 1, 1 / 2]) = !₂[3 / 2, 1 / 2, -1 / 2] := by
    ext i; fin_cases i <;> simp [circL_apply, matL_apply, swapYZ] <;> norm_num
  have e6 : circL (-1) 1 (matL swapYZ !₂[0, 3 / 2 - k, k]) = !₂[3 / 2, a + 1 / 2, -a - 1 / 2] := by
    ext i; fin_cases i <;> simp [circL_apply, matL_apply, swapYZ, k] <;> ring
  have e7 : circL (-1) 1 (matL swapYZ !₂[1 / 2, 1 / 2, 1 / 2]) = !₂[1 / 2, 1 / 2, 1 / 2] := by
    ext i; fin_cases i <;> simp [circL_apply, matL_apply, swapYZ] <;> norm_num
  rw [e1, e2, e3, e4, e5, e6, e7]
  ext z
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

end GoldbergRevisited
