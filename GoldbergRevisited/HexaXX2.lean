module

public import GoldbergRevisited.Statement
public import GoldbergRevisited.HexaXX1

@[expose] public section

/-!
# Goldberg's 6-XX-2 (doubly truncated isosceles right triangle prism): every member fills space

M. Goldberg, On the space-filling hexahedra, Geom. Dedicata 6 (1977), table p. 103: "6-XX-2, doubly truncated
isosceles right triangle prism, 10 edges, 1/4 of square prism". The text gives no construction; the piece is rebuilt
from the drawing and the caption. For `k, h > 0` the piece has the corners `B = (0,0,0)`, `L = (1,0,-k)`,
`R = (0,1,k)`, `A = (0,0,k+h)`, `L' = (1,0,k)`, `D = (1/2,1/2,k+h/2)`, the faces `BLR` (in the plane
`z = k(y - x)`), `BLL'A`, `BRA`, `LRDL'`, `AL'D`, `ADR` (6 corners, 10 edges), and volume `(2k+h)/4`, a quarter of
the square prism `[0,1]² × [0, 2k+h]`. It is the part above the plane `z = k(y - x)` (through
the two-fold axis) of the triangular prism `T × [-k, k]`, `T` the triangle `(0,0)`, `(1,0)`, `(0,1)`, with the double
pyramid of 6-XX-0 (height `h`) on top.

Tiling (proper motions only): the piece and its images under `C2z : (x,y,z) ↦ (1-x,1-y,z)`,
`C2y : (x,y,z) ↦ (1-x,y,m-z)`, `C2x = C2z C2y` and `r : (x,y,z) ↦ (y,x,-z)` composed with these (`m = 2k+h`),
translated by the lattice `(1,0,0)`, `(0,1,0)`, `(0,0,2m)`: eight copies per cell of volume `2m`.

Proof: `tiling_of_cells`. Copies in different unit columns are separated by the column walls; in one column, copies
two or more periods apart by a horizontal plane; the remaining pairs (same period or one period apart) by explicit
planes; the piece contains four tetrahedra (a cone from `B`) of total volume `(2k+h)/4`.
-/

namespace GoldbergRevisited

open Set MeasureTheory Pointwise

variable {k h : ℝ}

theorem ne_zero_of_one {N : Space} (h : N 1 ≠ 0) : N ≠ 0 := by
  intro h0; apply h; rw [h0]; rfl

/-- two hulls, the second translated by `t`, on the two sides of a plane -/
theorem hull_null_le_shift {N : Space} (hN : N ≠ 0) {c : ℝ} {X Y : Set Space} (t : Space)
    (hX : ∀ v ∈ X, inner ℝ N v ≤ c) (hY : ∀ v ∈ Y, c ≤ inner ℝ N v + inner ℝ N t) :
    volume (convexHull ℝ X ∩ (t +ᵥ convexHull ℝ Y)) = 0 ∧
      volume (convexHull ℝ Y ∩ (-t +ᵥ convexHull ℝ X)) = 0 := by
  have hY' := hull_inner_ge (c := c - inner ℝ N t) (S := Y) (N := N) (fun v hv => by linarith [hY v hv])
  have hX' := hull_inner_le hX
  constructor
  · apply null_of_sides hN hX'
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hz
    rw [vadd_eq_add, inner_add_right]; linarith [hY' w hw]
  · rw [inter_comm]
    apply null_of_sides hN (c := c - inner ℝ N t)
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hz
      rw [vadd_eq_add, inner_add_right, inner_neg_right]; linarith [hX' w hw]
    · exact hY'

/-- the corners of copy 0 -/
def xx2V0 (k h : ℝ) : Set Space :=
  {!₂[0, 0, 0], !₂[1, 0, -k], !₂[0, 1, k], !₂[0, 0, h + k], !₂[1, 0, k], !₂[1/2, 1/2, h/2 + k]}

/-- the corners of copy 1 -/
def xx2V1 (k h : ℝ) : Set Space :=
  {!₂[1, 1, 0], !₂[0, 1, -k], !₂[1, 0, k], !₂[1, 1, h + k], !₂[0, 1, k], !₂[1/2, 1/2, h/2 + k]}

/-- the corners of copy 2 -/
def xx2V2 (k h : ℝ) : Set Space :=
  {!₂[1, 0, h + 2*k], !₂[0, 0, h + 3*k], !₂[1, 1, h + k], !₂[1, 0, k], !₂[0, 0, h + k], !₂[1/2, 1/2, h/2 + k]}

/-- the corners of copy 3 -/
def xx2V3 (k h : ℝ) : Set Space :=
  {!₂[0, 1, h + 2*k], !₂[1, 1, h + 3*k], !₂[0, 0, h + k], !₂[0, 1, k], !₂[1, 1, h + k], !₂[1/2, 1/2, h/2 + k]}

/-- the corners of copy 4 -/
def xx2V4 (k h : ℝ) : Set Space :=
  {!₂[0, 0, 0], !₂[0, 1, k], !₂[1, 0, -k], !₂[0, 0, -h - k], !₂[0, 1, -k], !₂[1/2, 1/2, -h/2 - k]}

/-- the corners of copy 5 -/
def xx2V5 (k h : ℝ) : Set Space :=
  {!₂[1, 1, 0], !₂[1, 0, k], !₂[0, 1, -k], !₂[1, 1, -h - k], !₂[1, 0, -k], !₂[1/2, 1/2, -h/2 - k]}

/-- the corners of copy 6 -/
def xx2V6 (k h : ℝ) : Set Space :=
  {!₂[0, 1, -h - 2*k], !₂[0, 0, -h - 3*k], !₂[1, 1, -h - k], !₂[0, 1, -k], !₂[0, 0, -h - k], !₂[1/2, 1/2, -h/2 - k]}

/-- the corners of copy 7 -/
def xx2V7 (k h : ℝ) : Set Space :=
  {!₂[1, 0, -h - 2*k], !₂[1, 1, -h - 3*k], !₂[0, 0, -h - k], !₂[1, 0, -k], !₂[1, 1, -h - k], !₂[1/2, 1/2, -h/2 - k]}

def xx2V (k h : ℝ) : Fin 8 → Set Space :=
  ![xx2V0 k h, xx2V1 k h, xx2V2 k h, xx2V3 k h, xx2V4 k h, xx2V5 k h, xx2V6 k h, xx2V7 k h]

def xx2M1 : Fin 3 → Fin 3 → ℝ := ![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]]
theorem xx2M1_ortho : OrthoR xx2M1 := by simp only [OrthoR, xx2M1]; norm_num

def xx2M2 : Fin 3 → Fin 3 → ℝ := ![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]]
theorem xx2M2_ortho : OrthoR xx2M2 := by simp only [OrthoR, xx2M2]; norm_num

def xx2M3 : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]]
theorem xx2M3_ortho : OrthoR xx2M3 := by simp only [OrthoR, xx2M3]; norm_num

def xx2M4 : Fin 3 → Fin 3 → ℝ := ![![0, 1, 0], ![1, 0, 0], ![0, 0, -1]]
theorem xx2M4_ortho : OrthoR xx2M4 := by simp only [OrthoR, xx2M4]; norm_num

def xx2M5 : Fin 3 → Fin 3 → ℝ := ![![0, -1, 0], ![-1, 0, 0], ![0, 0, -1]]
theorem xx2M5_ortho : OrthoR xx2M5 := by simp only [OrthoR, xx2M5]; norm_num

def xx2M6 : Fin 3 → Fin 3 → ℝ := ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 1]]
theorem xx2M6_ortho : OrthoR xx2M6 := by simp only [OrthoR, xx2M6]; norm_num

def xx2M7 : Fin 3 → Fin 3 → ℝ := ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]]
theorem xx2M7_ortho : OrthoR xx2M7 := by simp only [OrthoR, xx2M7]; norm_num

/-- the eight motions (proper) -/
noncomputable def xx2g (k h : ℝ) : Fin 8 → Space ≃ᵃⁱ[ℝ] Space :=
  ![AffineIsometryEquiv.refl ℝ Space, isoR xx2M1 xx2M1_ortho !₂[1, 1, 0], isoR xx2M2 xx2M2_ortho !₂[1, 0, h + 2*k], isoR xx2M3 xx2M3_ortho !₂[0, 1, h + 2*k], isoR xx2M4 xx2M4_ortho !₂[0, 0, 0], isoR xx2M5 xx2M5_ortho !₂[1, 1, 0], isoR xx2M6 xx2M6_ortho !₂[0, 1, -h - 2*k], isoR xx2M7 xx2M7_ortho !₂[1, 0, -h - 2*k]]

theorem xx2_img (i : Fin 8) : xx2g k h i '' goldberg6XX2 k h = convexHull ℝ (xx2V k h i) := by
  rw [goldberg6XX2, image_hull]
  congr 1
  fin_cases i <;> simp only [xx2g, xx2V, xx2V0, xx2V1, xx2V2, xx2V3, xx2V4, xx2V5, xx2V6, xx2V7, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    AffineIsometryEquiv.coe_refl, image_id, image_insert_eq, image_singleton] <;>
    (repeat' first | apply insert_eq_of | apply singleton_eq_of) <;>
    (try (ext j; fin_cases j <;> simp [isoR_coord, xx2M1, xx2M2, xx2M3, xx2M4, xx2M5, xx2M6, xx2M7] <;> ring))

/-- every copy lies in the unit column, between heights `-(3k+h)` and `3k+h` -/
theorem xx2_vtx (hk : 0 < k) (hh : 0 < h) (i : Fin 8) : ∀ v ∈ xx2V k h i,
    0 ≤ v 0 ∧ v 0 ≤ 1 ∧ 0 ≤ v 1 ∧ v 1 ≤ 1 ∧ -(3 * k + h) ≤ v 2 ∧ v 2 ≤ 3 * k + h := by
  fin_cases i <;> intro v hv <;>
    simp only [xx2V, xx2V0, xx2V1, xx2V2, xx2V3, xx2V4, xx2V5, xx2V6, xx2V7, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
      mem_insert_iff, mem_singleton_iff] at hv <;>
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> (repeat (apply And.intro)) <;> linarith

theorem xx2p_0_1 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V0 k h) ∩ convexHull ℝ (xx2V1 k h)) = 0 :=
  hull_null_le (N := !₂[1, 1, 0]) (c := 1) (ne_zero_of_zero (by norm_num))
      (by intro v hv; simp only [xx2V0, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V1, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2p_0_2 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V0 k h) ∩ convexHull ℝ (xx2V2 k h)) = 0 :=
  hull_null_le (N := !₂[h/2, 0, 1/2]) (c := h/2 + k/2) (ne_zero_of_two (by norm_num))
      (by intro v hv; simp only [xx2V0, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V2, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2p_0_3 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V0 k h) ∩ convexHull ℝ (xx2V3 k h)) = 0 :=
  hull_null_le (N := !₂[0, h/2, 1/2]) (c := h/2 + k/2) (ne_zero_of_two (by norm_num))
      (by intro v hv; simp only [xx2V0, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V3, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2p_0_4 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V0 k h) ∩ convexHull ℝ (xx2V4 k h)) = 0 :=
  hull_null_le (N := !₂[-k, k, -1]) (c := 0) (ne_zero_of_two (by norm_num))
      (by intro v hv; simp only [xx2V0, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V4, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2p_0_5 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V0 k h) ∩ convexHull ℝ (xx2V5 k h)) = 0 :=
  hull_null_le (N := !₂[1, 1, 0]) (c := 1) (ne_zero_of_zero (by norm_num))
      (by intro v hv; simp only [xx2V0, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V5, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2p_0_6 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V0 k h) ∩ convexHull ℝ (xx2V6 k h)) = 0 :=
  hull_null_le (N := !₂[0, 0, -1]) (c := k) (ne_zero_of_two (by norm_num))
      (by intro v hv; simp only [xx2V0, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V6, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2p_0_7 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V0 k h) ∩ convexHull ℝ (xx2V7 k h)) = 0 :=
  hull_null_le (N := !₂[0, 0, -1]) (c := k) (ne_zero_of_two (by norm_num))
      (by intro v hv; simp only [xx2V0, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V7, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2p_1_2 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V1 k h) ∩ convexHull ℝ (xx2V2 k h)) = 0 :=
  hull_null_le (N := !₂[0, -h/2, 1/2]) (c := k/2) (ne_zero_of_two (by norm_num))
      (by intro v hv; simp only [xx2V1, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V2, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2p_1_3 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V1 k h) ∩ convexHull ℝ (xx2V3 k h)) = 0 :=
  hull_null_le (N := !₂[-h/2, 0, 1/2]) (c := k/2) (ne_zero_of_two (by norm_num))
      (by intro v hv; simp only [xx2V1, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V3, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2p_1_4 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V1 k h) ∩ convexHull ℝ (xx2V4 k h)) = 0 :=
  hull_null_le (N := !₂[-1, -1, 0]) (c := -1) (ne_zero_of_zero (by norm_num))
      (by intro v hv; simp only [xx2V1, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V4, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2p_1_5 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V1 k h) ∩ convexHull ℝ (xx2V5 k h)) = 0 :=
  hull_null_le (N := !₂[k, -k, -1]) (c := 0) (ne_zero_of_two (by norm_num))
      (by intro v hv; simp only [xx2V1, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V5, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2p_1_6 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V1 k h) ∩ convexHull ℝ (xx2V6 k h)) = 0 :=
  hull_null_le (N := !₂[0, 0, -1]) (c := k) (ne_zero_of_two (by norm_num))
      (by intro v hv; simp only [xx2V1, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V6, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2p_1_7 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V1 k h) ∩ convexHull ℝ (xx2V7 k h)) = 0 :=
  hull_null_le (N := !₂[0, 0, -1]) (c := k) (ne_zero_of_two (by norm_num))
      (by intro v hv; simp only [xx2V1, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V7, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2p_2_3 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V2 k h) ∩ convexHull ℝ (xx2V3 k h)) = 0 :=
  hull_null_le (N := !₂[-1, 1, 0]) (c := 0) (ne_zero_of_zero (by norm_num))
      (by intro v hv; simp only [xx2V2, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V3, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2p_2_4 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V2 k h) ∩ convexHull ℝ (xx2V4 k h)) = 0 :=
  hull_null_le (N := !₂[0, 0, -1]) (c := -k) (ne_zero_of_two (by norm_num))
      (by intro v hv; simp only [xx2V2, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V4, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2p_2_5 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V2 k h) ∩ convexHull ℝ (xx2V5 k h)) = 0 :=
  hull_null_le (N := !₂[0, 0, -1]) (c := -k) (ne_zero_of_two (by norm_num))
      (by intro v hv; simp only [xx2V2, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V5, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2p_2_6 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V2 k h) ∩ convexHull ℝ (xx2V6 k h)) = 0 :=
  hull_null_le (N := !₂[0, 0, -1]) (c := -k) (ne_zero_of_two (by norm_num))
      (by intro v hv; simp only [xx2V2, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V6, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2p_2_7 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V2 k h) ∩ convexHull ℝ (xx2V7 k h)) = 0 :=
  hull_null_le (N := !₂[0, 0, -1]) (c := -k) (ne_zero_of_two (by norm_num))
      (by intro v hv; simp only [xx2V2, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V7, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2p_3_4 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V3 k h) ∩ convexHull ℝ (xx2V4 k h)) = 0 :=
  hull_null_le (N := !₂[0, 0, -1]) (c := -k) (ne_zero_of_two (by norm_num))
      (by intro v hv; simp only [xx2V3, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V4, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2p_3_5 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V3 k h) ∩ convexHull ℝ (xx2V5 k h)) = 0 :=
  hull_null_le (N := !₂[0, 0, -1]) (c := -k) (ne_zero_of_two (by norm_num))
      (by intro v hv; simp only [xx2V3, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V5, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2p_3_6 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V3 k h) ∩ convexHull ℝ (xx2V6 k h)) = 0 :=
  hull_null_le (N := !₂[0, 0, -1]) (c := -k) (ne_zero_of_two (by norm_num))
      (by intro v hv; simp only [xx2V3, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V6, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2p_3_7 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V3 k h) ∩ convexHull ℝ (xx2V7 k h)) = 0 :=
  hull_null_le (N := !₂[0, 0, -1]) (c := -k) (ne_zero_of_two (by norm_num))
      (by intro v hv; simp only [xx2V3, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V7, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2p_4_5 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V4 k h) ∩ convexHull ℝ (xx2V5 k h)) = 0 :=
  hull_null_le (N := !₂[1, 1, 0]) (c := 1) (ne_zero_of_zero (by norm_num))
      (by intro v hv; simp only [xx2V4, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V5, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2p_4_6 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V4 k h) ∩ convexHull ℝ (xx2V6 k h)) = 0 :=
  hull_null_le (N := !₂[0, h/2, -1/2]) (c := h/2 + k/2) (ne_zero_of_two (by norm_num))
      (by intro v hv; simp only [xx2V4, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V6, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2p_4_7 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V4 k h) ∩ convexHull ℝ (xx2V7 k h)) = 0 :=
  hull_null_le (N := !₂[h/2, 0, -1/2]) (c := h/2 + k/2) (ne_zero_of_two (by norm_num))
      (by intro v hv; simp only [xx2V4, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V7, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2p_5_6 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V5 k h) ∩ convexHull ℝ (xx2V6 k h)) = 0 :=
  hull_null_le (N := !₂[-h/2, 0, -1/2]) (c := k/2) (ne_zero_of_two (by norm_num))
      (by intro v hv; simp only [xx2V5, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V6, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2p_5_7 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V5 k h) ∩ convexHull ℝ (xx2V7 k h)) = 0 :=
  hull_null_le (N := !₂[0, -h/2, -1/2]) (c := k/2) (ne_zero_of_two (by norm_num))
      (by intro v hv; simp only [xx2V5, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V7, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2p_6_7 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V6 k h) ∩ convexHull ℝ (xx2V7 k h)) = 0 :=
  hull_null_le (N := !₂[1, -1, 0]) (c := 0) (ne_zero_of_zero (by norm_num))
      (by intro v hv; simp only [xx2V6, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V7, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_0_0 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V0 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V0 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V0 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V0 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := h + k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V0, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V0, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_0_1 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V0 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V1 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V1 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V0 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := h + k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V0, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V1, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_0_2 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V0 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V2 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V2 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V0 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := h + k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V0, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V2, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_0_3 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V0 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V3 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V3 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V0 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := h + k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V0, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V3, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_0_4 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V0 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V4 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V4 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V0 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := h + k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V0, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V4, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_0_5 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V0 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V5 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V5 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V0 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := h + k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V0, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V5, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_0_6 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V0 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V6 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V6 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V0 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := h + k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V0, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V6, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_0_7 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V0 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V7 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V7 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V0 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := h + k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V0, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V7, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_1_0 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V1 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V0 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V0 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V1 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := h + k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V1, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V0, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_1_1 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V1 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V1 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V1 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V1 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := h + k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V1, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V1, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_1_2 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V1 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V2 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V2 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V1 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := h + k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V1, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V2, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_1_3 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V1 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V3 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V3 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V1 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := h + k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V1, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V3, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_1_4 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V1 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V4 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V4 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V1 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := h + k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V1, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V4, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_1_5 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V1 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V5 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V5 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V1 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := h + k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V1, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V5, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_1_6 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V1 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V6 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V6 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V1 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := h + k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V1, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V6, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_1_7 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V1 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V7 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V7 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V1 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := h + k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V1, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V7, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_2_0 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V2 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V0 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V0 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V2 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := h + 3*k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V2, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V0, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_2_1 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V2 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V1 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V1 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V2 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := h + 3*k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V2, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V1, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_2_2 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V2 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V2 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V2 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V2 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := h + 3*k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V2, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V2, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_2_3 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V2 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V3 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V3 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V2 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := h + 3*k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V2, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V3, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_2_4 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V2 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V4 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V4 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V2 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := h + 3*k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V2, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V4, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_2_5 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V2 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V5 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V5 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V2 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := h + 3*k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V2, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V5, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_2_6 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V2 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V6 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V6 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V2 k h))) = 0 :=
  hull_null_le_shift (N := !₂[-1, 1, 0]) (c := 0) (ne_zero_of_zero (by norm_num)) _
      (by intro v hv; simp only [xx2V2, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V6, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_2_7 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V2 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V7 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V7 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V2 k h))) = 0 :=
  hull_null_le_shift (N := !₂[k, k, 1]) (c := h + 3*k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V2, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V7, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_3_0 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V3 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V0 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V0 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V3 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := h + 3*k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V3, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V0, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_3_1 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V3 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V1 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V1 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V3 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := h + 3*k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V3, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V1, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_3_2 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V3 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V2 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V2 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V3 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := h + 3*k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V3, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V2, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_3_3 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V3 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V3 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V3 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V3 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := h + 3*k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V3, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V3, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_3_4 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V3 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V4 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V4 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V3 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := h + 3*k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V3, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V4, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_3_5 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V3 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V5 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V5 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V3 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := h + 3*k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V3, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V5, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_3_6 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V3 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V6 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V6 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V3 k h))) = 0 :=
  hull_null_le_shift (N := !₂[-k, -k, 1]) (c := h + k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V3, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V6, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_3_7 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V3 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V7 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V7 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V3 k h))) = 0 :=
  hull_null_le_shift (N := !₂[1, -1, 0]) (c := 0) (ne_zero_of_zero (by norm_num)) _
      (by intro v hv; simp only [xx2V3, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V7, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_4_0 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V4 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V0 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V0 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V4 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V4, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V0, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_4_1 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V4 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V1 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V1 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V4 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V4, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V1, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_4_2 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V4 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V2 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V2 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V4 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V4, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V2, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_4_3 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V4 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V3 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V3 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V4 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V4, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V3, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_4_4 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V4 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V4 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V4 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V4 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V4, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V4, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_4_5 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V4 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V5 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V5 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V4 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V4, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V5, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_4_6 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V4 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V6 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V6 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V4 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V4, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V6, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_4_7 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V4 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V7 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V7 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V4 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V4, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V7, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_5_0 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V5 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V0 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V0 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V5 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V5, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V0, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_5_1 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V5 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V1 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V1 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V5 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V5, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V1, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_5_2 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V5 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V2 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V2 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V5 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V5, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V2, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_5_3 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V5 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V3 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V3 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V5 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V5, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V3, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_5_4 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V5 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V4 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V4 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V5 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V5, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V4, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_5_5 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V5 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V5 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V5 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V5 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V5, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V5, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_5_6 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V5 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V6 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V6 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V5 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V5, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V6, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_5_7 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V5 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V7 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V7 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V5 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V5, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V7, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_6_0 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V6 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V0 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V0 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V6 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := -k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V6, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V0, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_6_1 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V6 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V1 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V1 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V6 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := -k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V6, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V1, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_6_2 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V6 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V2 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V2 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V6 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := -k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V6, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V2, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_6_3 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V6 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V3 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V3 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V6 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := -k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V6, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V3, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_6_4 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V6 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V4 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V4 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V6 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := -k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V6, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V4, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_6_5 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V6 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V5 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V5 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V6 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := -k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V6, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V5, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_6_6 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V6 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V6 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V6 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V6 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := -k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V6, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V6, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_6_7 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V6 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V7 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V7 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V6 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := -k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V6, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V7, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_7_0 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V7 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V0 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V0 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V7 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := -k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V7, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V0, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_7_1 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V7 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V1 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V1 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V7 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := -k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V7, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V1, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_7_2 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V7 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V2 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V2 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V7 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := -k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V7, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V2, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_7_3 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V7 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V3 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V3 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V7 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := -k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V7, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V3, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_7_4 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V7 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V4 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V4 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V7 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := -k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V7, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V4, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_7_5 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V7 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V5 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V5 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V7 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := -k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V7, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V5, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_7_6 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V7 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V6 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V6 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V7 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := -k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V7, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V6, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

theorem xx2q_7_7 (hk : 0 < k) (hh : 0 < h) :
    volume (convexHull ℝ (xx2V7 k h) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V7 k h))) = 0 ∧
    volume (convexHull ℝ (xx2V7 k h) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V7 k h))) = 0 :=
  hull_null_le_shift (N := !₂[0, 0, 1]) (c := -k) (ne_zero_of_two (by norm_num)) _
      (by intro v hv; simp only [xx2V7, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])
      (by intro v hv; simp only [xx2V7, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [inner3] <;> norm_num <;>
          nlinarith [mul_pos hk hh, mul_pos hk hk, mul_pos hh hh])

/-- copies in one period, distinct -/
theorem xx2_null0 (hk : 0 < k) (hh : 0 < h) (i j : Fin 8) (hij : i ≠ j) :
    volume (convexHull ℝ (xx2V k h i) ∩ convexHull ℝ (xx2V k h j)) = 0 := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact xx2p_0_1 hk hh
  · exact xx2p_0_2 hk hh
  · exact xx2p_0_3 hk hh
  · exact xx2p_0_4 hk hh
  · exact xx2p_0_5 hk hh
  · exact xx2p_0_6 hk hh
  · exact xx2p_0_7 hk hh
  · rw [inter_comm]; exact xx2p_0_1 hk hh
  · exact absurd rfl hij
  · exact xx2p_1_2 hk hh
  · exact xx2p_1_3 hk hh
  · exact xx2p_1_4 hk hh
  · exact xx2p_1_5 hk hh
  · exact xx2p_1_6 hk hh
  · exact xx2p_1_7 hk hh
  · rw [inter_comm]; exact xx2p_0_2 hk hh
  · rw [inter_comm]; exact xx2p_1_2 hk hh
  · exact absurd rfl hij
  · exact xx2p_2_3 hk hh
  · exact xx2p_2_4 hk hh
  · exact xx2p_2_5 hk hh
  · exact xx2p_2_6 hk hh
  · exact xx2p_2_7 hk hh
  · rw [inter_comm]; exact xx2p_0_3 hk hh
  · rw [inter_comm]; exact xx2p_1_3 hk hh
  · rw [inter_comm]; exact xx2p_2_3 hk hh
  · exact absurd rfl hij
  · exact xx2p_3_4 hk hh
  · exact xx2p_3_5 hk hh
  · exact xx2p_3_6 hk hh
  · exact xx2p_3_7 hk hh
  · rw [inter_comm]; exact xx2p_0_4 hk hh
  · rw [inter_comm]; exact xx2p_1_4 hk hh
  · rw [inter_comm]; exact xx2p_2_4 hk hh
  · rw [inter_comm]; exact xx2p_3_4 hk hh
  · exact absurd rfl hij
  · exact xx2p_4_5 hk hh
  · exact xx2p_4_6 hk hh
  · exact xx2p_4_7 hk hh
  · rw [inter_comm]; exact xx2p_0_5 hk hh
  · rw [inter_comm]; exact xx2p_1_5 hk hh
  · rw [inter_comm]; exact xx2p_2_5 hk hh
  · rw [inter_comm]; exact xx2p_3_5 hk hh
  · rw [inter_comm]; exact xx2p_4_5 hk hh
  · exact absurd rfl hij
  · exact xx2p_5_6 hk hh
  · exact xx2p_5_7 hk hh
  · rw [inter_comm]; exact xx2p_0_6 hk hh
  · rw [inter_comm]; exact xx2p_1_6 hk hh
  · rw [inter_comm]; exact xx2p_2_6 hk hh
  · rw [inter_comm]; exact xx2p_3_6 hk hh
  · rw [inter_comm]; exact xx2p_4_6 hk hh
  · rw [inter_comm]; exact xx2p_5_6 hk hh
  · exact absurd rfl hij
  · exact xx2p_6_7 hk hh
  · rw [inter_comm]; exact xx2p_0_7 hk hh
  · rw [inter_comm]; exact xx2p_1_7 hk hh
  · rw [inter_comm]; exact xx2p_2_7 hk hh
  · rw [inter_comm]; exact xx2p_3_7 hk hh
  · rw [inter_comm]; exact xx2p_4_7 hk hh
  · rw [inter_comm]; exact xx2p_5_7 hk hh
  · rw [inter_comm]; exact xx2p_6_7 hk hh
  · exact absurd rfl hij

/-- copies one period apart, upwards -/
theorem xx2_null1 (hk : 0 < k) (hh : 0 < h) (i j : Fin 8) :
    volume (convexHull ℝ (xx2V k h i) ∩ (!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V k h j))) = 0 := by
  fin_cases i <;> fin_cases j
  · exact (xx2q_0_0 hk hh).1
  · exact (xx2q_0_1 hk hh).1
  · exact (xx2q_0_2 hk hh).1
  · exact (xx2q_0_3 hk hh).1
  · exact (xx2q_0_4 hk hh).1
  · exact (xx2q_0_5 hk hh).1
  · exact (xx2q_0_6 hk hh).1
  · exact (xx2q_0_7 hk hh).1
  · exact (xx2q_1_0 hk hh).1
  · exact (xx2q_1_1 hk hh).1
  · exact (xx2q_1_2 hk hh).1
  · exact (xx2q_1_3 hk hh).1
  · exact (xx2q_1_4 hk hh).1
  · exact (xx2q_1_5 hk hh).1
  · exact (xx2q_1_6 hk hh).1
  · exact (xx2q_1_7 hk hh).1
  · exact (xx2q_2_0 hk hh).1
  · exact (xx2q_2_1 hk hh).1
  · exact (xx2q_2_2 hk hh).1
  · exact (xx2q_2_3 hk hh).1
  · exact (xx2q_2_4 hk hh).1
  · exact (xx2q_2_5 hk hh).1
  · exact (xx2q_2_6 hk hh).1
  · exact (xx2q_2_7 hk hh).1
  · exact (xx2q_3_0 hk hh).1
  · exact (xx2q_3_1 hk hh).1
  · exact (xx2q_3_2 hk hh).1
  · exact (xx2q_3_3 hk hh).1
  · exact (xx2q_3_4 hk hh).1
  · exact (xx2q_3_5 hk hh).1
  · exact (xx2q_3_6 hk hh).1
  · exact (xx2q_3_7 hk hh).1
  · exact (xx2q_4_0 hk hh).1
  · exact (xx2q_4_1 hk hh).1
  · exact (xx2q_4_2 hk hh).1
  · exact (xx2q_4_3 hk hh).1
  · exact (xx2q_4_4 hk hh).1
  · exact (xx2q_4_5 hk hh).1
  · exact (xx2q_4_6 hk hh).1
  · exact (xx2q_4_7 hk hh).1
  · exact (xx2q_5_0 hk hh).1
  · exact (xx2q_5_1 hk hh).1
  · exact (xx2q_5_2 hk hh).1
  · exact (xx2q_5_3 hk hh).1
  · exact (xx2q_5_4 hk hh).1
  · exact (xx2q_5_5 hk hh).1
  · exact (xx2q_5_6 hk hh).1
  · exact (xx2q_5_7 hk hh).1
  · exact (xx2q_6_0 hk hh).1
  · exact (xx2q_6_1 hk hh).1
  · exact (xx2q_6_2 hk hh).1
  · exact (xx2q_6_3 hk hh).1
  · exact (xx2q_6_4 hk hh).1
  · exact (xx2q_6_5 hk hh).1
  · exact (xx2q_6_6 hk hh).1
  · exact (xx2q_6_7 hk hh).1
  · exact (xx2q_7_0 hk hh).1
  · exact (xx2q_7_1 hk hh).1
  · exact (xx2q_7_2 hk hh).1
  · exact (xx2q_7_3 hk hh).1
  · exact (xx2q_7_4 hk hh).1
  · exact (xx2q_7_5 hk hh).1
  · exact (xx2q_7_6 hk hh).1
  · exact (xx2q_7_7 hk hh).1

/-- copies one period apart, downwards -/
theorem xx2_nullm1 (hk : 0 < k) (hh : 0 < h) (i j : Fin 8) :
    volume (convexHull ℝ (xx2V k h i) ∩ (-!₂[0, 0, 2 * (2 * k + h)] +ᵥ convexHull ℝ (xx2V k h j))) = 0 := by
  fin_cases i <;> fin_cases j
  · exact (xx2q_0_0 hk hh).2
  · exact (xx2q_1_0 hk hh).2
  · exact (xx2q_2_0 hk hh).2
  · exact (xx2q_3_0 hk hh).2
  · exact (xx2q_4_0 hk hh).2
  · exact (xx2q_5_0 hk hh).2
  · exact (xx2q_6_0 hk hh).2
  · exact (xx2q_7_0 hk hh).2
  · exact (xx2q_0_1 hk hh).2
  · exact (xx2q_1_1 hk hh).2
  · exact (xx2q_2_1 hk hh).2
  · exact (xx2q_3_1 hk hh).2
  · exact (xx2q_4_1 hk hh).2
  · exact (xx2q_5_1 hk hh).2
  · exact (xx2q_6_1 hk hh).2
  · exact (xx2q_7_1 hk hh).2
  · exact (xx2q_0_2 hk hh).2
  · exact (xx2q_1_2 hk hh).2
  · exact (xx2q_2_2 hk hh).2
  · exact (xx2q_3_2 hk hh).2
  · exact (xx2q_4_2 hk hh).2
  · exact (xx2q_5_2 hk hh).2
  · exact (xx2q_6_2 hk hh).2
  · exact (xx2q_7_2 hk hh).2
  · exact (xx2q_0_3 hk hh).2
  · exact (xx2q_1_3 hk hh).2
  · exact (xx2q_2_3 hk hh).2
  · exact (xx2q_3_3 hk hh).2
  · exact (xx2q_4_3 hk hh).2
  · exact (xx2q_5_3 hk hh).2
  · exact (xx2q_6_3 hk hh).2
  · exact (xx2q_7_3 hk hh).2
  · exact (xx2q_0_4 hk hh).2
  · exact (xx2q_1_4 hk hh).2
  · exact (xx2q_2_4 hk hh).2
  · exact (xx2q_3_4 hk hh).2
  · exact (xx2q_4_4 hk hh).2
  · exact (xx2q_5_4 hk hh).2
  · exact (xx2q_6_4 hk hh).2
  · exact (xx2q_7_4 hk hh).2
  · exact (xx2q_0_5 hk hh).2
  · exact (xx2q_1_5 hk hh).2
  · exact (xx2q_2_5 hk hh).2
  · exact (xx2q_3_5 hk hh).2
  · exact (xx2q_4_5 hk hh).2
  · exact (xx2q_5_5 hk hh).2
  · exact (xx2q_6_5 hk hh).2
  · exact (xx2q_7_5 hk hh).2
  · exact (xx2q_0_6 hk hh).2
  · exact (xx2q_1_6 hk hh).2
  · exact (xx2q_2_6 hk hh).2
  · exact (xx2q_3_6 hk hh).2
  · exact (xx2q_4_6 hk hh).2
  · exact (xx2q_5_6 hk hh).2
  · exact (xx2q_6_6 hk hh).2
  · exact (xx2q_7_6 hk hh).2
  · exact (xx2q_0_7 hk hh).2
  · exact (xx2q_1_7 hk hh).2
  · exact (xx2q_2_7 hk hh).2
  · exact (xx2q_3_7 hk hh).2
  · exact (xx2q_4_7 hk hh).2
  · exact (xx2q_5_7 hk hh).2
  · exact (xx2q_6_7 hk hh).2
  · exact (xx2q_7_7 hk hh).2

theorem xx2_slab {i : Fin 8} {N : Space} {c : ℝ} (hlo : ∀ v ∈ xx2V k h i, c - 1 / 2 ≤ inner ℝ N v)
    (hhi : ∀ v ∈ xx2V k h i, inner ℝ N v ≤ c + 1 / 2) : convexHull ℝ (xx2V k h i) ⊆ slab N c := fun z hz =>
  mem_slab.mpr (abs_le.mpr ⟨by linarith [hull_inner_ge hlo z hz], by linarith [hull_inner_le hhi z hz]⟩)

theorem xx2_zhi (hk : 0 < k) (hh : 0 < h) (i : Fin 8) : ∀ z ∈ convexHull ℝ (xx2V k h i), z 2 ≤ 3 * k + h := by
  intro z hz
  have := hull_inner_le (N := !₂[0, 0, 1]) (c := 3 * k + h)
    (fun v hv => by rw [inner3]; norm_num; exact (xx2_vtx hk hh i v hv).2.2.2.2.2) z hz
  rw [inner3] at this; norm_num at this; exact this

theorem xx2_zlo (hk : 0 < k) (hh : 0 < h) (i : Fin 8) : ∀ z ∈ convexHull ℝ (xx2V k h i), -(3 * k + h) ≤ z 2 := by
  intro z hz
  have := hull_inner_ge (N := !₂[0, 0, 1]) (c := -(3 * k + h))
    (fun v hv => by rw [inner3]; norm_num; linarith [(xx2_vtx hk hh i v hv).2.2.2.2.1]) z hz
  rw [inner3] at this; norm_num at this; linarith

/-- **the piece contains four tetrahedra (a cone from `B`) of total volume `(2k+h)/4`** -/
theorem xx2_volume (hk : 0 < k) (hh : 0 < h) :
    ENNReal.ofReal ((2 * k + h) / 4) ≤ volume (goldberg6XX2 k h) := by
  set p0 : Space := !₂[0, 0, 0]
  set p1 : Space := !₂[1, 0, -k]
  set p2 : Space := !₂[0, 1, k]
  set p3 : Space := !₂[0, 0, h + k]
  set p4 : Space := !₂[1, 0, k]
  set p5 : Space := !₂[1 / 2, 1 / 2, h / 2 + k]
  set T0 := convexHull ℝ ({p0, p1, p2, p5} : Set Space)
  set T1 := convexHull ℝ ({p0, p1, p5, p4} : Set Space)
  set T2 := convexHull ℝ ({p0, p3, p4, p5} : Set Space)
  set T3 := convexHull ℝ ({p0, p3, p5, p2} : Set Space)
  have hsub : T0 ∪ T1 ∪ T2 ∪ T3 ⊆ goldberg6XX2 k h := by
    rw [goldberg6XX2]
    refine union_subset (union_subset (union_subset ?_ ?_) ?_) ?_ <;> apply convexHull_mono <;>
      intro x hx <;> simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢ <;>
      rcases hx with rfl | rfl | rfl | rfl <;> simp [p0, p1, p2, p3, p4, p5]
  have m : ∀ (S : Set Space), S.Finite → NullMeasurableSet (convexHull ℝ S) volume :=
    fun S hS => (hS.isCompact_convexHull (𝕜 := ℝ)).isClosed.measurableSet.nullMeasurableSet
  have hkh := mul_pos hk hh
  have n01 : volume (T0 ∩ T1) = 0 :=
    hull_null_le (N := !₂[k / 2, -h / 2 - 3 * k / 2, 1 / 2]) (c := 0) (ne_zero_of_two (by norm_num))
      (by intro v hv; simp only [mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [p0, p1, p2, p5] <;> nlinarith)
      (by intro v hv; simp only [mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [p0, p1, p4, p5] <;> nlinarith)
  have n02 : volume (T0 ∩ T2) = 0 :=
    hull_null_le (N := !₂[k / 2, -h / 2 - 3 * k / 2, 1 / 2]) (c := 0) (ne_zero_of_two (by norm_num))
      (by intro v hv; simp only [mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [p0, p1, p2, p5] <;> nlinarith)
      (by intro v hv; simp only [mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [p0, p3, p4, p5] <;> nlinarith)
  have n03 : volume (T0 ∩ T3) = 0 :=
    hull_null_le (N := !₂[-h / 2 - k / 2, -k / 2, 1 / 2]) (c := 0) (ne_zero_of_two (by norm_num))
      (by intro v hv; simp only [mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [p0, p1, p2, p5] <;> nlinarith)
      (by intro v hv; simp only [mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [p0, p2, p3, p5] <;> nlinarith)
  have n12 : volume (T1 ∩ T2) = 0 :=
    hull_null_le (N := !₂[-k / 2, -h / 2 - k / 2, 1 / 2]) (c := 0) (ne_zero_of_two (by norm_num))
      (by intro v hv; simp only [mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [p0, p1, p4, p5] <;> nlinarith)
      (by intro v hv; simp only [mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [p0, p3, p4, p5] <;> nlinarith)
  have n13 : volume (T1 ∩ T3) = 0 :=
    hull_null_le (N := !₂[-1, 1, 0]) (c := 0) (ne_zero_of_zero (by norm_num))
      (by intro v hv; simp only [mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [p0, p1, p4, p5] <;> nlinarith)
      (by intro v hv; simp only [mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [p0, p2, p3, p5] <;> nlinarith)
  have n23 : volume (T2 ∩ T3) = 0 :=
    hull_null_le (N := !₂[-1, 1, 0]) (c := 0) (ne_zero_of_zero (by norm_num))
      (by intro v hv; simp only [mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [p0, p3, p4, p5] <;> nlinarith)
      (by intro v hv; simp only [mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [p0, p2, p3, p5] <;> nlinarith)
  have u1 : volume (T0 ∪ T1) = volume T0 + volume T1 := measure_union₀ (m _ (by simp)) n01
  have u2 : volume (T0 ∪ T1 ∪ T2) = volume (T0 ∪ T1) + volume T2 :=
    measure_union₀ (m _ (by simp)) (by
      show volume ((T0 ∪ T1) ∩ T2) = 0
      rw [union_inter_distrib_right]; exact measure_union_null n02 n12)
  have u3 : volume (T0 ∪ T1 ∪ T2 ∪ T3) = volume (T0 ∪ T1 ∪ T2) + volume T3 :=
    measure_union₀ (m _ (by simp)) (by
      show volume ((T0 ∪ T1 ∪ T2) ∩ T3) = 0
      rw [union_inter_distrib_right, union_inter_distrib_right]
      exact measure_union_null (measure_union_null n03 n13) n23)
  have v0 := volume_tet_ge p0 p1 p2 p5
  have v1 := volume_tet_ge p0 p1 p5 p4
  have v2 := volume_tet_ge p0 p3 p4 p5
  have v3 := volume_tet_ge p0 p3 p5 p2
  have r0 : rdet (p1 - p0) (p2 - p1) (p5 - p2) = (h + 2 * k) / 2 := by
    simp [rdet, p0, p1, p2, p5] <;> ring
  have r1 : rdet (p1 - p0) (p5 - p1) (p4 - p5) = k := by
    simp [rdet, p0, p1, p4, p5] <;> ring
  have r2 : rdet (p3 - p0) (p4 - p3) (p5 - p4) = (h + k) / 2 := by
    simp [rdet, p0, p3, p4, p5] <;> ring
  have r3 : rdet (p3 - p0) (p5 - p3) (p2 - p5) = (h + k) / 2 := by
    simp [rdet, p0, p2, p3, p5] <;> ring
  rw [r0, abs_of_pos (by linarith)] at v0
  rw [r1, abs_of_pos hk] at v1
  rw [r2, abs_of_pos (by linarith)] at v2
  rw [r3, abs_of_pos (by linarith)] at v3
  refine le_trans ?_ (measure_mono hsub)
  rw [u3, u2, u1]
  have e : (2 * k + h) / 4 = (h + 2 * k) / 2 / 6 + k / 6 + (h + k) / 2 / 6 + (h + k) / 2 / 6 := by ring
  rw [e, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  gcongr

/-- the period lattice `(1,0,0)`, `(0,1,0)`, `(0,0,2(2k+h))` -/
noncomputable def xx2b (k h : ℝ) : Fin 3 → Space := ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 2 * (2 * k + h)]]

/-- the tiling of 6-XX-2: eight proper motions per cell of the lattice `(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 2(2k + h))` -/
theorem xx2_isTiling (hk : 0 < k) (hh : 0 < h) : IsTiling (goldberg6XX2 k h)
    (fun p : Fin 8 × (Fin 3 → ℤ) => (xx2g k h p.1).trans (AffineIsometryEquiv.constVAdd ℝ Space (latR (xx2b k h) p.2))) := by
  have hm : 0 < 2 * k + h := by linarith
  have hdet : rdet (xx2b k h 0) (xx2b k h 1) (xx2b k h 2) = 2 * (2 * k + h) := by simp [xx2b, rdet]
  refine tiling_of_cells (b := xx2b k h) (by rw [hdet]; positivity)
    (by rw [goldberg6XX2]; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ))
    (by rw [goldberg6XX2]; exact convex_convexHull ℝ _) (xx2g k h) ?_ ?_
  · intro i j x hne
    rw [xx2_img, xx2_img]
    have hlat : ∀ N : Space, inner ℝ N (latR (xx2b k h) x) =
        x 0 * N 0 + x 1 * N 1 + x 2 * (2 * (2 * k + h) * N 2) := by
      intro N; rw [inner_latR]; simp [xx2b, inner3] <;> ring_nf <;> simp
    by_cases h0 : x 0 = 0
    · by_cases h1 : x 1 = 0
      · have hl : latR (xx2b k h) x = ((x 2 : ℤ) : ℝ) • !₂[0, 0, 2 * (2 * k + h)] := by
          simp [latR, Fin.sum_univ_three, h0, h1, xx2b]
        rw [hl]
        rcases (show x 2 ≤ -2 ∨ x 2 = -1 ∨ x 2 = 0 ∨ x 2 = 1 ∨ 2 ≤ x 2 by omega) with hn | hn | hn | hn | hn
        · have hn' : ((x 2 : ℤ) : ℝ) ≤ -2 := by exact_mod_cast hn
          rw [inter_comm]
          apply null_of_sides (N := !₂[0, 0, 1]) (ne_zero_of_two (by norm_num)) (c := -(3 * k + h))
          · intro z hz
            obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hz
            have := xx2_zhi hk hh j w hw
            simp only [vadd_eq_add, inner3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; norm_num
            nlinarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : ((x 2 : ℤ) : ℝ) + 2 ≤ 0) hm.le]
          · intro z hz
            have := xx2_zlo hk hh i z hz
            rw [inner3]; norm_num; linarith
        · rw [hn, Int.cast_neg, Int.cast_one, neg_one_smul]; exact xx2_nullm1 hk hh i j
        · have hx : x = 0 := by funext r; fin_cases r <;> simp [h0, h1, hn]
          have hij : i ≠ j := fun e => hne ⟨e, hx⟩
          rw [hn, Int.cast_zero, zero_smul, zero_vadd]; exact xx2_null0 hk hh i j hij
        · rw [hn, Int.cast_one, one_smul]; exact xx2_null1 hk hh i j
        · have hn' : (2 : ℝ) ≤ ((x 2 : ℤ) : ℝ) := by exact_mod_cast hn
          apply null_of_sides (N := !₂[0, 0, 1]) (ne_zero_of_two (by norm_num)) (c := 3 * k + h)
          · intro z hz
            have := xx2_zhi hk hh i z hz
            rw [inner3]; norm_num; exact this
          · intro z hz
            obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hz
            have := xx2_zlo hk hh j w hw
            simp only [vadd_eq_add, inner3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; norm_num
            nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ ((x 2 : ℤ) : ℝ) - 2) hm.le]
      · apply gap_null (N := !₂[0, 1, 0]) (c := 1 / 2) (ne_zero_of_one (by norm_num))
        · apply xx2_slab <;> intro v hv <;> rw [inner3] <;> norm_num <;> linarith [xx2_vtx hk hh i v hv]
        · apply xx2_slab <;> intro v hv <;> rw [inner3] <;> norm_num <;> linarith [xx2_vtx hk hh j v hv]
        · rw [hlat]; norm_num; exact int_abs_ge_one h1
    · apply gap_null (N := !₂[1, 0, 0]) (c := 1 / 2) (ne_zero_of_zero (by norm_num))
      · apply xx2_slab <;> intro v hv <;> rw [inner3] <;> norm_num <;> linarith [xx2_vtx hk hh i v hv]
      · apply xx2_slab <;> intro v hv <;> rw [inner3] <;> norm_num <;> linarith [xx2_vtx hk hh j v hv]
      · rw [hlat]; norm_num; exact int_abs_ge_one h0
  · rw [hdet, abs_of_pos (by positivity), Fin.sum_univ_eight]
    simp only [volume_isometry_image]
    have hv := xx2_volume hk hh
    calc ENNReal.ofReal (2 * (2 * k + h)) = 8 * ENNReal.ofReal ((2 * k + h) / 4) := by
          rw [show 2 * (2 * k + h) = 8 * ((2 * k + h) / 4) by ring, ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_ofNat]
      _ ≤ 8 * volume (goldberg6XX2 k h) := by gcongr
      _ = _ := by ring

/-- **every member of Goldberg's 6-XX-2 fills space** (`k, h > 0`; proper motions only, eight per cell) -/
theorem goldberg6XX2_fillsSpace (hk : 0 < k) (hh : 0 < h) : FillsSpace (goldberg6XX2 k h) :=
  ⟨_, _, xx2_isTiling hk hh⟩

end GoldbergRevisited

#print axioms GoldbergRevisited.goldberg6XX2_fillsSpace
