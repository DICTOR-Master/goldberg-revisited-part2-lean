module

public import GoldbergRevisited.HexaHouse

@[expose] public section

/-!
# Goldberg's 6-XX-1 (doubly truncated isosceles right triangle prism): every member fills space

M. Goldberg, On the space-filling hexahedra, Geom. Dedicata 6 (1977), table p. 103: "6-XX-1, doubly truncated
isosceles right triangle prism, 11 edges, 1/4 of square prism". The text gives no construction; the piece is rebuilt
from the drawing and the caption. In the square prism `[0,1] × [0,1] × [0,H]` the piece has the corners
`A = (0,0,H)`, `L = (1,0,H)`, `R = (0,1,H)` (half of the top square), the right-angle edge `A A'` with
`A' = (0,0,H-a)`, the outer edges `L L'`, `R R'` with `L' = (1,0,a)`, `R' = (0,1,a)` (equal outer edges `H - a`), and
the ridge point `D = (1/2,1/2,H/2)`, the centre of the prism. Four copies fill the prism: the piece and its images
under the rotoreflection `σ : (x,y,z) ↦ (1-y, x, H-z)` about the centre. Range `H > 0`, `H/2 ≤ a ≤ H`; for
`H/2 < a < H` the piece has 7 corners and 11 edges (the drawn 6-XX-1), and `a = H` is the double triangular pyramid
of 6-XX-0.

Proof: `HexData.fillsSpace` with the square prism as a (degenerate) hexagonal cell; the copies lie in the prism,
pairs are separated by planes, and the piece contains four tetrahedra (a cone from `A'`) of total volume `H/4`.
-/

namespace GoldbergRevisited

open Set MeasureTheory

/-- Goldberg's 6-XX-1, rebuilt from the drawing (1977 p. 103) -/
def goldberg6XX1 (a H : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, H], !₂[1, 0, H], !₂[0, 1, H], !₂[0, 0, H - a], !₂[1, 0, a], !₂[0, 1, a],
    !₂[1 / 2, 1 / 2, H / 2]}

variable {a H : ℝ}

/-- the square prism as a hexagonal cell (the second and third side slabs coincide) -/
noncomputable def xx1H (hH : 0 < H) : HexData where
  b := ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, H]]
  N := ![!₂[0, 1, 0], !₂[1, 0, 0], !₂[1, 0, 0], !₂[0, 0, 1 / H]]
  c := ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
  a := 0
  u := 1
  β := 0
  ha := le_refl 0
  hu0 := zero_le_one
  hu1 := le_refl 1
  v0 := by refine ⟨?_, ?_, ?_⟩ <;> rw [inner3] <;> simp
  v1 := by refine ⟨?_, ?_, ?_⟩ <;> rw [inner3] <;> simp
  v2 := by refine ⟨?_, ?_, ?_⟩ <;> rw [inner3] <;> simp
  v3 := by refine ⟨?_, ?_, ?_⟩ <;> rw [inner3] <;> simp; field_simp

/-- the rotoreflection `(x,y,z) ↦ (1-y, x, H-z)` and its powers -/
def rf1 : Fin 3 → Fin 3 → ℝ := ![![0, -1, 0], ![1, 0, 0], ![0, 0, -1]]
def rf2 : Fin 3 → Fin 3 → ℝ := ![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]]
def rf3 : Fin 3 → Fin 3 → ℝ := ![![0, 1, 0], ![-1, 0, 0], ![0, 0, -1]]
theorem rf1_ortho : OrthoR rf1 := by simp only [OrthoR, rf1]; norm_num
theorem rf2_ortho : OrthoR rf2 := by simp only [OrthoR, rf2]; norm_num
theorem rf3_ortho : OrthoR rf3 := by simp only [OrthoR, rf3]; norm_num

/-- the four copies -/
noncomputable def xx1g (H : ℝ) : Fin 4 → Space ≃ᵃⁱ[ℝ] Space :=
  ![AffineIsometryEquiv.refl ℝ Space, isoR rf1 rf1_ortho !₂[1, 0, H], isoR rf2 rf2_ortho !₂[1, 1, 0],
    isoR rf3 rf3_ortho !₂[0, 1, H]]

/-- the images of the corners, copy by copy -/
def xx1Img (a H : ℝ) : Fin 4 → Set Space := ![
  {!₂[0, 0, H], !₂[1, 0, H], !₂[0, 1, H], !₂[0, 0, H - a], !₂[1, 0, a], !₂[0, 1, a], !₂[1 / 2, 1 / 2, H / 2]},
  {!₂[1, 0, 0], !₂[1, 1, 0], !₂[0, 0, 0], !₂[1, 0, a], !₂[1, 1, H - a], !₂[0, 0, H - a], !₂[1 / 2, 1 / 2, H / 2]},
  {!₂[1, 1, H], !₂[0, 1, H], !₂[1, 0, H], !₂[1, 1, H - a], !₂[0, 1, a], !₂[1, 0, a], !₂[1 / 2, 1 / 2, H / 2]},
  {!₂[0, 1, 0], !₂[0, 0, 0], !₂[1, 1, 0], !₂[0, 1, a], !₂[0, 0, H - a], !₂[1, 1, H - a], !₂[1 / 2, 1 / 2, H / 2]}]

theorem xx1_img (k : Fin 4) : xx1g H k '' goldberg6XX1 a H = convexHull ℝ (xx1Img a H k) := by
  rw [goldberg6XX1, image_hull]
  congr 1
  fin_cases k <;> simp only [xx1g, xx1Img, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    AffineIsometryEquiv.coe_refl, image_id, image_insert_eq, image_singleton] <;>
    (repeat' first | apply insert_eq_of | apply singleton_eq_of) <;>
    (try (ext i; fin_cases i <;> simp [isoR_coord, rf1, rf2, rf3] <;> ring))

/-- **every copy lies in the square prism** -/
theorem xx1_box (hH : 0 < H) (h1 : H ≤ 2 * a) (h2 : a ≤ H) (k : Fin 4) :
    convexHull ℝ (xx1Img a H k) ⊆ (xx1H hH).box := by
  apply convexHull_min _ (HexData.convex_box _)
  intro v hv
  simp only [HexData.box, mem_iInter]
  intro i
  rw [mem_slab, abs_le]
  have hH' : H ≠ 0 := hH.ne'
  fin_cases k <;>
    simp only [xx1Img, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mem_insert_iff,
      mem_singleton_iff] at hv <;>
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;> refine ⟨?_, ?_⟩ <;>
    simp only [xx1H, inner3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> norm_num <;>
    (try field_simp) <;> (try nlinarith)

/-- two hulls on the two sides of a plane meet in a null set -/
theorem hull_null_le {N : Space} (hN : N ≠ 0) {c : ℝ} {X Y : Set Space} (hX : ∀ v ∈ X, inner ℝ N v ≤ c)
    (hY : ∀ v ∈ Y, c ≤ inner ℝ N v) : volume (convexHull ℝ X ∩ convexHull ℝ Y) = 0 :=
  null_of_sides hN (hull_inner_le hX) (hull_inner_ge hY)

theorem hull_null_ge {N : Space} (hN : N ≠ 0) {c : ℝ} {X Y : Set Space} (hX : ∀ v ∈ X, c ≤ inner ℝ N v)
    (hY : ∀ v ∈ Y, inner ℝ N v ≤ c) : volume (convexHull ℝ X ∩ convexHull ℝ Y) = 0 := by
  rw [inter_comm]; exact hull_null_le hN hY hX

theorem ne_zero_of_two {N : Space} (h : N 2 ≠ 0) : N ≠ 0 := by
  intro h0; apply h; rw [h0]; rfl

theorem ne_zero_of_zero {N : Space} (h : N 0 ≠ 0) : N ≠ 0 := by
  intro h0; apply h; rw [h0]; rfl

/-- the six pairs of copies, each separated by a plane -/
theorem xx1_null (h1 : H ≤ 2 * a) (h2 : a ≤ H) (k k' : Fin 4) (hkk : k ≠ k') :
    volume (convexHull ℝ (xx1Img a H k) ∩ convexHull ℝ (xx1Img a H k')) = 0 := by
  have ha : 0 ≤ a := by linarith
  have n01 : volume (convexHull ℝ (xx1Img a H 0) ∩ convexHull ℝ (xx1Img a H 1)) = 0 :=
    hull_null_ge (N := !₂[H - 2 * a, 0, 1]) (c := H - a) (ne_zero_of_two (by simp))
      (by intro v hv; simp only [xx1Img, Matrix.cons_val_zero, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp <;> nlinarith)
      (by intro v hv; simp only [xx1Img, Matrix.cons_val_one, Matrix.head_cons, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp <;> nlinarith)
  have n02 : volume (convexHull ℝ (xx1Img a H 0) ∩ convexHull ℝ (xx1Img a H 2)) = 0 :=
    hull_null_le (N := !₂[1, 1, 0]) (c := 1) (ne_zero_of_zero (by simp))
      (by intro v hv; simp only [xx1Img, Matrix.cons_val_zero, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp <;> norm_num)
      (by intro v hv; simp only [xx1Img, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mem_insert_iff,
            mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp <;> norm_num)
  have n03 : volume (convexHull ℝ (xx1Img a H 0) ∩ convexHull ℝ (xx1Img a H 3)) = 0 :=
    hull_null_ge (N := !₂[0, H - 2 * a, 1]) (c := H - a) (ne_zero_of_two (by simp))
      (by intro v hv; simp only [xx1Img, Matrix.cons_val_zero, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp <;> nlinarith)
      (by intro v hv; simp only [xx1Img, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, mem_insert_iff,
            mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp <;> nlinarith)
  have n12 : volume (convexHull ℝ (xx1Img a H 1) ∩ convexHull ℝ (xx1Img a H 2)) = 0 :=
    hull_null_le (N := !₂[0, 2 * a - H, 1]) (c := a) (ne_zero_of_two (by simp))
      (by intro v hv; simp only [xx1Img, Matrix.cons_val_one, Matrix.head_cons, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp <;> nlinarith)
      (by intro v hv; simp only [xx1Img, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mem_insert_iff,
            mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp <;> nlinarith)
  have n13 : volume (convexHull ℝ (xx1Img a H 1) ∩ convexHull ℝ (xx1Img a H 3)) = 0 :=
    hull_null_le (N := !₂[-1, 1, 0]) (c := 0) (ne_zero_of_zero (by simp))
      (by intro v hv; simp only [xx1Img, Matrix.cons_val_one, Matrix.head_cons, mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp <;> norm_num)
      (by intro v hv; simp only [xx1Img, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, mem_insert_iff,
            mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp <;> norm_num)
  have n23 : volume (convexHull ℝ (xx1Img a H 2) ∩ convexHull ℝ (xx1Img a H 3)) = 0 :=
    hull_null_ge (N := !₂[2 * a - H, 0, 1]) (c := a) (ne_zero_of_two (by simp))
      (by intro v hv; simp only [xx1Img, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mem_insert_iff,
            mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp <;> nlinarith)
      (by intro v hv; simp only [xx1Img, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, mem_insert_iff,
            mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp <;> nlinarith)
  fin_cases k <;> fin_cases k' <;>
    first
    | exact absurd rfl hkk
    | exact n01 | exact n02 | exact n03 | exact n12 | exact n13 | exact n23
    | (rw [inter_comm]; exact n01) | (rw [inter_comm]; exact n02) | (rw [inter_comm]; exact n03)
    | (rw [inter_comm]; exact n12) | (rw [inter_comm]; exact n13) | (rw [inter_comm]; exact n23)

/-- **the piece contains four tetrahedra (a cone from `A'`) of total volume `H/4`** -/
theorem xx1_volume (hH : 0 < H) (h1 : H ≤ 2 * a) (h2 : a ≤ H) :
    ENNReal.ofReal (H / 4) ≤ volume (goldberg6XX1 a H) := by
  have ha : 0 < a := by linarith
  set p0 : Space := !₂[0, 0, H]
  set p1 : Space := !₂[1, 0, H]
  set p2 : Space := !₂[0, 1, H]
  set p3 : Space := !₂[0, 0, H - a]
  set p4 : Space := !₂[1, 0, a]
  set p5 : Space := !₂[0, 1, a]
  set p6 : Space := !₂[1 / 2, 1 / 2, H / 2]
  set T0 := convexHull ℝ ({p3, p0, p1, p2} : Set Space)
  set T1 := convexHull ℝ ({p3, p1, p2, p5} : Set Space)
  set T2 := convexHull ℝ ({p3, p1, p5, p6} : Set Space)
  set T3 := convexHull ℝ ({p3, p1, p6, p4} : Set Space)
  have hsub : T0 ∪ T1 ∪ T2 ∪ T3 ⊆ goldberg6XX1 a H := by
    rw [goldberg6XX1]
    refine union_subset (union_subset (union_subset ?_ ?_) ?_) ?_ <;> apply convexHull_mono <;>
      intro x hx <;> simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢ <;>
      rcases hx with rfl | rfl | rfl | rfl <;> simp [p0, p1, p2, p3, p4, p5, p6]
  have m : ∀ (S : Set Space), S.Finite → NullMeasurableSet (convexHull ℝ S) volume :=
    fun S hS => (hS.isCompact_convexHull (𝕜 := ℝ)).isClosed.measurableSet.nullMeasurableSet
  have n01 : volume (T0 ∩ T1) = 0 :=
    hull_null_ge (N := !₂[-a, -a, 1]) (c := H - a) (ne_zero_of_two (by simp))
      (by intro v hv; simp only [mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [p0, p1, p2, p3] <;> nlinarith)
      (by intro v hv; simp only [mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [p1, p2, p3, p5] <;> nlinarith)
  have n02 : volume (T0 ∩ T2) = 0 :=
    hull_null_ge (N := !₂[-a, -a, 1]) (c := H - a) (ne_zero_of_two (by simp))
      (by intro v hv; simp only [mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [p0, p1, p2, p3] <;> nlinarith)
      (by intro v hv; simp only [mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [p1, p3, p5, p6] <;> nlinarith)
  have n03 : volume (T0 ∩ T3) = 0 :=
    hull_null_ge (N := !₂[-a, -a, 1]) (c := H - a) (ne_zero_of_two (by simp))
      (by intro v hv; simp only [mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [p0, p1, p2, p3] <;> nlinarith)
      (by intro v hv; simp only [mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [p1, p3, p4, p6] <;> nlinarith)
  have n12 : volume (T1 ∩ T2) = 0 :=
    hull_null_ge (N := !₂[-a, H - 2 * a, 1]) (c := H - a) (ne_zero_of_two (by simp))
      (by intro v hv; simp only [mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [p1, p2, p3, p5] <;> nlinarith)
      (by intro v hv; simp only [mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [p1, p3, p5, p6] <;> nlinarith)
  have n13 : volume (T1 ∩ T3) = 0 :=
    hull_null_ge (N := !₂[-a, H - 2 * a, 1]) (c := H - a) (ne_zero_of_two (by simp))
      (by intro v hv; simp only [mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [p1, p2, p3, p5] <;> nlinarith)
      (by intro v hv; simp only [mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [p1, p3, p4, p6] <;> nlinarith)
  have n23 : volume (T2 ∩ T3) = 0 :=
    hull_null_ge (N := !₂[-a, H - a, 1]) (c := H - a) (ne_zero_of_two (by simp))
      (by intro v hv; simp only [mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [p1, p3, p5, p6] <;> nlinarith)
      (by intro v hv; simp only [mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> rw [inner3] <;> simp [p1, p3, p4, p6] <;> nlinarith)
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
  have v0 := volume_tet_ge p3 p0 p1 p2
  have v1 := volume_tet_ge p3 p1 p2 p5
  have v2 := volume_tet_ge p3 p1 p5 p6
  have v3 := volume_tet_ge p3 p1 p6 p4
  have r0 : rdet (p0 - p3) (p1 - p0) (p2 - p1) = a := by
    simp [rdet, p0, p1, p2, p3] <;> ring
  have r1 : rdet (p1 - p3) (p2 - p1) (p5 - p2) = a - H := by
    simp [rdet, p1, p2, p3, p5] <;> ring
  have r2 : rdet (p1 - p3) (p5 - p1) (p6 - p5) = -a / 2 := by
    simp [rdet, p1, p3, p5, p6] <;> ring
  have r3 : rdet (p1 - p3) (p6 - p1) (p4 - p6) = (a - H) / 2 := by
    simp [rdet, p1, p3, p4, p6] <;> ring
  rw [r0, abs_of_pos ha] at v0
  rw [r1, abs_of_nonpos (by linarith)] at v1
  rw [r2, abs_of_nonpos (by linarith)] at v2
  rw [r3, abs_of_nonpos (by linarith)] at v3
  refine le_trans ?_ (measure_mono hsub)
  rw [u3, u2, u1]
  have e : H / 4 = a / 6 + -(a - H) / 6 + -(-a / 2) / 6 + -((a - H) / 2) / 6 := by ring
  rw [e, ENNReal.ofReal_add (by linarith) (by linarith), ENNReal.ofReal_add (by linarith) (by linarith),
    ENNReal.ofReal_add (by linarith) (by linarith)]
  gcongr

/-- **every member of Goldberg's 6-XX-1 fills space** (`H > 0`, `H/2 ≤ a ≤ H`; `a = H` is 6-XX-0) -/
theorem goldberg6XX1_fillsSpace (hH : 0 < H) (h1 : H ≤ 2 * a) (h2 : a ≤ H) :
    FillsSpace (goldberg6XX1 a H) := by
  have hdet : rdet ((xx1H hH).b 0) ((xx1H hH).b 1) ((xx1H hH).b 2) = H := by simp [xx1H, rdet]
  refine (xx1H hH).fillsSpace (m := 4) (by rw [hdet]; exact hH.ne')
    (by rw [goldberg6XX1]; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)) (by rw [goldberg6XX1]; exact convex_convexHull ℝ _)
    (xx1g H) ?_ ?_ ?_
  · intro k; rw [xx1_img]; exact xx1_box hH h1 h2 k
  · intro k k' hkk; rw [xx1_img, xx1_img]; exact xx1_null h1 h2 k k' hkk
  · rw [hdet, abs_of_pos hH, Fin.sum_univ_four]
    simp only [volume_isometry_image]
    have hv := xx1_volume hH h1 h2
    have q : (0 : ℝ) ≤ H / 4 := by linarith
    have e : ENNReal.ofReal H = ENNReal.ofReal (H / 4) + ENNReal.ofReal (H / 4) + ENNReal.ofReal (H / 4) +
        ENNReal.ofReal (H / 4) := by
      rw [← ENNReal.ofReal_add q q, ← ENNReal.ofReal_add (by linarith) q, ← ENNReal.ofReal_add (by linarith) q]
      congr 1; ring
    rw [e]
    gcongr

end GoldbergRevisited
