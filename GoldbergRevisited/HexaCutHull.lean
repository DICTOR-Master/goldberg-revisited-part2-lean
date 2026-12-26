module

public import GoldbergRevisited.HexaCutScope
public import GoldbergRevisited.HexaVII
public import GoldbergRevisited.HexaXIII

@[expose] public section

/-!
# The cut pieces as Goldberg's hulls, and the two boundary positions

Continues `HexaCutScope`. At `a = -1/2` the cut piece is the convex hull of the eight corners of Goldberg's 6-VII in the
edge basis (`cutPiece_half_hull`), so in the rhombohedron with edge vectors `(r, s, s)`, `(s, r, s)`, `(s, s, r)` it is
Goldberg's 6-VII (`rhombPiece_half_eq`), and 6-XIII is the mirror image (`y ↔ z`) of the member `r, s = -1, 1`
(`goldberg6XIII_eq_rhomb`). Hence 6-VII and 6-XIII have exactly six faces (`goldberg6VII_six`, `goldberg6XIII_six`).
For `a > 0` the cut piece is the hull of the seven corners of 6-VIII (`cutPiece_pos_hull`), so the part is Goldberg's
6-VIII (`rhombPiece_pos_eq`), and 6-XIV with `-1 < a < 0` is the mirror image of the member `r, s = -1, 1` at
`b = -a/(1+a) > 0` (`goldberg6XIV_eq_rhomb`): both have exactly six faces (`goldberg6VIII_six`, `goldberg6XIV_six`).
At the two boundary positions `a = 0` and `a = -1` (the half-plane through a corner of a small triangle) the part
also has exactly six faces (`cutPiece_zero`, `cutPiece_neg_one`).

Proof of the hull equalities: the piece is the union of tetrahedra with apex `0` (cone over the faces not through
`0`: five at `a = -1/2`, four for `a > 0`); a point of the piece lies in one of them, found by sign tests (the same
for every `a > 0`), with explicit cone coordinates.
-/

namespace GoldbergRevisited

open Set

/-! ## The boundary positions `a = 0` and `a = -1` -/

/-- the six planes at `a = 0`: `x = 0`, `z = 0`, `y = 1`, `x + y + z = 3/2`, the two half-planes -/
noncomputable def nZ : Fin 6 → Fin 3 → ℝ :=
  ![![-1, 0, 0], ![0, 0, -1], ![0, 1, 0], ![1, 1, 1], ![1, -2, 1], ![-1, -1, 2]]

noncomputable def eZ : Fin 6 → ℝ := ![0, 0, 1, 3 / 2, 0, 0]

noncomputable def qZ : Fin 6 → Space :=
  ![!₂[0, 2 / 3, 1 / 6], !₂[3 / 8, 5 / 8, 0], !₂[1 / 6, 1, 1 / 6], !₂[1 / 2, 3 / 4, 1 / 4], !₂[1 / 2, 1 / 3, 1 / 6],
    !₂[1 / 6, 1 / 2, 1 / 3]]

theorem cutPiece_eq_Z : cutPiece 0 = {p | ∀ j, dot3 (nZ j) p ≤ eZ j} := by
  ext p
  simp only [cutPiece, mem_ofPred_eq]
  constructor
  · rintro ⟨hx0, hy0, hz0, hx1, hy1, hz1, hs, hd, hc⟩ j
    fin_cases j <;> simp [dot3, nZ, eZ] <;> linarith
  · intro h
    have g0 := h 0; have g1 := h 1; have g2 := h 2; have g3 := h 3; have g4 := h 4; have g5 := h 5
    simp [dot3, nZ, eZ] at g0 g1 g2 g3 g4 g5
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith⟩

/-- **at `a = 0` (the half-plane through a corner of the small triangles) the part has exactly six faces** -/
theorem cutPiece_zero : IsInter 6 (cutPiece 0) ∧ ¬ IsInter 5 (cutPiece 0) := by
  rw [cutPiece_eq_Z]
  refine ⟨⟨_, _, rfl⟩, not_isInter_of_witness (by norm_num) nZ eZ qZ ?_ ?_ ?_⟩
  · intro j
    fin_cases j <;> norm_num [sq3, nZ]
  · intro j
    fin_cases j <;> norm_num [dot3, nZ, eZ, qZ]
  · intro j l hl
    fin_cases j <;> fin_cases l <;>
      first
      | exact absurd rfl hl
      | norm_num [dot3, nZ, eZ, qZ]

/-- the six planes at `a = -1`: `y = 0`, `z = 0`, `x = 1`, `x + y + z = 3/2`, the two half-planes -/
noncomputable def nW : Fin 6 → Fin 3 → ℝ :=
  ![![0, -1, 0], ![0, 0, -1], ![1, 0, 0], ![1, 1, 1], ![-1, -1, 2], ![-2, 1, 1]]

noncomputable def eW : Fin 6 → ℝ := ![0, 0, 1, 3 / 2, 0, 0]

noncomputable def qW : Fin 6 → Space :=
  ![!₂[2 / 3, 0, 1 / 6], !₂[5 / 8, 3 / 8, 0], !₂[1, 1 / 6, 1 / 6], !₂[3 / 4, 1 / 2, 1 / 4], !₂[1 / 2, 1 / 6, 1 / 3],
    !₂[1 / 3, 1 / 2, 1 / 6]]

theorem cutPiece_eq_W : cutPiece (-1) = {p | ∀ j, dot3 (nW j) p ≤ eW j} := by
  ext p
  simp only [cutPiece, mem_ofPred_eq]
  constructor
  · rintro ⟨hx0, hy0, hz0, hx1, hy1, hz1, hs, hd, hc⟩ j
    fin_cases j <;> simp [dot3, nW, eW] <;> linarith
  · intro h
    have g0 := h 0; have g1 := h 1; have g2 := h 2; have g3 := h 3; have g4 := h 4; have g5 := h 5
    simp [dot3, nW, eW] at g0 g1 g2 g3 g4 g5
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith⟩

/-- **at `a = -1` (the other end of the range) the part has exactly six faces** -/
theorem cutPiece_neg_one : IsInter 6 (cutPiece (-1)) ∧ ¬ IsInter 5 (cutPiece (-1)) := by
  rw [cutPiece_eq_W]
  refine ⟨⟨_, _, rfl⟩, not_isInter_of_witness (by norm_num) nW eW qW ?_ ?_ ?_⟩
  · intro j
    fin_cases j <;> norm_num [sq3, nW]
  · intro j
    fin_cases j <;> norm_num [dot3, nW, eW, qW]
  · intro j l hl
    fin_cases j <;> fin_cases l <;>
      first
      | exact absurd rfl hl
      | norm_num [dot3, nW, eW, qW]

theorem rhombPiece_zero (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    IsInter 6 (rhombPiece r s h1 h2 0) ∧ ¬ IsInter 5 (rhombPiece r s h1 h2 0) := by
  rw [rhombPiece, isInter_image_iff, isInter_image_iff]; exact cutPiece_zero

theorem rhombPiece_neg_one (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    IsInter 6 (rhombPiece r s h1 h2 (-1)) ∧ ¬ IsInter 5 (rhombPiece r s h1 h2 (-1)) := by
  rw [rhombPiece, isInter_image_iff, isInter_image_iff]; exact cutPiece_neg_one

/-! ## `a = -1/2`: the hull of Goldberg's corners -/

theorem convex_dot3 {m : ℕ} (n : Fin m → Fin 3 → ℝ) (e : Fin m → ℝ) : Convex ℝ {p | ∀ j, dot3 (n j) p ≤ e j} := by
  intro x hx y hy s t hs ht hst j
  have hx' := hx j; have hy' := hy j
  have : dot3 (n j) (s • x + t • y) = s * dot3 (n j) x + t * dot3 (n j) y := by
    simp only [dot3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [this]
  have h1 := mul_le_mul_of_nonneg_left hx' hs
  have h2 := mul_le_mul_of_nonneg_left hy' ht
  have he : e j = s * e j + t * e j := by rw [← add_mul, hst, one_mul]
  linarith

/-- a point with non-negative cone coordinates of sum at most one over a triangle `A B C` lies in the hull of any set
containing `0`, `A`, `B`, `C` -/
theorem cone_mem {S : Set Space} {A B C : Space} (h0 : (!₂[0, 0, 0] : Space) ∈ S) (hA : A ∈ S) (hB : B ∈ S)
    (hC : C ∈ S) {α β γ : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (hc : 0 ≤ γ) (hs : α + β + γ ≤ 1) :
    α • A + β • B + γ • C ∈ convexHull ℝ S := by
  have h := (convex_convexHull ℝ S).sum_mem (t := Finset.univ) (w := ![1 - α - β - γ, α, β, γ])
    (z := ![!₂[0, 0, 0], A, B, C])
    (by intro i _; fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_four]; ring)
    (by intro i _; fin_cases i <;> simp <;> apply subset_convexHull <;> assumption)
  have hO : (!₂[0, 0, 0] : Space) = 0 := by ext i; fin_cases i <;> rfl
  simpa [Fin.sum_univ_four, hO] using h

/-- the eight corners of 6-VII in the edge basis -/
def viiCorners : Set Space :=
  {!₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[1, 1 / 2, 0], !₂[1 / 2, 1, 0], !₂[1, 1 / 4, 1 / 4], !₂[1 / 4, 1, 1 / 4],
    !₂[1 / 2, 1 / 2, 1 / 2]}

/-- **at `a = -1/2` the cut piece is the convex hull of the eight corners of 6-VII** -/
theorem cutPiece_half_hull : cutPiece (-1 / 2) = convexHull ℝ viiCorners := by
  apply Subset.antisymm
  · intro p hp
    simp only [cutPiece, mem_ofPred_eq] at hp
    obtain ⟨hx0, hy0, hz0, hx1, hy1, hz1, hs, hd, hc⟩ := hp
    norm_num at hd hc
    have mem : ∀ v ∈ viiCorners, v ∈ viiCorners := fun v hv => hv
    have e0 : p = (p 0 - 2 * p 1 - 2 * p 2) • !₂[1, 0, 0] + (2 * p 1 - 2 * p 2) • !₂[1, 1 / 2, 0] +
        (4 * p 2) • !₂[1, 1 / 4, 1 / 4] := by ext i; fin_cases i <;> simp <;> ring
    have e1 : p = (-2 * p 0 + p 1 - 2 * p 2) • !₂[0, 1, 0] + (2 * p 0 - 2 * p 2) • !₂[1 / 2, 1, 0] +
        (4 * p 2) • !₂[1 / 4, 1, 1 / 4] := by ext i; fin_cases i <;> simp <;> ring
    have e2 : p = (4 * p 0 / 3 - 2 * p 1 / 3 + 4 * p 2 / 3) • !₂[1 / 2, 1 / 2, 1 / 2] +
        (-8 * p 0 / 3 + 4 * p 1 / 3 + 4 * p 2 / 3) • !₂[1 / 4, 1, 1 / 4] + (2 * p 0 - 2 * p 2) • !₂[1 / 2, 1, 0] := by
      ext i; fin_cases i <;> simp <;> ring
    have e3 : p = (2 * p 2) • !₂[1 / 2, 1 / 2, 1 / 2] + (-2 * p 0 / 3 + 4 * p 1 / 3 - 2 * p 2 / 3) • !₂[1 / 2, 1, 0] +
        (4 * p 0 / 3 - 2 * p 1 / 3 - 2 * p 2 / 3) • !₂[1, 1 / 2, 0] := by ext i; fin_cases i <;> simp <;> ring
    have e4 : p = (-2 * p 0 / 3 + 4 * p 1 / 3 + 4 * p 2 / 3) • !₂[1 / 2, 1 / 2, 1 / 2] +
        (2 * p 1 - 2 * p 2) • !₂[1, 1 / 2, 0] + (4 * p 0 / 3 - 8 * p 1 / 3 + 4 * p 2 / 3) • !₂[1, 1 / 4, 1 / 4] := by
      ext i; fin_cases i <;> simp <;> ring
    rcases le_total 0 (p 0 - 2 * p 1 - 2 * p 2) with f0 | f0
    · rw [e0]; exact cone_mem (by simp [viiCorners]) (by simp [viiCorners]) (by simp [viiCorners])
        (by simp [viiCorners]) (by linarith) (by linarith) (by linarith) (by linarith)
    rcases le_total 0 (-2 * p 0 + p 1 - 2 * p 2) with f1 | f1
    · rw [e1]; exact cone_mem (by simp [viiCorners]) (by simp [viiCorners]) (by simp [viiCorners])
        (by simp [viiCorners]) (by linarith) (by linarith) (by linarith) (by linarith)
    rcases le_total 0 (-8 * p 0 / 3 + 4 * p 1 / 3 + 4 * p 2 / 3) with f2 | f2
    · rw [e2]; exact cone_mem (by simp [viiCorners]) (by simp [viiCorners]) (by simp [viiCorners])
        (by simp [viiCorners]) (by linarith) (by linarith) (by linarith) (by linarith)
    rcases le_total 0 (-2 * p 0 / 3 + 4 * p 1 / 3 - 2 * p 2 / 3) with f3 | f3
    · rw [e3]; exact cone_mem (by simp [viiCorners]) (by simp [viiCorners]) (by simp [viiCorners])
        (by simp [viiCorners]) (by linarith) (by linarith) (by linarith) (by linarith)
    · rw [e4]; exact cone_mem (by simp [viiCorners]) (by simp [viiCorners]) (by simp [viiCorners])
        (by simp [viiCorners]) (by linarith) (by linarith) (by linarith) (by linarith)
  · rw [cutPiece_eq_M]
    apply convexHull_min _ (convex_dot3 nM eM)
    intro v hv
    simp only [viiCorners, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro j <;>
      fin_cases j <;> norm_num [dot3, nM, eM]

/-- **in every nondegenerate trigonal rhombohedron the part at `a = -1/2` is Goldberg's 6-VII** -/
theorem rhombPiece_half_eq (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    rhombPiece r s h1 h2 (-1 / 2) = goldberg6VII r s := by
  rw [rhombPiece, cutPiece_half_hull, ← ContinuousLinearEquiv.coe_toLinearEquiv, ← LinearEquiv.coe_toLinearMap,
    LinearMap.image_convexHull, goldberg6VII, viiCorners]
  congr 1
  simp only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv, image_insert_eq, image_singleton]
  repeat' first | apply insert_eq_of | apply singleton_eq_of
  all_goals (ext i; fin_cases i <;> simp [circE_apply, circL_apply] <;> ring)

/-- **6-XIII is the mirror image (`y ↔ z`) of the part at `a = -1/2` in the rhombohedron `r, s = -1, 1`** -/
theorem goldberg6XIII_eq_rhomb :
    goldberg6XIII = isoR swapYZ swapYZ_ortho 0 '' rhombPiece (-1) 1 (by norm_num) (by norm_num) (-1 / 2) := by
  rw [rhombPiece_half_eq, goldberg6XIII_eq]

/-- **6-VII has exactly six faces** (every nondegenerate trigonal rhombohedron) -/
theorem goldberg6VII_six (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    IsInter 6 (goldberg6VII r s) ∧ ¬ IsInter 5 (goldberg6VII r s) := by
  rw [← rhombPiece_half_eq r s h1 h2]; exact rhombPiece_mid r s h1 h2

/-- the mirror `y ↔ z` keeps the number of half-spaces (one direction) -/
theorem isInter_swap_of {k : ℕ} {P : Set Space} (h : IsInter k P) : IsInter k (isoR swapYZ swapYZ_ortho 0 '' P) := by
  obtain ⟨n, c, rfl⟩ := h
  refine ⟨fun i => ![n i 0, n i 2, n i 1], c, ?_⟩
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩ i
    have := hp i
    simp only [dot3, isoR_coord, swapYZ] at this ⊢
    simp at this ⊢
    linarith
  · intro hq
    refine ⟨isoR swapYZ swapYZ_ortho 0 q, ?_, ?_⟩
    · intro i
      have := hq i
      simp only [dot3, isoR_coord, swapYZ] at this ⊢
      simp at this ⊢
      linarith
    · ext j; fin_cases j <;> simp [isoR_coord, swapYZ]

theorem swap_swap_image (P : Set Space) :
    isoR swapYZ swapYZ_ortho 0 '' (isoR swapYZ swapYZ_ortho 0 '' P) = P := by
  rw [image_image]
  have : (fun x => isoR swapYZ swapYZ_ortho 0 (isoR swapYZ swapYZ_ortho 0 x)) = id := by
    funext x; ext j; fin_cases j <;> simp [isoR_coord, swapYZ]
  rw [this, image_id]

/-- **6-XIII has exactly six faces** -/
theorem goldberg6XIII_six : IsInter 6 goldberg6XIII ∧ ¬ IsInter 5 goldberg6XIII := by
  have h := goldberg6VII_six (-1) 1 (by norm_num) (by norm_num)
  rw [goldberg6XIII_eq]
  refine ⟨isInter_swap_of h.1, fun h5 => h.2 ?_⟩
  have := isInter_swap_of h5
  rwa [swap_swap_image] at this

/-- the part in the rhombohedron with edge vectors `(r, s, s)`, `(s, r, s)`, `(s, s, r)`, with the map written out -/
def rhombCut (r s a : ℝ) : Set Space :=
  (fun p : Space => !₂[r * p 0 + s * p 1 + s * p 2, s * p 0 + r * p 1 + s * p 2, s * p 0 + s * p 1 + r * p 2]) ''
    cutPiece a

theorem rhombCut_eq (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (a : ℝ) : rhombCut r s a = rhombPiece r s h1 h2 a := by
  rw [rhombCut, rhombPiece]
  congr 1
  funext p
  ext i; fin_cases i <;> simp [circE_apply, circL_apply] <;> ring


/-! ## `a > 0`: the hull of Goldberg's 6-VIII corners; 6-VIII and 6-XIV -/

/-- the seven corners of 6-VIII in the edge basis (`a > 0`) -/
def viiiCorners (a : ℝ) : Set Space :=
  {!₂[0, 0, 0], !₂[0, 1, 0], !₂[1 / 2, 1, 0], !₂[(a + 2) / (2 * (a + 1)), (2 * a + 1) / (2 * (a + 1)), 0],
    !₂[0, 1, 1 / 2], !₂[0, (a + 2) / (2 * (a + 1)), (2 * a + 1) / (2 * (a + 1))], !₂[1 / 2, 1 / 2, 1 / 2]}

/-- **for `a > 0` the cut piece is the convex hull of the seven corners of 6-VIII** -/
theorem cutPiece_pos_hull {a : ℝ} (ha : 0 < a) : cutPiece a = convexHull ℝ (viiiCorners a) := by
  have ha1 : (0 : ℝ) < a + 1 := by linarith
  have ha1' : a + 1 ≠ 0 := ha1.ne'
  have ha' : a ≠ 0 := ha.ne'
  apply Subset.antisymm
  · intro p hp
    simp only [cutPiece, mem_ofPred_eq] at hp
    obtain ⟨hx0, hy0, hz0, hx1, hy1, hz1, hs, hd, hc⟩ := hp
    rcases le_total 0 (-2 * p 0 + p 1 - 2 * p 2) with f1 | f1
    · have e : p = (-2 * p 0 + p 1 - 2 * p 2) • !₂[0, 1, 0] + (2 * p 0) • !₂[1 / 2, 1, 0] +
          (2 * p 2) • !₂[0, 1, 1 / 2] := by ext i; fin_cases i <;> simp <;> ring
      rw [e]; exact cone_mem (by simp [viiiCorners]) (by simp [viiiCorners]) (by simp [viiiCorners])
        (by simp [viiiCorners]) (by linarith) (by linarith) (by linarith) (by linarith)
    rcases le_total 0 (2 * p 2 - p 0 - p 1) with g | g
    · have e : p = (2 * p 0) • !₂[1 / 2, 1 / 2, 1 / 2] +
          (2 * (a + 1) / (3 * a) * (2 * p 2 - p 0 - p 1)) •
            !₂[0, (a + 2) / (2 * (a + 1)), (2 * a + 1) / (2 * (a + 1))] +
          (2 / (3 * a) * (a * (-p 0 + 2 * p 1 - p 2) + (p 0 + p 1 - 2 * p 2))) • !₂[0, 1, 1 / 2] := by
        ext i; fin_cases i <;> simp <;> field_simp <;> ring
      have hsum : 2 * p 0 + 2 * (a + 1) / (3 * a) * (2 * p 2 - p 0 - p 1) +
          2 / (3 * a) * (a * (-p 0 + 2 * p 1 - p 2) + (p 0 + p 1 - 2 * p 2)) = 2 / 3 * (p 0 + p 1 + p 2) := by
        field_simp; ring
      rw [e]; exact cone_mem (by simp [viiiCorners]) (by simp [viiiCorners]) (by simp [viiiCorners])
        (by simp [viiiCorners]) (by linarith) (mul_nonneg (by positivity) g)
        (mul_nonneg (by positivity) (by linarith)) (by rw [hsum]; linarith)
    rcases le_total 0 (-2 * p 0 + p 1 + p 2) with f3 | f3
    · have e : p = (2 / 3 * (2 * p 0 - p 1 + 2 * p 2)) • !₂[1 / 2, 1 / 2, 1 / 2] +
          (2 / 3 * (-2 * p 0 + p 1 + p 2)) • !₂[0, 1, 1 / 2] + (2 / 3 * (p 0 + p 1 - 2 * p 2)) • !₂[1 / 2, 1, 0] := by
        ext i; fin_cases i <;> simp <;> ring
      rw [e]; exact cone_mem (by simp [viiiCorners]) (by simp [viiiCorners]) (by simp [viiiCorners])
        (by simp [viiiCorners]) (by linarith) (by linarith) (by linarith) (by linarith)
    · have e : p = (2 * p 2) • !₂[1 / 2, 1 / 2, 1 / 2] +
          (2 / 3 * (a * (-2 * p 0 + p 1 + p 2) + (-p 0 + 2 * p 1 - p 2))) • !₂[1 / 2, 1, 0] +
          (2 * (a + 1) / 3 * (2 * p 0 - p 1 - p 2)) • !₂[(a + 2) / (2 * (a + 1)), (2 * a + 1) / (2 * (a + 1)), 0] := by
        ext i; fin_cases i <;> simp <;> field_simp <;> ring
      have hsum : 2 * p 2 + 2 / 3 * (a * (-2 * p 0 + p 1 + p 2) + (-p 0 + 2 * p 1 - p 2)) +
          2 * (a + 1) / 3 * (2 * p 0 - p 1 - p 2) = 2 / 3 * (p 0 + p 1 + p 2) := by ring
      rw [e]; exact cone_mem (by simp [viiiCorners]) (by simp [viiiCorners]) (by simp [viiiCorners])
        (by simp [viiiCorners]) (by linarith) (mul_nonneg (by norm_num) (by linarith))
        (mul_nonneg (by positivity) (by linarith)) (by rw [hsum]; linarith)
  · rw [cutPiece_eq_C ha]
    apply convexHull_min _ (convex_dot3 (nC a) eC)
    intro v hv
    simp only [viiiCorners, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro j <;>
      fin_cases j <;> simp [dot3, nC, eC] <;> (try field_simp) <;> nlinarith

/-- **in every nondegenerate trigonal rhombohedron the part for `a > 0` is Goldberg's 6-VIII** -/
theorem rhombPiece_pos_eq (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) {a : ℝ} (ha : 0 < a) :
    rhombPiece r s h1 h2 a = goldberg6VIII r s a := by
  have ha1' : a + 1 ≠ 0 := by linarith
  rw [rhombPiece, cutPiece_pos_hull ha, ← ContinuousLinearEquiv.coe_toLinearEquiv, ← LinearEquiv.coe_toLinearMap,
    LinearMap.image_convexHull, goldberg6VIII, viiiCorners]
  congr 1
  simp only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv, image_insert_eq, image_singleton]
  repeat' first | apply insert_eq_of | apply singleton_eq_of
  all_goals (ext i; fin_cases i <;> simp [circE_apply, circL_apply] <;> field_simp <;> ring)

/-- **6-XIV is the mirror image (`y ↔ z`) of the part for `b = -a/(1+a) > 0` in the rhombohedron `r, s = -1, 1`** -/
theorem goldberg6XIV_eq_rhomb {a : ℝ} (ha0 : -1 < a) (ha1 : a < 0) :
    goldberg6XIV a = isoR swapYZ swapYZ_ortho 0 '' rhombPiece (-1) 1 (by norm_num) (by norm_num) (-a / (1 + a)) := by
  have h1a : 0 < 1 + a := by linarith
  have hb : 0 < -a / (1 + a) := div_pos (by linarith) h1a
  have hb1 : -a / (1 + a) + 1 = 1 / (1 + a) := by field_simp; ring
  have hb2 : -a / (1 + a) + 2 = (2 + a) / (1 + a) := by field_simp; ring
  have hb3 : 2 * (-a / (1 + a)) + 1 = (1 - a) / (1 + a) := by field_simp; ring
  rw [rhombPiece, cutPiece_pos_hull hb, ← ContinuousLinearEquiv.coe_toLinearEquiv, ← LinearEquiv.coe_toLinearMap,
    LinearMap.image_convexHull, image_hull, goldberg6XIV, viiiCorners]
  congr 1
  simp only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv, image_insert_eq, image_singleton]
  have reorder : ({!₂[3 / 2, 1 / 2, -1 / 2], !₂[3 / 2, a + 1 / 2, -a - 1 / 2], !₂[1 / 2, 3 / 2, -1 / 2],
      !₂[-a - 1 / 2, 3 / 2, a + 1 / 2], !₂[1 / 2, 1 / 2, 1 / 2], !₂[1, 1, -1], !₂[0, 0, 0]} : Set Space) =
      {!₂[0, 0, 0], !₂[1, 1, -1], !₂[1 / 2, 3 / 2, -1 / 2], !₂[-a - 1 / 2, 3 / 2, a + 1 / 2], !₂[3 / 2, 1 / 2, -1 / 2],
        !₂[3 / 2, a + 1 / 2, -a - 1 / 2], !₂[1 / 2, 1 / 2, 1 / 2]} := by
    ext p; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  rw [reorder]
  repeat' first | apply insert_eq_of | apply singleton_eq_of
  all_goals (ext i; fin_cases i <;> simp [isoR_coord, swapYZ, circE_apply, circL_apply, hb1, hb2, hb3] <;>
    field_simp <;> ring)

/-- **6-VIII has exactly six faces** (every nondegenerate trigonal rhombohedron, every `a > 0`) -/
theorem goldberg6VIII_six (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) {a : ℝ} (ha : 0 < a) :
    IsInter 6 (goldberg6VIII r s a) ∧ ¬ IsInter 5 (goldberg6VIII r s a) := by
  rw [← rhombPiece_pos_eq r s h1 h2 ha]; exact rhombPiece_noncut r s h1 h2 ha

/-- **6-XIV has exactly six faces** (every `-1 < a < 0`) -/
theorem goldberg6XIV_six {a : ℝ} (ha0 : -1 < a) (ha1 : a < 0) :
    IsInter 6 (goldberg6XIV a) ∧ ¬ IsInter 5 (goldberg6XIV a) := by
  have hb : 0 < -a / (1 + a) := div_pos (by linarith) (by linarith)
  have h := rhombPiece_noncut (-1) 1 (by norm_num) (by norm_num) hb
  rw [goldberg6XIV_eq_rhomb ha0 ha1]
  refine ⟨isInter_swap_of h.1, fun h5 => h.2 ?_⟩
  have := isInter_swap_of h5
  rwa [swap_swap_image] at this

end GoldbergRevisited

#print axioms GoldbergRevisited.cutPiece_zero
#print axioms GoldbergRevisited.cutPiece_neg_one
#print axioms GoldbergRevisited.cutPiece_half_hull
#print axioms GoldbergRevisited.rhombPiece_half_eq
#print axioms GoldbergRevisited.goldberg6XIII_eq_rhomb
#print axioms GoldbergRevisited.goldberg6VII_six
#print axioms GoldbergRevisited.goldberg6XIII_six
#print axioms GoldbergRevisited.cutPiece_pos_hull
#print axioms GoldbergRevisited.rhombPiece_pos_eq
#print axioms GoldbergRevisited.goldberg6XIV_eq_rhomb
#print axioms GoldbergRevisited.goldberg6VIII_six
#print axioms GoldbergRevisited.goldberg6XIV_six
