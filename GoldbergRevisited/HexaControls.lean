module

public import GoldbergRevisited.HexaVI
public import GoldbergRevisited.HexaXX
public import GoldbergRevisited.HexaPrisms
public import GoldbergRevisited.HexaQuad

@[expose] public section

/-!
# Goldberg Revisited, Part II: negative controls for the hexahedra

1. **Certificate.** `hviPerturbed`: 6-VI with the cube vertex `(1, 1, 1)` moved to `(11/10, 1, 1)`, outside the
   cube; the copies then overlap, the separation check fails (`hviPerturbed_sep_fails`), and so does the whole check
   (`hviPerturbed_check_fails`). (Moving the centre to `(1/10, 0, 0)` instead leaves gaps: separation passes and
   only the volume count fails, 116/15 against 8.) The split into rows does not hide the failure: row 0 fails
   (`hviPerturbed_row0_fails`). `checks/NegControlHexaVI.lean` claims `hviPerturbed.check = true` and is rejected.
2. **The `y`-block hypothesis** of `Mot.linR_diagL_yBlock` (used for our 6-XX-0) cannot be dropped: the quarter-turn
   about the `z`-axis fails `yBlockOK` (`quarterZ_yBlock_fails`), and its conjugate by `diag(1, 2, 1)` is not an
   isometry: it maps the unit vector `(1, 0, 0) = L (1, 0, 0)` to `L (0, 1, 0) = (0, 2, 0)`, of length 2
   (`quarterZ_conj_not_isometry`). `checks/NegControlHexaXX0.lean` claims `quarterZ.yBlockOK = true` and is rejected.
3. **The truncated prisms** (`HexaPrism.lean`), on the slab over the plane `z = 0` (`pr_planeZ`: the points with
   `c ≤ z ≤ c'`). The order hypothesis of `pr_eq_hull` cannot be dropped: with the heights `1` and `0` the prism
   is empty but the hull of the lifted points is not (`pr_eq_hull_needs_order`). The order hypothesis of `pr_slice`
   cannot be dropped: with heights `0, 2, 1` the point at height 2 lies in the union but not in the prism between
   `0` and `1` (`pr_slice_needs_order`). The order hypothesis of `pr_disjoint` cannot be dropped: the slabs
   `0 ≤ z ≤ 2` and `1 ≤ z ≤ 3` have overlapping interiors (`pr_disjoint_needs_order`).
   `checks/NegControlHexaPrism.lean` applies `pr_disjoint` to these slabs and is rejected.
4. **The lattice covering with real data** (`HexaLattice.lean`, `HexaHexagon.lean`). The volume hypothesis of
   `lattice_cover` cannot be dropped: the cube `[0, 1/2]³` has volume `1/8`, less than the covolume 1 of `ℤ³`, and its
   integer translates miss `(3/4, 3/4, 3/4)` (`smallCube_not_cover`). The sign hypothesis `a ≥ 0` of the integer lemma
   `hex_int` cannot be dropped: for `a = -1`, `u = 1/2`, `β = -1` and `(x₀, x₁) = (1, 1)` all three values are 0
   (`hex_int_needs_sign`). `checks/NegControlHexaLattice.lean` applies `hex_int` with `a = -1` and is rejected.
-/

namespace GoldbergRevisited

/-- 6-VI with the vertex `(1, 1, 1)` moved to `(11/10, 1, 1)` -/
def hviPerturbed : Cert :=
  { hviCert with corners := [![11 / 10, 1, 1], ![-1, 1, 1], ![1, -1, 1], ![1, 1, -1], ![0, 0, 0]] }

/-- **negative control**: the perturbed copies overlap -/
theorem hviPerturbed_sep_fails : hviPerturbed.sepOK = false := by decide +kernel

theorem hviPerturbed_check_fails : hviPerturbed.check = false := by decide +kernel

/-- the row-by-row check sees the failure in row 0 -/
theorem hviPerturbed_row0_fails : hviPerturbed.sepRow ⟨0, by decide⟩ = false := by decide +kernel

/-- the quarter-turn about the `z`-axis -/
def quarterZ : Mot := ⟨![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]], ![0, 0, 0]⟩

theorem quarterZ_yBlock_fails : quarterZ.yBlockOK = false := by decide +kernel

/-- **negative control**: `L A L⁻¹` with `L = diag(1, 2, 1)`, `A` the quarter-turn about `z`, maps the unit vector
`L (1, 0, 0) = (1, 0, 0)` to `L (A (1, 0, 0)) = (0, 2, 0)`, of squared length 4: not an isometry -/
theorem quarterZ_conj_not_isometry :
    ‖diagL ![1, 2, 1] (quarterZ.linR (toSp ![1, 0, 0]))‖ ^ 2 = 4 ∧ ‖diagL ![1, 2, 1] (toSp ![1, 0, 0])‖ ^ 2 = 1 := by
  constructor <;>
  · rw [EuclideanSpace.norm_sq_eq]
    norm_num [Fin.sum_univ_three, diagL_apply, Mot.linR_apply, toSp, quarterZ]

/-! ## Controls for the truncated prisms -/

open Set in
/-- the plane `z = 0` -/
def planeZ : Set Space := {z | z 2 = 0}

open Set in
theorem pr_planeZ (c c' : ℝ) : pr planeZ dz c 0 c' 0 = {z | c ≤ z 2 ∧ z 2 ≤ c'} := by
  have hconv : Convex ℝ planeZ := by
    intro x hx y hy a b _ _ _
    simp only [planeZ, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    rw [hx, hy]; ring
  ext z
  simp only [pr, hconv.convexHull_eq, hgt, inner_zero_left, add_zero, mem_ofPred_eq]
  constructor
  · rintro ⟨b, hb, t, h1, h2, rfl⟩
    simp only [planeZ, mem_ofPred_eq] at hb
    simp [dz, hb]
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨z - z 2 • dz, ?_, z 2, h1, h2, by abel⟩
    simp [planeZ, dz]

open Set in
/-- **negative control** for `pr_eq_hull`: heights out of order give an empty prism but a non-empty hull -/
theorem pr_eq_hull_needs_order :
    pr {0} dz 1 0 0 0 = ∅ ∧ (convexHull ℝ (lift dz 1 0 '' {0} ∪ lift dz 0 0 '' {0})).Nonempty := by
  constructor
  · ext z
    simp only [pr, hgt, inner_zero_left, add_zero, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨b, _, t, h1, h2, _⟩
    linarith
  · exact ⟨_, subset_convexHull ℝ _ (Or.inl ⟨0, rfl, rfl⟩)⟩

open Set in
/-- **negative control** for `pr_slice`: with heights `0, 2, 1` the point `(0, 0, 2)` is in the union of the two
parts but not in the prism between `0` and `1` -/
theorem pr_slice_needs_order :
    (!₂[0, 0, 2] : Space) ∈ pr planeZ dz 0 0 2 0 ∪ pr planeZ dz 2 0 1 0 ∧
      (!₂[0, 0, 2] : Space) ∉ pr planeZ dz 0 0 1 0 := by
  rw [pr_planeZ, pr_planeZ, pr_planeZ]
  simp only [mem_union, mem_ofPred_eq]
  norm_num

open Set in
/-- **negative control** for `pr_disjoint`: the slabs `0 ≤ z ≤ 2` and `1 ≤ z ≤ 3` (the second starting below the
top of the first) have overlapping interiors -/
theorem pr_disjoint_needs_order :
    ¬ Disjoint (interior (pr planeZ dz 0 0 2 0)) (interior (pr planeZ dz 1 0 3 0)) := by
  rw [pr_planeZ, pr_planeZ]
  have hc : Continuous fun z : Space => z 2 := (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous
  have hU : IsOpen {z : Space | 1 < z 2 ∧ z 2 < 2} :=
    (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  have h1 : {z : Space | 1 < z 2 ∧ z 2 < 2} ⊆ interior {z : Space | 0 ≤ z 2 ∧ z 2 ≤ 2} :=
    interior_maximal (fun z hz => ⟨by linarith [hz.1], hz.2.le⟩) hU
  have h2 : {z : Space | 1 < z 2 ∧ z 2 < 2} ⊆ interior {z : Space | 1 ≤ z 2 ∧ z 2 ≤ 3} :=
    interior_maximal (fun z hz => ⟨hz.1.le, by linarith [hz.2]⟩) hU
  rw [not_disjoint_iff]
  have hp : (!₂[0, 0, 3 / 2] : Space) ∈ {z : Space | 1 < z 2 ∧ z 2 < 2} := by
    simp only [mem_ofPred_eq]; norm_num
  exact ⟨_, h1 hp, h2 hp⟩

/-! ## Controls for the lattice covering -/

/-- the standard basis -/
noncomputable def stdB : Fin 3 → Space := ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]]

/-- the cube `[0, 1/2]³` -/
def smallCube : Set Space := {z | ∀ i, 0 ≤ z i ∧ z i ≤ 1 / 2}

open Set in
open scoped Pointwise in
/-- **negative control** for `lattice_cover`: a cell of volume `1/8 < 1` does not cover space by `ℤ³` -/
theorem smallCube_not_cover : (!₂[3 / 4, 3 / 4, 3 / 4] : Space) ∉ ⋃ x : Fin 3 → ℤ, latR stdB x +ᵥ smallCube := by
  intro h
  obtain ⟨x, hx⟩ := mem_iUnion.mp h
  obtain ⟨w, hw, he⟩ := Set.mem_vadd_set.mp hx
  have h0 := congrArg (fun z : Space => z 0) he
  simp [latR, stdB, Fin.sum_univ_three] at h0
  have hw0 := hw 0
  have h1 : (0 : ℝ) < x 0 := by linarith [hw0.1, hw0.2]
  have h2 : (x 0 : ℝ) < 1 := by linarith [hw0.1, hw0.2]
  have h3 : (0 : ℤ) < x 0 := by exact_mod_cast h1
  have h4 : x 0 < 1 := by exact_mod_cast h2
  omega

/-- **negative control** for `hex_int`: with `a = -1` all three values vanish at `(1, 1)` -/
theorem hex_int_needs_sign :
    ¬ (1 ≤ |(-1 : ℝ) * 1 + 1| ∨ 1 ≤ |(1 / 2 : ℝ) * 1 + (1 / 2 - 1) * 1| ∨ 1 ≤ |(1 : ℝ) + (-1) * 1|) := by
  norm_num

end GoldbergRevisited
