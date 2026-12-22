module

public import GoldbergRevisited.DirectCerts
public import GoldbergRevisited.PentaColumns
public import GoldbergRevisited.Penta5VI0
public import GoldbergRevisited.Penta5VII

@[expose] public section

/-!
# Goldberg's pentahedra by directly congruent copies (paper #129, Proposition 4)

**The six achiral pieces** (5-II-1, 5-II-0, 5-III, 5-IV, 5-V, 5-VII): each is mapped onto itself by a reflection
(determinant `-1`), for every value of its parameters: the plane `z = h₀` for 5-II-1, `z = s p` for 5-II-0, the plane
`x = y` for 5-III and 5-IV (it contains the 3-fold axis of the rhombohedron and the apex), `y = 0` for 5-V and `x = 0`
for 5-VII. By `fillsSpaceDirect_of_achiral` every tiling of the entry then gives a direct one: every member of these
families fills space by directly congruent copies.

**The thirteen chiral pieces.**
* 5-VI-0: the certificate `g5vi0Cert` of the entry (24 copies per period) has only proper motions.
* 5-VI-1, 5-IX, 5-X (every member): halves of 5-V, 5-III (`r, s = 2, 0`) and 5-IV (`r, s = -1, 1`) exchanged by a
  half-turn (`halfTurnZ`, `halfTurnZ`, `halfTurn110`, each of determinant `1`); the parents fill space directly
  (achiral), so `tp_split_fillsSpaceDirect` applies.
* 5-I, 5-VIII-1, 5-VIII-0 (the representatives of Table 4): the certificates `d5iCert`, `d5viii1Cert`,
  `d5viii0Cert`.
* 5-XI, 5-XII, 5-XIII-1, 5-XIII-0, 5-XIV-1, 5-XIV-0 (the representatives of Table 4): Goldberg's screws (rotations
  by 120 and 240 degrees about the column axis, with a rise) and half-turns about horizontal axes (`refl30`) all have
  determinant `1`, so the routes of `PentaColumns` give direct tilings once the prism with parallel ends of the column
  fills space directly. At the representative parameters it does: the certificates `hexACert` … `hexDCert` in the
  rational frame, carried to the equilateral column by the frame map `hexL : (x, y, z) ↦ (x + y/2, (√3/2) y, z)`,
  which commutes with the linear part `diag(-1, -1, 1)` of the half-turn `(x, y, z) ↦ (1 - x, 1 - y, z)`.

For the chiral families 5-I, 5-VIII and 5-XI to 5-XIV only the representatives are proved here, as in the paper's
Proposition 4: their tilings by Goldberg's constructions use a point reflection (the prism lemma) or a glide
reflection (5-VIII).
-/

namespace GoldbergRevisited

open Set

/-! ## Reflections -/

/-- the matrix `diag(1, 1, -1)` -/
def mirZ : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, -1]]
/-- the matrix `diag(1, -1, 1)` -/
def mirY : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, -1, 0], ![0, 0, 1]]
/-- the matrix `diag(-1, 1, 1)` -/
def mirX : Fin 3 → Fin 3 → ℝ := ![![-1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
/-- the matrix of the reflection in the plane `x = y` -/
def mirXY : Fin 3 → Fin 3 → ℝ := ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]

theorem mirZ_ortho : OrthoR mirZ := by simp only [OrthoR, mirZ]; norm_num
theorem mirY_ortho : OrthoR mirY := by simp only [OrthoR, mirY]; norm_num
theorem mirX_ortho : OrthoR mirX := by simp only [OrthoR, mirX]; norm_num
theorem mirXY_ortho : OrthoR mirXY := by simp only [OrthoR, mirXY]; norm_num

theorem idet_mirZ (t : Space) : idet (isoR mirZ mirZ_ortho t) = -1 := by rw [idet_isoR]; simp [rdet, mirZ]
theorem idet_mirY (t : Space) : idet (isoR mirY mirY_ortho t) = -1 := by rw [idet_isoR]; simp [rdet, mirY]
theorem idet_mirX (t : Space) : idet (isoR mirX mirX_ortho t) = -1 := by rw [idet_isoR]; simp [rdet, mirX]
theorem idet_mirXY (t : Space) : idet (isoR mirXY mirXY_ortho t) = -1 := by rw [idet_isoR]; simp [rdet, mirXY]

/-! ## The six achiral pieces -/

theorem goldberg5II1_achiral' (p q s h₀ : ℝ) :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, idet σ = -1 ∧ σ '' goldberg5II1 p q s h₀ = goldberg5II1 p q s h₀ := by
  refine ⟨isoR mirZ mirZ_ortho !₂[0, 0, 2 * h₀], idet_mirZ _, ?_⟩
  set σ := isoR mirZ mirZ_ortho !₂[0, 0, 2 * h₀]
  have e : ∀ x y z : ℝ, σ !₂[x, y, z] = !₂[x, y, 2 * h₀ - z] := by
    intro x y z; ext j; fin_cases j <;> simp [σ, isoR_coord, mirZ]; ring
  have c0 : σ !₂[-p, 0, -(s * p)] = !₂[-p, 0, 2 * h₀ + s * p] := by rw [e]; congr 2; ring_nf
  have c1 : σ !₂[0, q, 0] = !₂[0, q, 2 * h₀] := by rw [e]; congr 2; ring_nf
  have c2 : σ !₂[p, 0, s * p] = !₂[p, 0, 2 * h₀ - s * p] := by rw [e]
  have c3 : σ !₂[-p, 0, 2 * h₀ + s * p] = !₂[-p, 0, -(s * p)] := by rw [e]; congr 2; ring_nf
  have c4 : σ !₂[0, q, 2 * h₀] = !₂[0, q, 0] := by rw [e]; congr 2; ring_nf
  have c5 : σ !₂[p, 0, 2 * h₀ - s * p] = !₂[p, 0, s * p] := by rw [e]; congr 2; ring_nf
  rw [goldberg5II1, image_hull]
  congr 1
  simp only [image_insert_eq, image_singleton, c0, c1, c2, c3, c4, c5]
  ext w; simp only [mem_insert_iff, mem_singleton_iff]; tauto

theorem goldberg5II0_achiral' (p q s : ℝ) :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, idet σ = -1 ∧ σ '' goldberg5II0 p q s = goldberg5II0 p q s := by
  refine ⟨isoR mirZ mirZ_ortho !₂[0, 0, 2 * (s * p)], idet_mirZ _, ?_⟩
  set σ := isoR mirZ mirZ_ortho !₂[0, 0, 2 * (s * p)]
  have e : ∀ x y z : ℝ, σ !₂[x, y, z] = !₂[x, y, 2 * (s * p) - z] := by
    intro x y z; ext j; fin_cases j <;> simp [σ, isoR_coord, mirZ]; ring
  have c0 : σ !₂[-p, 0, -(s * p)] = !₂[-p, 0, 3 * (s * p)] := by rw [e]; congr 2; ring_nf
  have c1 : σ !₂[0, q, 0] = !₂[0, q, 2 * (s * p)] := by rw [e]; congr 2; ring_nf
  have c2 : σ !₂[p, 0, s * p] = !₂[p, 0, s * p] := by rw [e]; congr 2; ring_nf
  have c3 : σ !₂[-p, 0, 3 * (s * p)] = !₂[-p, 0, -(s * p)] := by rw [e]; congr 2; ring_nf
  have c4 : σ !₂[0, q, 2 * (s * p)] = !₂[0, q, 0] := by rw [e]; congr 2; ring_nf
  rw [goldberg5II0, image_hull]
  congr 1
  simp only [image_insert_eq, image_singleton, c0, c1, c2, c3, c4]
  ext w; simp only [mem_insert_iff, mem_singleton_iff]; tauto

theorem goldberg5III_achiral' (r s : ℝ) :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, idet σ = -1 ∧ σ '' goldberg5III r s = goldberg5III r s := by
  refine ⟨isoR mirXY mirXY_ortho 0, idet_mirXY _, ?_⟩
  set σ := isoR mirXY mirXY_ortho 0
  have e : ∀ x y z : ℝ, σ !₂[x, y, z] = !₂[y, x, z] := by
    intro x y z; ext j; fin_cases j <;> simp [σ, isoR_coord, mirXY]
  rw [goldberg5III, image_hull]
  congr 1
  simp only [image_insert_eq, image_singleton, e]
  ext w; simp only [mem_insert_iff, mem_singleton_iff]; tauto

theorem goldberg5IV_achiral' (r s : ℝ) :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, idet σ = -1 ∧ σ '' goldberg5IV r s = goldberg5IV r s := by
  refine ⟨isoR mirXY mirXY_ortho 0, idet_mirXY _, ?_⟩
  set σ := isoR mirXY mirXY_ortho 0
  have e : ∀ x y z : ℝ, σ !₂[x, y, z] = !₂[y, x, z] := by
    intro x y z; ext j; fin_cases j <;> simp [σ, isoR_coord, mirXY]
  rw [goldberg5IV, image_hull]
  congr 1
  simp only [image_insert_eq, image_singleton, e]
  ext w; simp only [mem_insert_iff, mem_singleton_iff]; tauto

theorem goldberg5V_achiral' :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, idet σ = -1 ∧ σ '' goldberg5V = goldberg5V := by
  refine ⟨isoR mirY mirY_ortho 0, idet_mirY _, ?_⟩
  set σ := isoR mirY mirY_ortho 0
  have e : ∀ x y z : ℝ, σ !₂[x, y, z] = !₂[x, -y, z] := by
    intro x y z; ext j; fin_cases j <;> simp [σ, isoR_coord, mirY]
  have c1 : σ !₂[-1 / 2, 1 / 2, 1 / 2] = !₂[-1 / 2, -1 / 2, 1 / 2] := by rw [e]; congr 2; norm_num
  have c2 : σ !₂[-1 / 2, -1 / 2, 1 / 2] = !₂[-1 / 2, 1 / 2, 1 / 2] := by rw [e]; congr 2; norm_num
  have c4 : σ !₂[1 / 2, 1 / 2, 1 / 2] = !₂[1 / 2, -1 / 2, 1 / 2] := by rw [e]; congr 2; norm_num
  have c5 : σ !₂[1 / 2, -1 / 2, 1 / 2] = !₂[1 / 2, 1 / 2, 1 / 2] := by rw [e]; congr 2; norm_num
  have c0 : σ !₂[-1, 0, 0] = !₂[-1, 0, 0] := by rw [e]; congr 2; norm_num
  have c3 : σ !₂[1, 0, 0] = !₂[1, 0, 0] := by rw [e]; congr 2; norm_num
  rw [goldberg5V, image_hull]
  congr 1
  simp only [image_insert_eq, image_singleton, c0, c1, c2, c3, c4, c5]
  ext w; simp only [mem_insert_iff, mem_singleton_iff]; tauto

theorem goldberg5VII_achiral' :
    ∃ σ : Space ≃ᵃⁱ[ℝ] Space, idet σ = -1 ∧ σ '' goldberg5VII = goldberg5VII := by
  refine ⟨isoR mirX mirX_ortho 0, idet_mirX _, ?_⟩
  set σ := isoR mirX mirX_ortho 0
  have e : ∀ x y z : ℝ, σ !₂[x, y, z] = !₂[-x, y, z] := by
    intro x y z; ext j; fin_cases j <;> simp [σ, isoR_coord, mirX]
  have c0 : σ !₂[-1, 0, 0] = !₂[1, 0, 0] := by rw [e]; congr 2; norm_num
  have c1 : σ !₂[-1 / 2, 0, 1 / 2] = !₂[1 / 2, 0, 1 / 2] := by rw [e]; congr 2; norm_num
  have c2 : σ !₂[-1 / 2, 1 / 2, 1 / 2] = !₂[1 / 2, 1 / 2, 1 / 2] := by rw [e]; congr 2; norm_num
  have c3 : σ !₂[1, 0, 0] = !₂[-1, 0, 0] := by rw [e]
  have c4 : σ !₂[1 / 2, 0, 1 / 2] = !₂[-1 / 2, 0, 1 / 2] := by rw [e]; congr 2; norm_num
  have c5 : σ !₂[1 / 2, 1 / 2, 1 / 2] = !₂[-1 / 2, 1 / 2, 1 / 2] := by rw [e]; congr 2; norm_num
  rw [goldberg5VII, image_hull]
  congr 1
  simp only [image_insert_eq, image_singleton, c0, c1, c2, c3, c4, c5]
  ext w; simp only [mem_insert_iff, mem_singleton_iff]; tauto

/-! ## Every member of the achiral families, by directly congruent copies -/

theorem achiral_direct {P : Set Space} (hP : FillsSpace P)
    (h : ∃ σ : Space ≃ᵃⁱ[ℝ] Space, idet σ = -1 ∧ σ '' P = P) : FillsSpaceDirect P := by
  obtain ⟨σ, hσ, hσP⟩ := h
  exact fillsSpaceDirect_of_achiral hP σ hσ hσP

theorem g5II1_direct (p q s h₀ : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (hu : s * p < h₀) :
    FillsSpaceDirect (goldberg5II1 p q s h₀) :=
  achiral_direct (g5II1_fillsSpace p q s h₀ hp.ne' hq.ne' (mul_pos hs hp).le hu.le ((mul_pos hs hp).trans hu))
    (goldberg5II1_achiral' p q s h₀)

theorem g5II0_direct (p q s : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    FillsSpaceDirect (goldberg5II0 p q s) :=
  achiral_direct (iiFamily_fillsSpace p q s hp hq hs) (goldberg5II0_achiral' p q s)

theorem g5III_direct (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) : FillsSpaceDirect (goldberg5III r s) :=
  achiral_direct (iiiFamily_fillsSpace r s h1 h2) (goldberg5III_achiral' r s)

theorem g5IV_direct (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) : FillsSpaceDirect (goldberg5IV r s) :=
  achiral_direct (ivFamily_fillsSpace r s h1 h2) (goldberg5IV_achiral' r s)

theorem g5V_direct : FillsSpaceDirect goldberg5V :=
  achiral_direct goldberg5V_fillsSpace' goldberg5V_achiral'

theorem g5VII_direct : FillsSpaceDirect goldberg5VII :=
  achiral_direct goldberg5VII_fillsSpace' goldberg5VII_achiral'

/-! ## 5-VI-0, 5-VI-1, 5-IX, 5-X -/

theorem g5vi0Cert_proper : g5vi0Cert.properOK = true := by decide +kernel

theorem g5VI0_direct : FillsSpaceDirect goldberg5VI0 :=
  g5vi0Cert_piece ▸ Cert.fillsSpaceDirect g5vi0Cert_check g5vi0Cert_proper

theorem idet_halfTurnZ (t : Space) : idet (isoR halfTurnZ halfTurnZ_ortho t) = 1 := by
  rw [idet_isoR]; simp [rdet, halfTurnZ]

theorem idet_halfTurn110 (t : Space) : idet (isoR halfTurn110 halfTurn110_ortho t) = 1 := by
  rw [idet_isoR]; simp [rdet, halfTurn110]

theorem idet_constVAdd (t : Space) : idet (AffineIsometryEquiv.constVAdd ℝ Space t) = 1 := LinearMap.det_id

theorem g5VI1_direct (k : ℝ) (h0 : -1 ≤ k) (h1 : k ≤ 1) : FillsSpaceDirect (goldberg5VI1 k) := by
  rw [g5VI1_eq]
  have hQ : FillsSpaceDirect (tp o6 d6 u9 w6) := by rw [← g5V_eq]; exact g5V_direct
  refine tp_split_fillsSpaceDirect o6 d6 o6_det (w := w6) ?_ ?_ hQ _ (idet_halfTurnZ 0) (image_tp6 k)
  · intro i; fin_cases i <;> simp [u9, v6] <;> linarith
  · intro i; fin_cases i <;> simp [v6, w6] <;> linarith

theorem g5IX_direct (a : ℝ) (h0 : 0 ≤ a) (h2 : a ≤ 2) : FillsSpaceDirect (goldberg5IX a) := by
  rw [g5IX_eq]
  have hQ : FillsSpaceDirect (tp o9 d9 u9 w9) := by
    rw [← pyr9_eq]
    exact fillsSpaceDirect_image _ (idet_constVAdd _) (g5III_direct 2 0 (by norm_num) (by norm_num))
  refine tp_split_fillsSpaceDirect o9 d9 o9_det (w := w9) ?_ ?_ hQ _ (idet_halfTurnZ 0) (image_tp9 a)
  · intro i; fin_cases i <;> simp [u9, v9] <;> linarith
  · intro i; fin_cases i <;> simp [v9, w9] <;> linarith

theorem g5X_direct (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : FillsSpaceDirect (goldberg5X t) := by
  rw [g5X_eq]
  have hQ : FillsSpaceDirect (tp o10 d10 u9 w10) := by
    rw [← pyr10_eq]; exact g5IV_direct (-1) 1 (by norm_num) (by norm_num)
  refine tp_split_fillsSpaceDirect o10 d10 o10_det (w := w10) ?_ ?_ hQ _ (idet_halfTurn110 0) (image_tp10 t)
  · intro i; fin_cases i <;> simp [u9, v10] <;> linarith
  · intro i; fin_cases i <;> simp [v10, w10] <;> linarith

/-! ## 5-I, 5-VIII-1, 5-VIII-0 at the representative parameters -/

theorem g5I_rep_direct : FillsSpaceDirect (goldberg5I 4 1 3 1 1 3) :=
  d5iCert_piece ▸ Cert.fillsSpaceDirect d5iCert_check d5iCert_proper

theorem g5VIII1_rep_direct : FillsSpaceDirect (goldberg5VIII1 1 (1 / 2) 4) :=
  d5viii1Cert_piece ▸ Cert.fillsSpaceDirect d5viii1Cert_check d5viii1Cert_proper

theorem g5VIII0_rep_direct : FillsSpaceDirect (goldberg5VIII0 1 (1 / 2)) :=
  d5viii0Cert_piece ▸ Cert.fillsSpaceDirect d5viii0Cert_check d5viii0Cert_proper

/-! ## The equilateral column: the frame map -/

/-- the frame map `(x, y, z) ↦ (x + y/2, (√3/2) y, z)` -/
noncomputable def hexLin : Space →ₗ[ℝ] Space := colMap !₂[1, 0, 0] !₂[1 / 2, √3 / 2, 0] !₂[0, 0, 1]

theorem det_hexLin : LinearMap.det hexLin = √3 / 2 := by
  rw [hexLin, det_colMap]; simp [rdet]

/-- the frame map as a continuous linear equivalence -/
noncomputable def hexL : Space ≃L[ℝ] Space :=
  (LinearMap.equivOfDetNeZero hexLin (by rw [det_hexLin]; positivity)).toContinuousLinearEquiv

theorem hexL_apply (z : Space) : hexL z = hexLin z := rfl

theorem linR_hexL (M : Mot) (h : M.xyOK = true) (z : Space) : M.linR (hexL z) = hexL (M.linR z) := by
  simp only [Mot.xyOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h01, h02⟩, h10⟩, h12⟩, h20⟩, h21⟩, h00⟩ := h
  ext i
  fin_cases i <;> simp [hexL_apply, hexLin, colMap_apply, Mot.linR_apply, h01, h02, h10, h12, h20, h21, h00] <;> ring

/-- **a certificate in the rational frame gives a prism with parallel ends of the equilateral column** -/
theorem hex_piece (c : Cert) (u : Fin 3 → ℚ) (T : ℚ)
    (hc : c.corners = [![0, 0, u 0], ![1, 0, u 1], ![0, 1, u 2], ![0, 0, u 0 + T], ![1, 0, u 1 + T],
      ![0, 1, u 2 + T]]) :
    hexL '' c.piece = tp oc dz (fun i => (u i : ℝ)) (fun i => (u i : ℝ) + T) := by
  have pA : ∀ w : ℚ, hexL (toSp ![0, 0, w]) = oc 0 + (w : ℝ) • dz := by
    intro w; ext j; fin_cases j <;> simp [hexL_apply, hexLin, colMap_apply, oc, dz, toSp_lit]
  have pB : ∀ w : ℚ, hexL (toSp ![1, 0, w]) = oc 1 + (w : ℝ) • dz := by
    intro w; ext j; fin_cases j <;> simp [hexL_apply, hexLin, colMap_apply, oc, dz, toSp_lit]
  have pC : ∀ w : ℚ, hexL (toSp ![0, 1, w]) = oc 2 + (w : ℝ) • dz := by
    intro w; ext j; fin_cases j <;> simp [hexL_apply, hexLin, colMap_apply, oc, dz, toSp_lit]
  rw [Cert.piece, hullL, ← ContinuousLinearEquiv.coe_toLinearEquiv, ← LinearEquiv.coe_toLinearMap,
    LinearMap.image_convexHull, hc, cornerSet_six]
  symm
  apply tp_eq_hull
  intro z
  simp only [image_insert_eq, image_singleton, mem_insert_iff, mem_singleton_iff, LinearEquiv.coe_toLinearMap,
    ContinuousLinearEquiv.coe_toLinearEquiv, pA, pB, pC, Rat.cast_add]

/-- the prism with parallel ends of 5-XII, 5-XIII-1, 5-XIII-0 at `a, h = 1/2, 1` -/
theorem hexA_direct : FillsSpaceDirect (tp oc dz (l0 (1 / 2)) (fun i => l0 (1 / 2) i + 3 * (1 / 2 + 1))) := by
  have h := Cert.fillsSpaceDirect_conj hexACert_check hexACert_proper hexL
    (fun k z => linR_hexL _ (hexACert_xy k) z)
  rw [hex_piece hexACert ![0, 1 / 2, 1] (9 / 2) (by decide +kernel)] at h
  convert h using 2 <;> (funext i; fin_cases i <;> simp [l0] <;> norm_num)

/-- the prism with parallel ends of 5-XI at `a = 1/2` (the family-1 tetrahedron is 5-XII with `h = 0`) -/
theorem hexB_direct : FillsSpaceDirect (tp oc dz (l0 (1 / 2)) (fun i => l0 (1 / 2) i + 3 * (1 / 2 + 0))) := by
  have h := Cert.fillsSpaceDirect_conj hexBCert_check hexBCert_proper hexL
    (fun k z => linR_hexL _ (hexBCert_xy k) z)
  rw [hex_piece hexBCert ![0, 1 / 2, 1] (3 / 2) (by decide +kernel)] at h
  convert h using 2 <;> (funext i; fin_cases i <;> simp [l0] <;> norm_num)

/-- the prism with parallel ends of 5-XIV-1 at `p, q, f = 1/2, 1, 1/3` -/
theorem hexC_direct :
    FillsSpaceDirect (tp oc dz (n0 (1 / 2) 1) (fun i => n0 (1 / 2) 1 i + 3 * (1 / 2 + 1 + 1 / 3))) := by
  have h := Cert.fillsSpaceDirect_conj hexCCert_check hexCCert_proper hexL
    (fun k z => linR_hexL _ (hexCCert_xy k) z)
  rw [hex_piece hexCCert ![0, 1 / 2, 3 / 2] (11 / 2) (by decide +kernel)] at h
  convert h using 2 <;> (funext i; fin_cases i <;> simp [n0] <;> norm_num)

/-- the prism with parallel ends of 5-XIV-0 at `p, q = 1/2, 1` -/
theorem hexD_direct :
    FillsSpaceDirect (tp oc dz (n0 (1 / 2) 1) (fun i => n0 (1 / 2) 1 i + 3 * (1 / 2 + 1 + 0))) := by
  have h := Cert.fillsSpaceDirect_conj hexDCert_check hexDCert_proper hexL
    (fun k z => linR_hexL _ (hexDCert_xy k) z)
  rw [hex_piece hexDCert ![0, 1 / 2, 3 / 2] (9 / 2) (by decide +kernel)] at h
  convert h using 2 <;> (funext i; fin_cases i <;> simp [n0] <;> norm_num)

/-! ## The column routes with proper isometries -/

theorem idet_rot120 (t : Space) : idet (isoR rot120 rot120_ortho t) = 1 := by
  have h3 := sqrt3_mul_self
  rw [idet_isoR]; simp [rdet, rot120]; linear_combination (1 / 4 : ℝ) * h3

theorem idet_rot240 (t : Space) : idet (isoR rot240 rot240_ortho t) = 1 := by
  have h3 := sqrt3_mul_self
  rw [idet_isoR]; simp [rdet, rot240]; linear_combination (1 / 4 : ℝ) * h3

theorem idet_refl30 (t : Space) : idet (isoR refl30 refl30_ortho t) = 1 := by
  have h3 := sqrt3_mul_self
  rw [idet_isoR]; simp [rdet, refl30]; linear_combination (1 / 4 : ℝ) * h3

/-- 5-XII by directly congruent copies, once its prism with parallel ends fills space directly -/
theorem tp12_direct (a h : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hQ : FillsSpaceDirect (tp oc dz (l0 a) (fun i => l0 a i + 3 * (a + h)))) :
    FillsSpaceDirect (tp oc dz (l0 a) (l1 a h)) := by
  refine tp_stack3_fillsSpaceDirect oc dz oc_det (ℓ₂ := l2 a h) (ℓ₃ := fun i => l0 a i + 3 * (a + h)) ?_ ?_ ?_
    hQ _ (idet_rot120 _) (image_tp12a a h) (image_tp12b a h)
  · intro i; fin_cases i <;> simp [l0, l1] <;> linarith
  · intro i; fin_cases i <;> simp [l1, l2] <;> linarith
  · intro i; fin_cases i <;> simp [l0, l2] <;> linarith

/-- 5-XIV by directly congruent copies, once its prism with parallel ends fills space directly -/
theorem tp14_direct (p q f : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hf : 0 ≤ f)
    (hQ : FillsSpaceDirect (tp oc dz (n0 p q) (fun i => n0 p q i + 3 * (p + q + f)))) :
    FillsSpaceDirect (tp oc dz (n0 p q) (n1 p q f)) := by
  refine tp_stack3_fillsSpaceDirect oc dz oc_det (ℓ₂ := n2 p q f) (ℓ₃ := fun i => n0 p q i + 3 * (p + q + f))
    ?_ ?_ ?_ hQ _ (idet_rot240 _) (image_tp14a p q f) (image_tp14b p q f)
  · intro i; fin_cases i <;> simp [n0, n1] <;> linarith
  · intro i; fin_cases i <;> simp [n1, n2] <;> linarith
  · intro i; fin_cases i <;> simp [n0, n2] <;> linarith

theorem tp12_rep_direct : FillsSpaceDirect (tp oc dz (l0 (1 / 2)) (l1 (1 / 2) 1)) :=
  tp12_direct (1 / 2) 1 (by norm_num) (by norm_num) hexA_direct

theorem g5XII_rep_direct : FillsSpaceDirect (goldberg5XII (1 / 2) 1) := by
  rw [g5XII_eq]; exact tp12_rep_direct

theorem g5XIII1_rep_direct : FillsSpaceDirect (goldberg5XIII1 (1 / 2) 1 (1 / 3)) := by
  rw [g5XIII1_eq]
  refine tp_split_fillsSpaceDirect oc dz oc_det (w := l1 (1 / 2) 1) ?_ ?_ tp12_rep_direct _ (idet_refl30 _)
    (image_tp13 (1 / 2) 1 (1 / 3))
  · intro i; fin_cases i <;> simp [l0, m13] <;> norm_num
  · intro i; fin_cases i <;> simp [l1, m13] <;> norm_num

theorem g5XIII0_rep_direct : FillsSpaceDirect (goldberg5XIII0 (1 / 2) 1) := by
  rw [g5XIII0_eq]
  refine tp_split_fillsSpaceDirect oc dz oc_det (w := l1 (1 / 2) 1) ?_ ?_ tp12_rep_direct _ (idet_refl30 _)
    (image_tp13 (1 / 2) 1 0)
  · intro i; fin_cases i <;> simp [l0, m13]; norm_num
  · intro i; fin_cases i <;> simp [l1, m13]; norm_num

theorem g5XIV1_rep_direct : FillsSpaceDirect (goldberg5XIV1 (1 / 2) 1 (1 / 3)) := by
  rw [g5XIV1_eq]; exact tp14_direct (1 / 2) 1 (1 / 3) (by norm_num) (by norm_num) (by norm_num) hexC_direct

theorem g5XIV0_rep_direct : FillsSpaceDirect (goldberg5XIV0 (1 / 2) 1) := by
  rw [g5XIV0_eq]; exact tp14_direct (1 / 2) 1 0 (by norm_num) (by norm_num) le_rfl hexD_direct

theorem g5XI_rep_direct : FillsSpaceDirect (goldberg5XI (1 / 2) (1 / 3)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := g5XI_split (1 / 2) (1 / 3) (by norm_num) (by norm_num) (by norm_num)
  have hQ : FillsSpaceDirect (tp oc dz (l0 (1 / 2)) (l1 (1 / 2) 0)) :=
    tp12_direct (1 / 2) 0 (by norm_num) le_rfl hexB_direct
  exact fillsSpaceDirect_of_split2 hQ (hXI (1 / 2)) (by unfold hXI; exact idet_refl30 _) h1 h2 h3 h4 h5 h6

end GoldbergRevisited
