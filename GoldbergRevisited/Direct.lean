module

public import GoldbergRevisited.TruncPrism

@[expose] public section

/-!
# Tilings by directly congruent copies

`FillsSpaceDirect P` (in `Statement`): some tiling of space by copies `g i '' P` in which every isometry `g i` is
proper, that is, the linear part has determinant `1`. This module gives the tools of the paper's Proposition 4.

* `idet g`: the determinant of the linear part of an isometry; `idet_trans` (it is multiplicative),
  `idet_eq_one_or_neg_one` (it is `1` or `-1`: the images of an orthonormal basis form an orthonormal basis).
* `fillsSpaceDirect_of_achiral`: **a piece with a mirror symmetry**. If `P` fills space and some isometry `σ` of
  determinant `-1` maps `P` onto itself, then `P` fills space by directly congruent copies: each copy `g i '' P` with
  `idet (g i) = -1` is also `(σ.trans (g i)) '' P`, and `idet (σ.trans (g i)) = 1`.
* `fillsSpaceDirect_image`, `fillsSpaceDirect_of_split`, `fillsSpaceDirect_of_split2`,
  `tp_split_fillsSpaceDirect`, `tp_stack3_fillsSpaceDirect`: the moving, splitting and stacking lemmas of the entry,
  for direct tilings, when the isometries that relate the parts are proper.
* `Cert.properOK`: every placed motion of a certificate has determinant `1` (decided in the kernel);
  `Cert.fillsSpaceDirect`, `Cert.fillsSpaceDirect_conj`: a checked certificate with `properOK` gives a direct tiling
  (the lattice translations are proper, and conjugation by a commuting linear map keeps the linear parts).
* `idet_isoR`: the determinant of `z ↦ t + A z` is the determinant of `A`.
-/

namespace GoldbergRevisited

open Set MeasureTheory

/-! ## The determinant of an isometry -/

/-- the determinant of the linear part of an isometry of space -/
noncomputable def idet (g : Space ≃ᵃⁱ[ℝ] Space) : ℝ :=
  LinearMap.det (g.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space)

theorem fillsSpaceDirect_iff (P : Set Space) :
    FillsSpaceDirect P ↔ ∃ (ι : Type) (g : ι → Space ≃ᵃⁱ[ℝ] Space), IsTiling P g ∧ ∀ i, idet (g i) = 1 :=
  Iff.rfl

theorem idet_trans (f g : Space ≃ᵃⁱ[ℝ] Space) : idet (f.trans g) = idet g * idet f := by
  rw [idet, idet, idet, ← LinearMap.det_comp]
  rfl

theorem idet_refl : idet (AffineIsometryEquiv.refl ℝ Space) = 1 := LinearMap.det_id

theorem idet_symm {g : Space ≃ᵃⁱ[ℝ] Space} (hg : idet g = 1) : idet g.symm = 1 := by
  have h := idet_trans g.symm g
  rw [AffineIsometryEquiv.symm_trans_self, idet_refl, hg, one_mul] at h
  exact h.symm

/-- **the determinant of an isometry is `1` or `-1`** -/
theorem idet_eq_one_or_neg_one (g : Space ≃ᵃⁱ[ℝ] Space) : idet g = 1 ∨ idet g = -1 := by
  set e := EuclideanSpace.basisFun (Fin 3) ℝ
  have h := e.det_to_matrix_orthonormalBasis_real (e.map g.linearIsometryEquiv)
  have h2 : e.toBasis.det ⇑(e.map g.linearIsometryEquiv) = idet g := by
    have : ⇑(e.map g.linearIsometryEquiv) =
        (g.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space) ∘ ⇑e.toBasis := by
      funext i; simp [OrthonormalBasis.map_apply]
    rw [this, Module.Basis.det_comp, Module.Basis.det_self, mul_one]
    rfl
  rwa [h2] at h

/-- the determinant of `z ↦ t + A z` -/
theorem idet_isoR (A : Fin 3 → Fin 3 → ℝ) (h : OrthoR A) (t : Space) :
    idet (isoR A h t) = rdet !₂[A 0 0, A 1 0, A 2 0] !₂[A 0 1, A 1 1, A 2 1] !₂[A 0 2, A 1 2, A 2 2] := by
  have e : (matL A) = colMap !₂[A 0 0, A 1 0, A 2 0] !₂[A 0 1, A 1 1, A 2 1] !₂[A 0 2, A 1 2, A 2 2] := by
    refine LinearMap.ext fun z => ?_
    ext i
    fin_cases i <;> simp [matL_apply, colMap_apply] <;> ring
  rw [← det_colMap, ← e]
  rfl

/-! ## Moving and splitting direct tilings -/

/-- **a piece with a mirror symmetry**: if `P` fills space and an isometry of determinant `-1` maps `P` onto itself,
then `P` fills space by directly congruent copies -/
theorem fillsSpaceDirect_of_achiral {P : Set Space} (hP : FillsSpace P) (σ : Space ≃ᵃⁱ[ℝ] Space)
    (hσ : idet σ = -1) (hσP : σ '' P = P) : FillsSpaceDirect P := by
  classical
  obtain ⟨ι, g, ht⟩ := hP
  set g' : ι → Space ≃ᵃⁱ[ℝ] Space := fun i => if idet (g i) = 1 then g i else σ.trans (g i) with hg'
  have himg : ∀ i, g' i '' P = g i '' P := by
    intro i
    by_cases h : idet (g i) = 1
    · simp only [hg', h, ite_true]
    · simp only [hg', h, ite_false]
      rw [AffineIsometryEquiv.coe_trans, image_comp, hσP]
  refine ⟨ι, g', ?_, ?_⟩
  · unfold IsTiling at ht ⊢
    simp only [himg]
    exact ht
  · intro i
    show idet (g' i) = 1
    by_cases h : idet (g i) = 1
    · simp only [hg', h, ite_true]
    · simp only [hg', h, ite_false]
      rw [idet_trans, hσ, (idet_eq_one_or_neg_one (g i)).resolve_left h]
      norm_num

/-- the image of a direct tiling under a proper isometry -/
theorem fillsSpaceDirect_image (g : Space ≃ᵃⁱ[ℝ] Space) (hg : idet g = 1) {P : Set Space}
    (hP : FillsSpaceDirect P) : FillsSpaceDirect (g '' P) := by
  obtain ⟨ι, f, ⟨hb, hι, hcov, hdis, hfin⟩, hdet⟩ := (fillsSpaceDirect_iff P).1 hP
  refine ⟨ι, fun i => g.symm.trans (f i), ?_, fun i => ?_⟩
  · have himg : ∀ i, (g.symm.trans (f i)) '' (g '' P) = f i '' P := by
      intro i
      rw [image_image]
      exact image_congr fun z _ => by simp
    simp only [IsTiling, himg]
    exact ⟨hb.isometry_image g, hι, hcov, hdis, hfin⟩
  · show idet (g.symm.trans (f i)) = 1
    rw [idet_trans, hdet i, idet_symm hg, one_mul]

/-- **the split lemma for direct tilings**: as `fillsSpace_of_split`, with a direct tiling of `Q` and proper
isometries `τ j` -/
theorem fillsSpaceDirect_of_split {n : ℕ} {Q P : Set Space} (hQ : FillsSpaceDirect Q)
    (τ : Fin n → Space ≃ᵃⁱ[ℝ] Space) (hτ : ∀ j, idet (τ j) = 1)
    (hPc : IsCompact P) (hPv : Convex ℝ P) (hsub : ∀ j, τ j '' P ⊆ Q) (hcov : Q ⊆ ⋃ j, τ j '' P)
    (hdis : Pairwise fun j k => Disjoint (interior (τ j '' P)) (interior (τ k '' P))) : FillsSpaceDirect P := by
  obtain ⟨ι, g, hg, hdet⟩ := (fillsSpaceDirect_iff Q).1 hQ
  refine ⟨_, _, isTiling_of_split hg τ hPc hPv hsub hcov hdis, fun p => ?_⟩
  show idet ((τ p.2).trans (g p.1)) = 1
  rw [idet_trans, hdet, hτ, one_mul]

/-- the split lemma for direct tilings and two pieces `P` and `σ '' P` (`σ` proper) -/
theorem fillsSpaceDirect_of_split2 {Q P : Set Space} (hQ : FillsSpaceDirect Q) (σ : Space ≃ᵃⁱ[ℝ] Space)
    (hσ : idet σ = 1) (hPc : IsCompact P)
    (hPv : Convex ℝ P) (h₁ : P ⊆ Q) (h₂ : σ '' P ⊆ Q) (hcov : Q ⊆ P ∪ σ '' P)
    (hdis : Disjoint (interior P) (interior (σ '' P))) : FillsSpaceDirect P := by
  refine fillsSpaceDirect_of_split hQ ![AffineIsometryEquiv.refl ℝ Space, σ] ?_ hPc hPv ?_ ?_ ?_
  · intro j
    fin_cases j
    · exact idet_refl
    · exact hσ
  · intro j
    fin_cases j
    · simpa using h₁
    · simpa using h₂
  · intro z hz
    simp only [mem_iUnion]
    rcases hcov hz with hz | hz
    · exact ⟨0, by simpa using hz⟩
    · exact ⟨1, by simpa using hz⟩
  · intro j k hjk
    fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · simpa using hdis
    · simpa using hdis.symm
    · exact absurd rfl hjk

/-- **a truncated prism cut into two halves exchanged by a proper isometry**: the direct form of
`tp_split_fillsSpace` -/
theorem tp_split_fillsSpaceDirect (O : Fin 3 → Space) (d : Space) (hO : rdet (O 1 - O 0) (O 2 - O 0) d ≠ 0)
    {u v w : Fin 3 → ℝ} (huv : ∀ i, u i ≤ v i) (hvw : ∀ i, v i ≤ w i) (hQ : FillsSpaceDirect (tp O d u w))
    (σ : Space ≃ᵃⁱ[ℝ] Space) (hσd : idet σ = 1) (hσ : σ '' tp O d u v = tp O d v w) :
    FillsSpaceDirect (tp O d u v) := by
  have hslice := tp_slice O d huv hvw
  refine fillsSpaceDirect_of_split2 hQ σ hσd (isCompact_tp _ _ _ _) (convex_convexHull ℝ _) ?_ ?_ ?_ ?_
  · rw [hslice]; exact subset_union_left
  · rw [hσ, hslice]; exact subset_union_right
  · exact (hslice.trans (by rw [hσ])).subset
  · rw [hσ]; exact tp_disjoint O d hO huv (fun i => le_rfl) hvw

/-- **a column of three truncated prisms related by a proper isometry**: the direct form of
`tp_stack3_fillsSpace` -/
theorem tp_stack3_fillsSpaceDirect (O : Fin 3 → Space) (d : Space) (hO : rdet (O 1 - O 0) (O 2 - O 0) d ≠ 0)
    {ℓ₀ ℓ₁ ℓ₂ ℓ₃ : Fin 3 → ℝ} (h₀ : ∀ i, ℓ₀ i ≤ ℓ₁ i) (h₁ : ∀ i, ℓ₁ i ≤ ℓ₂ i) (h₂ : ∀ i, ℓ₂ i ≤ ℓ₃ i)
    (hQ : FillsSpaceDirect (tp O d ℓ₀ ℓ₃)) (S : Space ≃ᵃⁱ[ℝ] Space) (hSd : idet S = 1)
    (hS₁ : S '' tp O d ℓ₀ ℓ₁ = tp O d ℓ₁ ℓ₂) (hS₂ : S '' tp O d ℓ₁ ℓ₂ = tp O d ℓ₂ ℓ₃) :
    FillsSpaceDirect (tp O d ℓ₀ ℓ₁) := by
  have e₁ : tp O d ℓ₁ ℓ₃ = tp O d ℓ₁ ℓ₂ ∪ tp O d ℓ₂ ℓ₃ := tp_slice O d h₁ h₂
  have e₀ : tp O d ℓ₀ ℓ₃ = tp O d ℓ₀ ℓ₁ ∪ (tp O d ℓ₁ ℓ₂ ∪ tp O d ℓ₂ ℓ₃) := by
    rw [← e₁]; exact tp_slice O d h₀ (fun i => (h₁ i).trans (h₂ i))
  have hS2 : (S.trans S) '' tp O d ℓ₀ ℓ₁ = tp O d ℓ₂ ℓ₃ := by
    rw [AffineIsometryEquiv.coe_trans, image_comp, hS₁, hS₂]
  have hS2f : (fun a => S (S a)) '' tp O d ℓ₀ ℓ₁ = tp O d ℓ₂ ℓ₃ := by rw [← hS2]; rfl
  refine fillsSpaceDirect_of_split hQ ![AffineIsometryEquiv.refl ℝ Space, S, S.trans S] ?_ (isCompact_tp _ _ _ _)
    (convex_convexHull ℝ _) ?_ ?_ ?_
  · intro j
    fin_cases j
    · exact idet_refl
    · exact hSd
    · show idet (S.trans S) = 1
      rw [idet_trans, hSd, one_mul]
  · intro j
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, AffineIsometryEquiv.coe_refl, image_id]
      rw [e₀]; exact subset_union_left
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hS₁, e₀]; exact subset_union_left.trans subset_union_right
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      rw [hS2, e₀]; exact subset_union_right.trans subset_union_right
  · intro z hz
    rw [e₀] at hz
    simp only [mem_iUnion]
    rcases hz with hz | hz | hz
    · exact ⟨0, by simpa using hz⟩
    · exact ⟨1, by simpa [hS₁] using hz⟩
    · exact ⟨2, by simpa [hS2f] using hz⟩
  · have d01 := tp_disjoint O d hO h₀ (fun i => le_rfl) h₁
    have d12 := tp_disjoint O d hO h₁ (fun i => le_rfl) h₂
    have d02 := tp_disjoint O d hO h₀ h₁ h₂
    intro j k hjk
    fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · simpa [hS₁] using d01
    · simpa [hS2f] using d02
    · simpa [hS₁] using d01.symm
    · exact absurd rfl hjk
    · simpa [hS₁, hS2f] using d12
    · simpa [hS2f] using d02.symm
    · simpa [hS₁, hS2f] using d12.symm
    · exact absurd rfl hjk

/-! ## Certificates with proper motions -/

namespace Mot

/-- the determinant of the matrix of a motion (columns `A · j`) -/
def detQ (M : Mot) : ℚ := det3Q (fun i => M.A i 0) (fun i => M.A i 1) (fun i => M.A i 2)

theorem det_linR (M : Mot) : LinearMap.det M.linR = (M.detQ : ℝ) := by
  have e : M.linR = colMap (toSp fun i => M.A i 0) (toSp fun i => M.A i 1) (toSp fun i => M.A i 2) := by
    refine LinearMap.ext fun z => ?_
    ext i
    simp only [linR_apply, colMap_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toSp_apply]
    ring
  rw [e, det_colMap, rdet_toSp, detQ]

theorem idet_motion (M : Mot) (h : M.ortho = true) (s : Space) : idet (M.motion h s) = (M.detQ : ℝ) :=
  M.det_linR

/-- the matrix of the motion is `diag(a, a, b)` -/
def xyOK (M : Mot) : Bool :=
  M.A 0 1 == 0 && M.A 0 2 == 0 && M.A 1 0 == 0 && M.A 1 2 == 0 && M.A 2 0 == 0 && M.A 2 1 == 0 &&
    M.A 0 0 == M.A 1 1

end Mot

namespace Cert

/-- **every placed motion of the certificate is proper** (determinant `1`) -/
def properOK (c : Cert) : Bool := (List.finRange c.m).all fun k => (c.mot k).detQ == 1

theorem detQ_of_properOK {c : Cert} (hp : c.properOK = true) (k : Fin c.m) : (c.mot k).detQ = 1 := by
  simp only [properOK, List.all_eq_true, List.mem_finRange, beq_iff_eq, true_implies] at hp
  exact hp k

/-- **a checked certificate with proper motions gives a tiling by directly congruent copies** -/
theorem fillsSpaceDirect {c : Cert} (h : c.check = true) (hp : c.properOK = true) : FillsSpaceDirect c.piece :=
  ⟨_, _, c.tiles h, fun p => by
    show idet ((c.mot p.1).motion (ortho_of h p.1) (c.lat p.2)) = 1
    rw [Mot.idet_motion, detQ_of_properOK hp]
    norm_num⟩

/-- **the same, carried by a linear equivalence that commutes with the linear parts of the motions** -/
theorem fillsSpaceDirect_conj {c : Cert} (h : c.check = true) (hp : c.properOK = true) (L : Space ≃L[ℝ] Space)
    (hcomm : ∀ k z, (c.mot k).linR (L z) = L ((c.mot k).linR z)) : FillsSpaceDirect (L '' c.piece) :=
  ⟨_, _, tiles_conj h L hcomm, fun p => by
    show LinearMap.det (c.mot p.1).linR = 1
    rw [Mot.det_linR, detQ_of_properOK hp]
    norm_num⟩

end Cert

end GoldbergRevisited
