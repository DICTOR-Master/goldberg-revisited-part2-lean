module

public import GoldbergRevisited.HexaDirect
public import GoldbergRevisited.HexaChiral
public import GoldbergRevisited.HexaFaceData
public import GoldbergRevisited.HexaII0
public import GoldbergRevisited.HexaVI
public import GoldbergRevisited.HexaVII
public import GoldbergRevisited.HexaIX
public import GoldbergRevisited.HexaXII
public import GoldbergRevisited.HexaXIII
public import GoldbergRevisited.HexaXX
public import GoldbergRevisited.HexaXXI
public import GoldbergRevisited.HexaPrisms
public import GoldbergRevisited.HexaQuad
public import GoldbergRevisited.HexaHouse
public import GoldbergRevisited.HexaWedge
public import GoldbergRevisited.HexaTriPrism
public import GoldbergRevisited.HexaCube
public import GoldbergRevisited.HexaRhombo
public import GoldbergRevisited.HexaMirror

@[expose] public section

/-!
# Proposition 6 and Theorem 2 of paper #134: the statements of `Challenge`

Chirality and tilings by directly congruent copies for the twenty-six entries (Proposition 6, from `HexaChiral`,
`HexaAchiral`, `HexaDirect`), and the cells of Goldberg's table and the corrections of Table 3 that are counts
(`HexaFaceData`).
-/

namespace GoldbergRevisited

open Set

theorem range_four (f : Fin 4 → Space) : range f = {f 0, f 1, f 2, f 3} := by
  ext x
  simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩

theorem table_holds : ∀ c ∈ hexaTable, c.sym ≠ "6-XIV" → c.holds := by
  intro c hc hne
  simp only [hexaTable, List.mem_cons, List.not_mem_nil, or_false] at hc
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hc
  exacts [cell6I, cell6II1, cell6II0, cell6III1, cell6III0, cell6IV1, cell6IV0, cell6V1, cell6V0, cell6VI, cell6VII, cell6VIII, cell6IX, cell6X, cell6XI, cell6XII, cell6XIII, (hne rfl).elim, cell6XV, cell6XVI, cell6XVII, cell6XVIII, cell6XIX, cell6XX, cell6XX0, cell6XXI]

theorem xiv_edges : HexaCell.holds ⟨"6-XIV", goldberg6XIV (-1 / 2), 11, 0⟩ ∧
    ∀ c ∈ hexaTable, c.sym = "6-XIV" → ¬ c.holds := by
  refine ⟨cell6XIV, fun c hc hs => ?_⟩
  simp only [hexaTable, List.mem_cons, List.not_mem_nil, or_false] at hc
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hc
  all_goals first
    | exact absurd hs (by decide)
    | (intro h; have a := cell6XIV.1; have b := h.1; simp only at a b; omega)

theorem iiiA_hull : goldberg6IIIWide 3 2 2 2 (3 / 2) =
    convexHull ℝ (range fun i => (LinearMap.id : Space →ₗ[ℝ] Space) (toSp (qiiiA i))) := by
  rw [goldberg6IIIWide, range_seven]
  congr 1
  simp only [LinearMap.id_apply, qiiiA, toSp_lit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num
  all_goals (ext w; simp only [mem_insert_iff, mem_singleton_iff]; tauto)

theorem iiiB_hull : goldberg6IIIWide 3 2 2 2 3 =
    convexHull ℝ (range fun i => (LinearMap.id : Space →ₗ[ℝ] Space) (toSp (qiiiB i))) := by
  rw [goldberg6IIIWide, range_eight]
  congr 1
  simp only [LinearMap.id_apply, qiiiB, toSp_lit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num
  all_goals (ext w; simp only [mem_insert_iff, mem_singleton_iff]; tauto)

theorem iii_cases : HexaCell.holds ⟨"6-III, k = X/m", goldberg6IIIWide 3 2 2 2 (3 / 2), 11, 0⟩ ∧
    HexaCell.holds ⟨"6-III, k > X/m", goldberg6IIIWide 3 2 2 2 3, 12, 0⟩ :=
  ⟨holds_of_cert _ _ _ _ LinearMap.id toSp inner_toSp_toSp qiiiA fiiiA iiiA_hull (by decide +kernel)
      (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (Or.inl rfl),
    holds_of_cert _ _ _ _ LinearMap.id toSp inner_toSp_toSp qiiiB fiiiB iiiB_hull (by decide +kernel)
      (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (Or.inl rfl)⟩

theorem diag_hull : cubeDiagonalPart =
    convexHull ℝ (range fun i => (LinearMap.id : Space →ₗ[ℝ] Space) (toSp (qdiag4 i))) := by
  have e4 : (range fun i => (LinearMap.id : Space →ₗ[ℝ] Space) (toSp (qdiag4 i))) =
      {!₂[1, 1, 1], !₂[-1, -1, 1], !₂[-1, 1, -1], !₂[1, -1, -1]} := by
    rw [range_four]
    simp only [LinearMap.id_apply, qdiag4, toSp_lit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  rw [e4, cubeDiagonalPart]
  set T : Set Space := {!₂[1, 1, 1], !₂[-1, -1, 1], !₂[-1, 1, -1], !₂[1, -1, -1]}
  apply Subset.antisymm
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    have m : ∀ x ∈ T, x ∈ convexHull ℝ T := fun x hx => subset_convexHull ℝ T hx
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact m _ (by simp [T])
    · exact m _ (by simp [T])
    · exact m _ (by simp [T])
    · exact m _ (by simp [T])
    · have h1 := convex_convexHull ℝ T (m !₂[1, 1, 1] (by simp [T])) (m !₂[-1, -1, 1] (by simp [T]))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have h2 := convex_convexHull ℝ T (m !₂[-1, 1, -1] (by simp [T])) (m !₂[1, -1, -1] (by simp [T]))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have h3 := convex_convexHull ℝ T h1 h2
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      convert h3 using 1
      ext j; fin_cases j <;> simp <;> norm_num
  · exact convexHull_mono (by intro x hx; simp only [T, mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto)

theorem diag_faces : (cubeDiagonalPart.extremePoints ℝ).ncard = 4 ∧ faceNum cubeDiagonalPart 2 = 6 ∧
    ∑ k ∈ Finset.Icc 3 8, faceNum cubeDiagonalPart k = 4 := by
  have hok : allOK qdiag4 (allBools 4) fdiag4 = true := by decide +kernel
  have hv : ∀ i : Fin 4, (findC (allBools 4) fdiag4 (keyOf {i})).isYes = true := by decide +kernel
  have hc := fun k hk => faceNum_cert LinearMap.id toSp inner_toSp_toSp qdiag4 fdiag4 hok hv k hk
  rw [diag_hull]
  refine ⟨vertices_cert _ _ inner_toSp_toSp qdiag4 fdiag4 hok hv, by rw [hc 2 (by norm_num)]; decide +kernel, ?_⟩
  rw [Finset.sum_congr rfl fun k hk => hc k (by simp only [Finset.mem_Icc] at hk; omega)]
  decide +kernel

theorem to_hull : truncOctPart =
    convexHull ℝ (range fun i => (LinearMap.id : Space →ₗ[ℝ] Space) (toSp (qto6 i))) := by
  rw [truncOctPart, range_five]
  congr 1
  simp only [LinearMap.id_apply, qto6, toSp_lit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

theorem to_edges : HexaCell.holds ⟨"§6", truncOctPart, 9, 0⟩ ∧ ¬ HexaCell.holds ⟨"§6", truncOctPart, 12, 0⟩ := by
  have h9 : HexaCell.holds ⟨"§6", truncOctPart, 9, 0⟩ :=
    holds_of_cert _ _ _ _ LinearMap.id toSp inner_toSp_toSp qto6 fto6 to_hull (by decide +kernel)
      (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (Or.inl rfl)
  refine ⟨h9, fun h => ?_⟩
  have a := h9.1
  have b := h.1
  simp only at a b
  omega

namespace Prop6

theorem goldberg6I_direct :
    ¬ Achiral (goldberg6I 4 5 3 1 2 1 1 3) ∧ FillsSpaceDirect (goldberg6I 4 5 3 1 2 1 1 3) :=
  ⟨g6I_rep_chiral, g6I_rep_direct⟩

theorem goldberg6III1_direct :
    ¬ Achiral (goldberg6III1 3 2 2 2 (1 / 2)) ∧ FillsSpaceDirect (goldberg6III1 3 2 2 2 (1 / 2)) :=
  ⟨g6III1_rep_chiral, g6III1_rep_direct⟩

theorem goldberg6III0_direct :
    ¬ Achiral (goldberg6III0 3 2 2 2) ∧ FillsSpaceDirect (goldberg6III0 3 2 2 2) :=
  ⟨g6III0_rep_chiral, g6III0_rep_direct⟩

theorem goldberg6IV1_direct :
    ¬ Achiral (goldberg6IV1 (1 / 2) (1 / 4) 2) ∧ FillsSpaceDirect (goldberg6IV1 (1 / 2) (1 / 4) 2) :=
  ⟨g6IV1_rep_chiral, g6IV1_rep_direct⟩

theorem goldberg6IV0_direct :
    ¬ Achiral (goldberg6IV0 (1 / 2) (1 / 4)) ∧ FillsSpaceDirect (goldberg6IV0 (1 / 2) (1 / 4)) :=
  ⟨g6IV0_rep_chiral, g6IV0_rep_direct⟩

theorem goldberg6X_direct :
    ¬ Achiral (goldberg6X 2 0 (1 / 3)) ∧ FillsSpaceDirect (goldberg6X 2 0 (1 / 3)) :=
  ⟨g6X_rep_chiral, g6X_rep_direct⟩

theorem goldberg6XV_direct :
    ¬ Achiral (goldberg6XV (1 / 2) 1 3) ∧ FillsSpaceDirect (goldberg6XV (1 / 2) 1 3) :=
  ⟨g6XV_rep_chiral, g6XV_rep_direct⟩

theorem goldberg6XVIII_direct :
    ¬ Achiral (goldberg6XVIII 1 1 1 3 0) ∧ FillsSpaceDirect (goldberg6XVIII 1 1 1 3 0) :=
  ⟨g6XVIII_rep_chiral, g6XVIII_rep_direct⟩

theorem goldberg6XIX_direct :
    ¬ Achiral (goldberg6XIX 1 2 2 0 (1 / 2)) ∧ FillsSpaceDirect (goldberg6XIX 1 2 2 0 (1 / 2)) :=
  ⟨g6XIX_rep_chiral, g6XIX_rep_direct⟩

theorem goldberg6XVII_direct :
    ¬ Achiral (goldberg6XVII 1) ∧ ∀ t : ℝ, 0 < t → FillsSpaceDirect (goldberg6XVII t) :=
  ⟨g6XVII_rep_chiral, fun _ ht => g6XVII_direct ht⟩

theorem goldberg6II1_direct (p q s h : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (hh : 2 * (s * p) < h) :
    Achiral (goldberg6II1 p q s h) ∧ FillsSpaceDirect (goldberg6II1 p q s h) :=
  ⟨g6II1_achiral p q s h, achiral_direct (goldberg6II1_fillsSpace p q s h hp hq hs hh) (g6II1_achiral p q s h)⟩

theorem goldberg6II0_direct (p q s : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    Achiral (goldberg6II0 p q s) ∧ FillsSpaceDirect (goldberg6II0 p q s) :=
  ⟨g6II0_achiral p q s, achiral_direct (goldberg6II0_fillsSpace p q s hp hq hs) (g6II0_achiral p q s)⟩

theorem goldberg6V1_direct (α β t : ℝ) (ht : |α| + |β| < t) :
    Achiral (goldberg6V1 α β t) ∧ FillsSpaceDirect (goldberg6V1 α β t) :=
  ⟨g6V1_achiral α β t, achiral_direct (goldberg6V1_fillsSpace α β t ht) (g6V1_achiral α β t)⟩

theorem goldberg6V0_direct (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    Achiral (goldberg6V0 α β) ∧ FillsSpaceDirect (goldberg6V0 α β) :=
  ⟨g6V0_achiral α β, achiral_direct (goldberg6V0_fillsSpace α β hα hβ) (g6V0_achiral α β)⟩

theorem goldberg6VI_direct :
    Achiral (goldberg6VI) ∧ FillsSpaceDirect (goldberg6VI) :=
  ⟨g6VI_achiral, achiral_direct (goldberg6VI_fillsSpace) (g6VI_achiral)⟩

theorem goldberg6VII_direct (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    Achiral (goldberg6VII r s) ∧ FillsSpaceDirect (goldberg6VII r s) :=
  ⟨g6VII_achiral r s, achiral_direct (goldberg6VII_fillsSpace r s h1 h2) (g6VII_achiral r s)⟩

theorem goldberg6VIII_direct (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    Achiral (goldberg6VIII r s 1) ∧ FillsSpaceDirect (goldberg6VIII r s 1) :=
  ⟨g6VIII_achiral r s, achiral_direct (goldberg6VIII_fillsSpace h1 h2 one_pos) (g6VIII_achiral r s)⟩

theorem goldberg6IX_direct :
    Achiral (goldberg6IX) ∧ FillsSpaceDirect (goldberg6IX) :=
  ⟨g6IX_achiral, achiral_direct (goldberg6IX_fillsSpace) (g6IX_achiral)⟩

theorem goldberg6XI_direct (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m < 1) :
    Achiral (goldberg6XI m) ∧ FillsSpaceDirect (goldberg6XI m) :=
  ⟨g6XI_achiral m, achiral_direct (goldberg6XI_fillsSpace hm0 hm1) (g6XI_achiral m)⟩

theorem goldberg6XII_direct :
    Achiral (goldberg6XII) ∧ FillsSpaceDirect (goldberg6XII) :=
  ⟨g6XII_achiral, achiral_direct (goldberg6XII_fillsSpace) (g6XII_achiral)⟩

theorem goldberg6XIII_direct :
    Achiral (goldberg6XIII) ∧ FillsSpaceDirect (goldberg6XIII) :=
  ⟨g6XIII_achiral, achiral_direct (goldberg6XIII_fillsSpace) (g6XIII_achiral)⟩

theorem goldberg6XIV_direct :
    Achiral (goldberg6XIV (-1 / 2)) ∧ FillsSpaceDirect (goldberg6XIV (-1 / 2)) :=
  ⟨g6XIV_achiral, achiral_direct (goldberg6XIV_fillsSpace (by norm_num) (by norm_num)) (g6XIV_achiral)⟩

theorem goldberg6XVI_direct :
    Achiral (goldberg6XVI) ∧ FillsSpaceDirect (goldberg6XVI) :=
  ⟨g6XVI_achiral, achiral_direct (goldberg6XVI_fillsSpace) (g6XVI_achiral)⟩

theorem goldberg6XX_direct :
    Achiral (goldberg6XX) ∧ FillsSpaceDirect (goldberg6XX) :=
  ⟨g6XX_achiral, achiral_direct (goldberg6XX_fillsSpace) (g6XX_achiral)⟩

theorem goldberg6XX0_direct (lam : ℝ) (hl : 0 < lam) :
    Achiral (goldberg6XX0 lam) ∧ FillsSpaceDirect (goldberg6XX0 lam) :=
  ⟨g6XX0_achiral lam, achiral_direct (goldberg6XX0_fillsSpace lam hl) (g6XX0_achiral lam)⟩

theorem goldberg6XXI_direct (lam : ℝ) (hl : 0 < lam) :
    Achiral (goldberg6XXI lam) ∧ FillsSpaceDirect (goldberg6XXI lam) :=
  ⟨g6XXI_achiral lam, achiral_direct (goldberg6XXI_fillsSpace lam hl) (g6XXI_achiral lam)⟩

theorem goldberg_table :
    ∀ c ∈ hexaTable, c.sym ≠ "6-XIV" → c.holds :=
  table_holds

theorem goldberg6XIV_edges :
    HexaCell.holds ⟨"6-XIV", goldberg6XIV (-1 / 2), 11, 0⟩ ∧
      ∀ c ∈ hexaTable, c.sym = "6-XIV" → ¬ c.holds :=
  xiv_edges

theorem goldberg6III_cases :
    HexaCell.holds ⟨"6-III, k = X/m", goldberg6IIIWide 3 2 2 2 (3 / 2), 11, 0⟩ ∧
      HexaCell.holds ⟨"6-III, k > X/m", goldberg6IIIWide 3 2 2 2 3, 12, 0⟩ :=
  iii_cases

theorem cubeDiagonalPart_faces :
    (cubeDiagonalPart.extremePoints ℝ).ncard = 4 ∧ faceNum cubeDiagonalPart 2 = 6 ∧
      ∑ k ∈ Finset.Icc 3 8, faceNum cubeDiagonalPart k = 4 :=
  diag_faces

theorem truncOctPart_edges :
    HexaCell.holds ⟨"§6", truncOctPart, 9, 0⟩ ∧ ¬ HexaCell.holds ⟨"§6", truncOctPart, 12, 0⟩ :=
  to_edges

end Prop6

end GoldbergRevisited
