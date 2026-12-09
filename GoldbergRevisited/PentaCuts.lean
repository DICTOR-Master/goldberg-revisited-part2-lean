module

public import GoldbergRevisited.TruncPrism
public import GoldbergRevisited.Statement
public import GoldbergRevisited.Penta5V

@[expose] public section

/-!
# Goldberg's 5-IX, 5-X and 5-VI-1: halves of pieces that fill space (every member)

Each piece is the lower half `tp O d u v` of a truncated prism `tp O d u w` that is already known to fill space,
and a half-turn carries the lower half onto the upper half `tp O d v w`; `tp_split_fillsSpace` then gives the
tiling (Goldberg's own constructions, 1972, Table II).

* **5-IX** (`0 ≤ a ≤ 2`): the centre pyramid of the cube `[-1, 1]³` over the face `z = -1` (5-III with
  `r, s = 2, 0`, translated by `(-1, -1, -1)`) is the truncated prism over the triangle `(-1, -1, -1)`,
  `(1, -1, -1)`, `0` with lateral direction `(0, 1, 0)` and heights `0` and `(2, 2, 0)` (the apex is a lateral edge
  of length zero). The cut through apex and altitude is at the heights `(2 - a, a, 0)`. The half-turn about the
  `z`-axis exchanges the halves.
* **5-X** (`0 ≤ t ≤ 1`): the pyramid 5-IV with `r, s = -1, 1` is the truncated prism over `(0, 2, 0)`,
  `(1, 1, -1)`, `0` with lateral direction `(1, -1, 1)` and heights `0` and `(1, 1, 0)`; the cut is at
  `(1 - t, t, 0)`. The half-turn about the altitude (direction `(1, 1, 0)`) exchanges the halves.
* **5-VI-1** (`-1 ≤ k ≤ 1`; `k = ±1` is 5-VI-0): 5-V is the truncated prism over `(-1, 0, 0)`,
  `(-1/2, 1/2, 1/2)`, `(-1/2, -1/2, 1/2)` with lateral direction `(1, 0, 0)` and heights `0` and `(2, 1, 1)`; the
  cut `x = k y` is at `(1, (1 + k)/2, (1 - k)/2)`. The half-turn about the `z`-axis exchanges the halves.
-/

namespace GoldbergRevisited

open Set

/-- the half-turn about the `z`-axis -/
def halfTurnZ : Fin 3 → Fin 3 → ℝ := ![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]]

theorem halfTurnZ_ortho : OrthoR halfTurnZ := by
  simp only [OrthoR, halfTurnZ]; norm_num

/-! ## 5-IX -/

def o9 : Fin 3 → Space := ![!₂[-1, -1, -1], !₂[1, -1, -1], !₂[0, 0, 0]]
def d9 : Space := !₂[0, 1, 0]
def u9 : Fin 3 → ℝ := ![0, 0, 0]
def v9 (a : ℝ) : Fin 3 → ℝ := ![2 - a, a, 0]
def w9 : Fin 3 → ℝ := ![2, 2, 0]

theorem o9_det : rdet (o9 1 - o9 0) (o9 2 - o9 0) d9 ≠ 0 := by
  norm_num [rdet, o9, d9]

theorem g5IX_eq (a : ℝ) : goldberg5IX a = tp o9 d9 u9 (v9 a) := by
  symm
  apply tp_eq_hull
  intro z
  have c0 : o9 0 + u9 0 • d9 = !₂[-1, -1, -1] := by ext j; fin_cases j <;> simp [o9, u9, d9]
  have c1 : o9 1 + u9 1 • d9 = !₂[1, -1, -1] := by ext j; fin_cases j <;> simp [o9, u9, d9]
  have c2 : o9 2 + u9 2 • d9 = !₂[0, 0, 0] := by ext j; fin_cases j <;> simp [o9, u9, d9]
  have c3 : o9 0 + v9 a 0 • d9 = !₂[-1, 1 - a, -1] := by ext j; fin_cases j <;> simp [o9, v9, d9] <;> ring
  have c4 : o9 1 + v9 a 1 • d9 = !₂[1, a - 1, -1] := by ext j; fin_cases j <;> simp [o9, v9, d9] <;> ring
  have c5 : o9 2 + v9 a 2 • d9 = !₂[0, 0, 0] := by ext j; fin_cases j <;> simp [o9, v9, d9]
  rw [c0, c1, c2, c3, c4, c5]
  all_goals (simp only [mem_insert_iff, mem_singleton_iff] <;> tauto)

theorem pyr9_eq : (AffineIsometryEquiv.constVAdd ℝ Space !₂[-1, -1, -1]) '' goldberg5III 2 0 =
    tp o9 d9 u9 w9 := by
  rw [goldberg5III, image_hull]
  symm
  apply tp_eq_hull
  intro z
  have c0 : o9 0 + u9 0 • d9 = !₂[-1, -1, -1] := by ext j; fin_cases j <;> simp [o9, u9, d9]
  have c1 : o9 1 + u9 1 • d9 = !₂[1, -1, -1] := by ext j; fin_cases j <;> simp [o9, u9, d9]
  have c2 : o9 2 + u9 2 • d9 = !₂[0, 0, 0] := by ext j; fin_cases j <;> simp [o9, u9, d9]
  have c3 : o9 0 + w9 0 • d9 = !₂[-1, 1, -1] := by ext j; fin_cases j <;> simp [o9, w9, d9] <;> norm_num
  have c4 : o9 1 + w9 1 • d9 = !₂[1, 1, -1] := by ext j; fin_cases j <;> simp [o9, w9, d9] <;> norm_num
  have c5 : o9 2 + w9 2 • d9 = !₂[0, 0, 0] := by ext j; fin_cases j <;> simp [o9, w9, d9]
  have e0 : (AffineIsometryEquiv.constVAdd ℝ Space !₂[-1, -1, -1]) !₂[0, 0, 0] = !₂[-1, -1, -1] := by
    ext j; fin_cases j <;> simp
  have e1 : (AffineIsometryEquiv.constVAdd ℝ Space !₂[-1, -1, -1]) !₂[2, 0, 0] = !₂[1, -1, -1] := by
    ext j; fin_cases j <;> simp <;> norm_num
  have e2 : (AffineIsometryEquiv.constVAdd ℝ Space !₂[-1, -1, -1]) !₂[2 + 0, 2 + 0, 2 * 0] = !₂[1, 1, -1] := by
    ext j; fin_cases j <;> simp <;> norm_num
  have e3 : (AffineIsometryEquiv.constVAdd ℝ Space !₂[-1, -1, -1]) !₂[0, 2, 0] = !₂[-1, 1, -1] := by
    ext j; fin_cases j <;> simp <;> norm_num
  have e4 : (AffineIsometryEquiv.constVAdd ℝ Space !₂[-1, -1, -1])
      !₂[(2 + 2 * 0) / 2, (2 + 2 * 0) / 2, (2 + 2 * 0) / 2] = !₂[0, 0, 0] := by
    ext j; fin_cases j <;> simp <;> norm_num
  simp only [image_insert_eq, image_singleton, e0, e1, e2, e3, e4]
  rw [c0, c1, c2, c3, c4, c5]
  all_goals (simp only [mem_insert_iff, mem_singleton_iff] <;> tauto)

theorem fillsSpace_tp9 : FillsSpace (tp o9 d9 u9 w9) := by
  rw [← pyr9_eq]
  exact fillsSpace_image _ (iiiFamily_fillsSpace 2 0 (by norm_num) (by norm_num))

theorem image_tp9 (a : ℝ) :
    isoR halfTurnZ halfTurnZ_ortho 0 '' tp o9 d9 u9 (v9 a) = tp o9 d9 (v9 a) w9 := by
  rw [image_tp (isoR halfTurnZ halfTurnZ_ortho 0) (Equiv.swap 0 1) (u' := w9) (v' := v9 a), tp_comm]
  · intro i
    fin_cases i <;> (ext j; fin_cases j <;> simp [isoR_coord, halfTurnZ, o9, u9, w9, d9, Equiv.swap_apply_def] <;> norm_num)
  · intro i
    fin_cases i <;>
      (ext j; fin_cases j <;> simp [isoR_coord, halfTurnZ, o9, v9, d9, Equiv.swap_apply_def] <;> ring)

/-- **5-IX: every member fills space** (`0 ≤ a ≤ 2`; the ends `a = 0, 2` are tetrahedra) -/
theorem g5IX_fillsSpace (a : ℝ) (h0 : 0 ≤ a) (h2 : a ≤ 2) : FillsSpace (goldberg5IX a) := by
  rw [g5IX_eq]
  refine tp_split_fillsSpace o9 d9 o9_det (w := w9) ?_ ?_ fillsSpace_tp9 _ (image_tp9 a)
  · intro i; fin_cases i <;> simp [u9, v9] <;> linarith
  · intro i; fin_cases i <;> simp [v9, w9] <;> linarith

/-! ## 5-X -/

def o10 : Fin 3 → Space := ![!₂[0, 2, 0], !₂[1, 1, -1], !₂[0, 0, 0]]
def d10 : Space := !₂[1, -1, 1]
def v10 (t : ℝ) : Fin 3 → ℝ := ![1 - t, t, 0]
def w10 : Fin 3 → ℝ := ![1, 1, 0]

/-- the half-turn about the line through `0` with direction `(1, 1, 0)` -/
def halfTurn110 : Fin 3 → Fin 3 → ℝ := ![![0, 1, 0], ![1, 0, 0], ![0, 0, -1]]

theorem halfTurn110_ortho : OrthoR halfTurn110 := by
  simp only [OrthoR, halfTurn110]; norm_num

theorem o10_det : rdet (o10 1 - o10 0) (o10 2 - o10 0) d10 ≠ 0 := by
  norm_num [rdet, o10, d10]

theorem g5X_eq (t : ℝ) : goldberg5X t = tp o10 d10 u9 (v10 t) := by
  symm
  apply tp_eq_hull
  intro z
  have c0 : o10 0 + u9 0 • d10 = !₂[0, 2, 0] := by ext j; fin_cases j <;> simp [o10, u9, d10]
  have c1 : o10 1 + u9 1 • d10 = !₂[1, 1, -1] := by ext j; fin_cases j <;> simp [o10, u9, d10]
  have c2 : o10 2 + u9 2 • d10 = !₂[0, 0, 0] := by ext j; fin_cases j <;> simp [o10, u9, d10]
  have c3 : o10 0 + v10 t 0 • d10 = !₂[1 - t, 1 + t, 1 - t] := by
    ext j; fin_cases j <;> simp [o10, v10, d10] <;> ring
  have c4 : o10 1 + v10 t 1 • d10 = !₂[1 + t, 1 - t, t - 1] := by
    ext j; fin_cases j <;> simp [o10, v10, d10] <;> ring
  have c5 : o10 2 + v10 t 2 • d10 = !₂[0, 0, 0] := by ext j; fin_cases j <;> simp [o10, v10, d10]
  rw [c0, c1, c2, c3, c4, c5]
  all_goals (simp only [mem_insert_iff, mem_singleton_iff] <;> tauto)

theorem pyr10_eq : goldberg5IV (-1) 1 = tp o10 d10 u9 w10 := by
  rw [goldberg5IV]
  symm
  apply tp_eq_hull
  intro z
  have c0 : o10 0 + u9 0 • d10 = !₂[0, 2, 0] := by ext j; fin_cases j <;> simp [o10, u9, d10]
  have c1 : o10 1 + u9 1 • d10 = !₂[1, 1, -1] := by ext j; fin_cases j <;> simp [o10, u9, d10]
  have c2 : o10 2 + u9 2 • d10 = !₂[0, 0, 0] := by ext j; fin_cases j <;> simp [o10, u9, d10]
  have c3 : o10 0 + w10 0 • d10 = !₂[1, 1, 1] := by ext j; fin_cases j <;> simp [o10, w10, d10] <;> norm_num
  have c4 : o10 1 + w10 1 • d10 = !₂[2, 0, 0] := by ext j; fin_cases j <;> simp [o10, w10, d10] <;> norm_num
  have c5 : o10 2 + w10 2 • d10 = !₂[0, 0, 0] := by ext j; fin_cases j <;> simp [o10, w10, d10]
  have e1 : (!₂[-1 + 2 * 1, -1 + 2 * 1, -1 + 2 * 1] : Space) = !₂[1, 1, 1] := by norm_num
  have e2 : (!₂[-1 + 1, 2 * 1, -1 + 1] : Space) = !₂[0, 2, 0] := by norm_num
  have e3 : (!₂[1, 1, -1] : Space) = !₂[1, 1, -1] := rfl
  have e4 : (!₂[2 * 1, -1 + 1, -1 + 1] : Space) = !₂[2, 0, 0] := by norm_num
  rw [e1, e2, e4, c0, c1, c2, c3, c4, c5]
  all_goals (simp only [mem_insert_iff, mem_singleton_iff] <;> tauto)

theorem image_tp10 (t : ℝ) :
    isoR halfTurn110 halfTurn110_ortho 0 '' tp o10 d10 u9 (v10 t) = tp o10 d10 (v10 t) w10 := by
  rw [image_tp (isoR halfTurn110 halfTurn110_ortho 0) (Equiv.swap 0 1) (u' := w10) (v' := v10 t), tp_comm]
  · intro i
    fin_cases i <;>
      (ext j; fin_cases j <;> simp [isoR_coord, halfTurn110, o10, u9, w10, d10, Equiv.swap_apply_def] <;> norm_num)
  · intro i
    fin_cases i <;>
      (ext j; fin_cases j <;> simp [isoR_coord, halfTurn110, o10, v10, d10, Equiv.swap_apply_def] <;> ring)

/-- **5-X: every member fills space** (`0 ≤ t ≤ 1`; the ends are tetrahedra) -/
theorem g5X_fillsSpace (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : FillsSpace (goldberg5X t) := by
  rw [g5X_eq]
  have hQ : FillsSpace (tp o10 d10 u9 w10) := by
    rw [← pyr10_eq]; exact ivFamily_fillsSpace (-1) 1 (by norm_num) (by norm_num)
  refine tp_split_fillsSpace o10 d10 o10_det (w := w10) ?_ ?_ hQ _ (image_tp10 t)
  · intro i; fin_cases i <;> simp [u9, v10] <;> linarith
  · intro i; fin_cases i <;> simp [v10, w10] <;> linarith

/-! ## 5-VI-1 -/

noncomputable def o6 : Fin 3 → Space := ![!₂[-1, 0, 0], !₂[-1 / 2, 1 / 2, 1 / 2], !₂[-1 / 2, -1 / 2, 1 / 2]]
def d6 : Space := !₂[1, 0, 0]
noncomputable def v6 (k : ℝ) : Fin 3 → ℝ := ![1, (1 + k) / 2, (1 - k) / 2]
def w6 : Fin 3 → ℝ := ![2, 1, 1]

theorem o6_det : rdet (o6 1 - o6 0) (o6 2 - o6 0) d6 ≠ 0 := by
  norm_num [rdet, o6, d6]

theorem g5VI1_eq (k : ℝ) : goldberg5VI1 k = tp o6 d6 u9 (v6 k) := by
  symm
  apply tp_eq_hull
  intro z
  have c0 : o6 0 + u9 0 • d6 = !₂[-1, 0, 0] := by ext j; fin_cases j <;> simp [o6, u9, d6]
  have c1 : o6 1 + u9 1 • d6 = !₂[-1 / 2, 1 / 2, 1 / 2] := by ext j; fin_cases j <;> simp [o6, u9, d6]
  have c2 : o6 2 + u9 2 • d6 = !₂[-1 / 2, -1 / 2, 1 / 2] := by ext j; fin_cases j <;> simp [o6, u9, d6]
  have c3 : o6 0 + v6 k 0 • d6 = !₂[0, 0, 0] := by ext j; fin_cases j <;> simp [o6, v6, d6]
  have c4 : o6 1 + v6 k 1 • d6 = !₂[k / 2, 1 / 2, 1 / 2] := by
    ext j; fin_cases j <;> simp [o6, v6, d6] <;> ring
  have c5 : o6 2 + v6 k 2 • d6 = !₂[-(k / 2), -1 / 2, 1 / 2] := by
    ext j; fin_cases j <;> simp [o6, v6, d6] <;> ring
  rw [c0, c1, c2, c3, c4, c5]
  all_goals (simp only [mem_insert_iff, mem_singleton_iff] <;> tauto)

theorem g5V_eq : goldberg5V = tp o6 d6 u9 w6 := by
  symm
  apply tp_eq_hull
  intro z
  have c0 : o6 0 + u9 0 • d6 = !₂[-1, 0, 0] := by ext j; fin_cases j <;> simp [o6, u9, d6]
  have c1 : o6 1 + u9 1 • d6 = !₂[-1 / 2, 1 / 2, 1 / 2] := by ext j; fin_cases j <;> simp [o6, u9, d6]
  have c2 : o6 2 + u9 2 • d6 = !₂[-1 / 2, -1 / 2, 1 / 2] := by ext j; fin_cases j <;> simp [o6, u9, d6]
  have c3 : o6 0 + w6 0 • d6 = !₂[1, 0, 0] := by ext j; fin_cases j <;> simp [o6, w6, d6] <;> norm_num
  have c4 : o6 1 + w6 1 • d6 = !₂[1 / 2, 1 / 2, 1 / 2] := by
    ext j; fin_cases j <;> simp [o6, w6, d6] <;> norm_num
  have c5 : o6 2 + w6 2 • d6 = !₂[1 / 2, -1 / 2, 1 / 2] := by
    ext j; fin_cases j <;> simp [o6, w6, d6] <;> norm_num
  rw [c0, c1, c2, c3, c4, c5]
  all_goals (simp only [mem_insert_iff, mem_singleton_iff] <;> tauto)

theorem image_tp6 (k : ℝ) :
    isoR halfTurnZ halfTurnZ_ortho 0 '' tp o6 d6 u9 (v6 k) = tp o6 d6 (v6 k) w6 := by
  rw [image_tp (isoR halfTurnZ halfTurnZ_ortho 0) (Equiv.swap 1 2) (u' := w6) (v' := v6 k), tp_comm]
  · intro i
    fin_cases i <;>
      (ext j; fin_cases j <;> simp [isoR_coord, halfTurnZ, o6, u9, w6, d6, Equiv.swap_apply_def] <;> norm_num)
  · intro i
    fin_cases i <;>
      (ext j; fin_cases j <;> simp [isoR_coord, halfTurnZ, o6, v6, d6, Equiv.swap_apply_def] <;> ring)

/-- **5-VI-1: every member fills space** (`-1 ≤ k ≤ 1`) -/
theorem g5VI1_fillsSpace (k : ℝ) (h0 : -1 ≤ k) (h1 : k ≤ 1) : FillsSpace (goldberg5VI1 k) := by
  rw [g5VI1_eq]
  have hQ : FillsSpace (tp o6 d6 u9 w6) := by rw [← g5V_eq]; exact goldberg5V_fillsSpace'
  refine tp_split_fillsSpace o6 d6 o6_det (w := w6) ?_ ?_ hQ _ (image_tp6 k)
  · intro i; fin_cases i <;> simp [u9, v6] <;> linarith
  · intro i; fin_cases i <;> simp [v6, w6] <;> linarith

end GoldbergRevisited
