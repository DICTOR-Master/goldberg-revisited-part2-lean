module

public import GoldbergRevisited.Transfer

@[expose] public section

/-!
# The cuts of a rhombohedron about its 3-fold axis: which positions give hexahedra

M. Goldberg, On the space-filling hexahedra, Geom. Dedicata 6 (1977) §4 (6-VII, 6-VIII) and §7 (6-XIII, 6-XIV): the
rhombohedron with edge vectors `(r, s, s)`, `(s, r, s)`, `(s, s, r)` at its 3-fold vertex `0` is halved by the plane
through its centre perpendicular to the 3-fold axis, and the half is cut by three half-planes through the axis at
120 degrees. In the edge basis the half is `0 ≤ x, y, z ≤ 1`, `x + y + z ≤ 3/2`; the first half-plane runs along
`d = (1, a, -1 - a)`, the second along its turn `(-1 - a, 1, a)`, and the part between them is `cutPiece a`.
The first half-plane crosses the interior of the small triangle `x = 1`, `y + z ≤ 1/2` exactly for `-1 < a < 0`
(it passes through the edge `(1, 0, 0)` at the 3-fold vertex for `a = -1/2`), and crosses no small triangle for
`a > 0`.

`IsInter k P`: `P` is the intersection of `k` closed half-spaces (trivial ones allowed), so a convex polyhedron
with at most `k` faces is `IsInter k`, and one with exactly `k` faces is `IsInter k` and not `IsInter (k - 1)`.

* `not_isInter_of_witness`: a set cut out by `m` inequalities, each of which is attained at a point where all the
  others are strict, is not the intersection of fewer than `m` half-spaces.
* `cutPiece_isInter_six_iff`: for `-1 < a < 0`, `cutPiece a` is the intersection of six half-spaces only for
  `a = -1/2`; `cutPiece_cut_seven`: it is the intersection of seven; `cutPiece_mid`: at `a = -1/2` six and not five.
* `cutPiece_noncut`: for `a > 0` six and not five.
* `isInter_image_iff`, `rhombPiece_*`: the same in every trigonal rhombohedron (the circulant map `circE r s`).
-/

namespace GoldbergRevisited

open Set

/-- the functional `p ↦ n · p` -/
def dot3 (n : Fin 3 → ℝ) (p : Space) : ℝ := n 0 * p 0 + n 1 * p 1 + n 2 * p 2

/-- `n · n` -/
def sq3 (n : Fin 3 → ℝ) : ℝ := n 0 * n 0 + n 1 * n 1 + n 2 * n 2

/-- a coefficient vector as a point of space -/
noncomputable def vec (n : Fin 3 → ℝ) : Space := WithLp.toLp 2 n

theorem vec_apply (n : Fin 3 → ℝ) (i : Fin 3) : vec n i = n i := rfl

theorem dot3_step (n : Fin 3 → ℝ) (p x : Space) (t : ℝ) : dot3 n (p + t • x) = dot3 n p + t * dot3 n x := by
  simp only [dot3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem dot3_self (n : Fin 3 → ℝ) : dot3 n (vec n) = sq3 n := by
  simp only [dot3, sq3, vec_apply]

theorem dot3_half (n : Fin 3 → ℝ) (u v : Space) : dot3 n ((1 / 2 : ℝ) • (u + v)) = (dot3 n u + dot3 n v) / 2 := by
  simp only [dot3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem sq3_zero {n : Fin 3 → ℝ} (h : ¬ 0 < sq3 n) : n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0 := by
  have h' : sq3 n ≤ 0 := not_lt.mp h
  unfold sq3 at h'
  have h0 := mul_self_nonneg (n 0); have h1 := mul_self_nonneg (n 1); have h2 := mul_self_nonneg (n 2)
  exact ⟨mul_self_eq_zero.mp (by linarith), mul_self_eq_zero.mp (by linarith), mul_self_eq_zero.mp (by linarith)⟩

/-- finitely many strict inequalities survive a small step -/
theorem small_step {ι : Type} [Fintype ι] (x y : ι → ℝ) (hx : ∀ i, x i < 0) : ∃ t > 0, ∀ i, x i + t * y i ≤ 0 := by
  have hterm : ∀ i, 0 ≤ |y i| / (-x i) := fun i => div_nonneg (abs_nonneg _) (by linarith [hx i])
  have hS0 : 0 ≤ ∑ i, |y i| / (-x i) := Finset.sum_nonneg (fun i _ => hterm i)
  have hS1 : 0 < 1 + ∑ i, |y i| / (-x i) := by linarith
  refine ⟨(1 + ∑ i, |y i| / (-x i))⁻¹, inv_pos.mpr hS1, fun i => ?_⟩
  have h1 : |y i| / (-x i) ≤ ∑ i, |y i| / (-x i) :=
    Finset.single_le_sum (f := fun i => |y i| / (-x i)) (fun j _ => hterm j) (Finset.mem_univ i)
  have hpos : 0 < -x i := by linarith [hx i]
  have h2 : |y i| ≤ (∑ i, |y i| / (-x i)) * (-x i) := by rwa [div_le_iff₀ hpos] at h1
  have hb : y i ≤ (1 + ∑ i, |y i| / (-x i)) * (-x i) := by nlinarith [le_abs_self (y i)]
  have h3 := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hS1.le)
  rw [inv_mul_cancel_left₀ hS1.ne'] at h3
  linarith

/-- `P` is the intersection of `k` closed half-spaces (trivial ones allowed) -/
def IsInter (k : ℕ) (P : Set Space) : Prop :=
  ∃ (n : Fin k → Fin 3 → ℝ) (c : Fin k → ℝ), P = {p | ∀ i, dot3 (n i) p ≤ c i}

/-- **a set cut out by `m` inequalities, each attained at a point where all the others are strict, is not the
intersection of fewer than `m` half-spaces** -/
theorem not_isInter_of_witness {m k : ℕ} (hk : k < m) (N : Fin m → Fin 3 → ℝ) (e : Fin m → ℝ) (q : Fin m → Space)
    (hN : ∀ j, 0 < sq3 (N j)) (hq : ∀ j, dot3 (N j) (q j) = e j) (hs : ∀ j l, l ≠ j → dot3 (N l) (q j) < e l) :
    ¬ IsInter k {p | ∀ j, dot3 (N j) p ≤ e j} := by
  classical
  rintro ⟨n, c, hP⟩
  have hmem : ∀ p, (∀ j, dot3 (N j) p ≤ e j) ↔ ∀ i, dot3 (n i) p ≤ c i := fun p => Set.ext_iff.mp hP p
  have hqP : ∀ j l, dot3 (N l) (q j) ≤ e l := fun j l => by
    by_cases h : l = j
    · subst h; exact (hq l).le
    · exact (hs j l h).le
  -- every `q j` lies on the boundary plane of a non-trivial half-space
  have h1 : ∀ j, ∃ i, 0 < sq3 (n i) ∧ dot3 (n i) (q j) = c i := by
    intro j
    by_contra hcon
    push Not at hcon
    have hin := (hmem (q j)).mp (hqP j)
    have ha : ∀ i, (if 0 < sq3 (n i) then dot3 (n i) (q j) - c i else -1) < 0 := by
      intro i; split_ifs with h
      · exact sub_neg.mpr (lt_of_le_of_ne (hin i) (hcon i h))
      · norm_num
    obtain ⟨t, ht, hts⟩ := small_step _ (fun i => dot3 (n i) (vec (N j))) ha
    have hp : ∀ i, dot3 (n i) (q j + t • vec (N j)) ≤ c i := by
      intro i
      rw [dot3_step]
      by_cases h : 0 < sq3 (n i)
      · have h' := hts i
        simp only [h, ↓reduceIte] at h'
        linarith
      · obtain ⟨z0, z1, z2⟩ := sq3_zero h
        have h' := hin i
        simp only [dot3, z0, z1, z2, zero_mul, add_zero] at h' ⊢
        linarith
    have hj := (hmem _).mpr hp j
    rw [dot3_step, hq j, dot3_self] at hj
    nlinarith [hN j, mul_pos ht (hN j)]
  choose i hi using h1
  obtain ⟨j, j', hne, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt i (by simpa using hk)
  -- the midpoint of the two witnesses is strictly inside every inequality, and on a boundary plane
  have hM : ∀ l, dot3 (N l) ((1 / 2 : ℝ) • (q j + q j')) < e l := by
    intro l
    rw [dot3_half]
    by_cases hl : l = j
    · subst hl
      have e1 := hq l
      have e2 := hs j' l hne
      linarith
    · have e1 := hs j l hl
      have e2 := hqP j' l
      linarith
  have hMi : dot3 (n (i j)) ((1 / 2 : ℝ) • (q j + q j')) = c (i j) := by
    have e2 := (hi j').2
    rw [← hij] at e2
    rw [dot3_half, (hi j).2, e2]; ring
  obtain ⟨t, ht, hts⟩ := small_step (fun l => dot3 (N l) ((1 / 2 : ℝ) • (q j + q j')) - e l)
    (fun l => dot3 (N l) (vec (n (i j)))) (fun l => sub_neg.mpr (hM l))
  have hp : ∀ l, dot3 (N l) ((1 / 2 : ℝ) • (q j + q j') + t • vec (n (i j))) ≤ e l := fun l => by
    rw [dot3_step]
    have h' : dot3 (N l) ((1 / 2 : ℝ) • (q j + q j')) - e l + t * dot3 (N l) (vec (n (i j))) ≤ 0 := hts l
    linarith
  have hfin := (hmem _).mp hp (i j)
  rw [dot3_step, hMi, dot3_self] at hfin
  nlinarith [(hi j).1, mul_pos ht (hi j).1]

/-! ## The part in the edge basis -/

/-- the part of the half rhombohedron between the half-plane along `d = (1, a, -1 - a)` and its turn by 120 degrees,
in the edge basis: the half cube `0 ≤ x, y, z ≤ 1`, `x + y + z ≤ 3/2` between the two half-planes through the axis
`x = y = z` (normals `(1, 1, 1) × d` and its cyclic turn) -/
def cutPiece (a : ℝ) : Set Space :=
  {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ p 0 ≤ 1 ∧ p 1 ≤ 1 ∧ p 2 ≤ 1 ∧ p 0 + p 1 + p 2 ≤ 3 / 2 ∧
    0 ≤ (-1 - 2 * a) * p 0 + (2 + a) * p 1 + (a - 1) * p 2 ∧
    (a - 1) * p 0 + (-1 - 2 * a) * p 1 + (2 + a) * p 2 ≤ 0}

/-- on the wedge, `z` is at most the mean of the coordinates (for `-1 ≤ a ≤ 0`) -/
theorem wedge_z {a x y z : ℝ} (h1 : -1 ≤ a) (h0 : a ≤ 0)
    (hd : 0 ≤ (-1 - 2 * a) * x + (2 + a) * y + (a - 1) * z) (hc : (a - 1) * x + (-1 - 2 * a) * y + (2 + a) * z ≤ 0) :
    2 * z ≤ x + y := by
  have key : (a ^ 2 + a + 1) * (2 * z - x - y) ≤ 0 := by
    nlinarith [mul_nonneg (neg_nonneg.mpr h0) hd, mul_nonneg (show (0 : ℝ) ≤ 1 + a by linarith) (neg_nonneg.mpr hc)]
  have hpos : 0 < a ^ 2 + a + 1 := by nlinarith [sq_nonneg (a + 1 / 2)]
  by_contra hn
  push Not at hn
  nlinarith [mul_pos hpos (show 0 < 2 * z - x - y by linarith)]

/-! ### `-1/2 < a < 0`: seven faces -/

/-- the seven planes for `-1/2 < a < 0`: `x = 0`, `z = 0`, `x = 1`, `y = 1`, `x + y + z = 3/2`, the two half-planes -/
noncomputable def nA (a : ℝ) : Fin 7 → Fin 3 → ℝ :=
  ![![-1, 0, 0], ![0, 0, -1], ![1, 0, 0], ![0, 1, 0], ![1, 1, 1], ![1 + 2 * a, -(2 + a), 1 - a],
    ![a - 1, -1 - 2 * a, 2 + a]]

noncomputable def eA : Fin 7 → ℝ := ![0, 0, 1, 1, 3 / 2, 0, 0]

/-- a point inside each face -/
noncomputable def qA (a : ℝ) : Fin 7 → Space :=
  ![!₂[0, 1 / 2, (1 + 2 * a) / 8], !₂[1 / 2, 1 / 2, 0], !₂[1, (1 + a) / 2, -a / 4], !₂[-a / 2, 1, (1 + a) / 4],
    !₂[2 / 3, 2 / 3, 1 / 6], !₂[5 / 8, 3 / 8 + a / 4, 1 / 8 - a / 4], !₂[1 / 8 - a / 4, 5 / 8, 3 / 8 + a / 4]]

theorem cutPiece_eq_A {a : ℝ} (h1 : -1 / 2 < a) (h0 : a < 0) : cutPiece a = {p | ∀ j, dot3 (nA a j) p ≤ eA j} := by
  ext p
  simp only [cutPiece, mem_ofPred_eq]
  constructor
  · rintro ⟨hx0, hy0, hz0, hx1, hy1, hz1, hs, hd, hc⟩ j
    fin_cases j <;> simp [dot3, nA, eA] <;> linarith
  · intro h
    have g0 := h 0; have g1 := h 1; have g2 := h 2; have g3 := h 3; have g4 := h 4; have g5 := h 5; have g6 := h 6
    simp [dot3, nA, eA] at g0 g1 g2 g3 g4 g5 g6
    have hd : 0 ≤ (-1 - 2 * a) * p 0 + (2 + a) * p 1 + (a - 1) * p 2 := by linarith
    have hc : (a - 1) * p 0 + (-1 - 2 * a) * p 1 + (2 + a) * p 2 ≤ 0 := by linarith
    have hy : 0 ≤ p 1 := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 + 2 * a by linarith) g0, mul_nonneg (show (0 : ℝ) ≤ 1 - a by linarith) g1,
        show (0 : ℝ) < 2 + a by linarith]
    have hz := wedge_z (by linarith) h0.le hd hc
    exact ⟨by linarith, hy, by linarith, by linarith, by linarith, by linarith, by linarith, hd, hc⟩

theorem cutPiece_A {a : ℝ} (h1 : -1 / 2 < a) (h0 : a < 0) : IsInter 7 (cutPiece a) ∧ ¬ IsInter 6 (cutPiece a) := by
  rw [cutPiece_eq_A h1 h0]
  refine ⟨⟨_, _, rfl⟩, not_isInter_of_witness (by norm_num) (nA a) eA (qA a) ?_ ?_ ?_⟩
  · intro j
    fin_cases j <;> simp [sq3, nA] <;> nlinarith [sq_nonneg (a + 1 / 2)]
  · intro j
    fin_cases j <;> simp [dot3, nA, eA, qA] <;> ring
  · intro j l hl
    fin_cases j <;> fin_cases l <;>
      first
      | exact absurd rfl hl
      | (simp [dot3, nA, eA, qA] <;> nlinarith [sq_nonneg (a + 1 / 2), sq_nonneg a, h1, h0])

/-! ### `-1 < a < -1/2`: seven faces (the mirror image) -/

/-- the seven planes for `-1 < a < -1/2`: `y = 0`, `z = 0`, `x = 1`, `y = 1`, `x + y + z = 3/2`, the two half-planes -/
noncomputable def nB (a : ℝ) : Fin 7 → Fin 3 → ℝ :=
  ![![0, -1, 0], ![0, 0, -1], ![1, 0, 0], ![0, 1, 0], ![1, 1, 1], ![1 + 2 * a, -(2 + a), 1 - a],
    ![a - 1, -1 - 2 * a, 2 + a]]

noncomputable def qB (a : ℝ) : Fin 7 → Space :=
  ![!₂[1 / 2, 0, -(1 + 2 * a) / 8], !₂[1 / 2, 1 / 2, 0], !₂[1, (1 + a) / 2, -a / 4], !₂[-a / 2, 1, (1 + a) / 4],
    !₂[2 / 3, 2 / 3, 1 / 6], !₂[5 / 8, 3 / 8 + a / 4, 1 / 8 - a / 4], !₂[1 / 8 - a / 4, 5 / 8, 3 / 8 + a / 4]]

theorem cutPiece_eq_B {a : ℝ} (h1 : -1 < a) (h0 : a < -1 / 2) : cutPiece a = {p | ∀ j, dot3 (nB a j) p ≤ eA j} := by
  ext p
  simp only [cutPiece, mem_ofPred_eq]
  constructor
  · rintro ⟨hx0, hy0, hz0, hx1, hy1, hz1, hs, hd, hc⟩ j
    fin_cases j <;> simp [dot3, nB, eA] <;> linarith
  · intro h
    have g0 := h 0; have g1 := h 1; have g2 := h 2; have g3 := h 3; have g4 := h 4; have g5 := h 5; have g6 := h 6
    simp [dot3, nB, eA] at g0 g1 g2 g3 g4 g5 g6
    have hd : 0 ≤ (-1 - 2 * a) * p 0 + (2 + a) * p 1 + (a - 1) * p 2 := by linarith
    have hc : (a - 1) * p 0 + (-1 - 2 * a) * p 1 + (2 + a) * p 2 ≤ 0 := by linarith
    have hx : 0 ≤ p 0 := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ -(1 + 2 * a) by linarith) g0, mul_nonneg (show (0 : ℝ) ≤ 2 + a by linarith) g1,
        show (0 : ℝ) < 1 - a by linarith]
    have hz := wedge_z h1.le (by linarith) hd hc
    exact ⟨hx, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, hd, hc⟩

theorem cutPiece_B {a : ℝ} (h1 : -1 < a) (h0 : a < -1 / 2) : IsInter 7 (cutPiece a) ∧ ¬ IsInter 6 (cutPiece a) := by
  rw [cutPiece_eq_B h1 h0]
  refine ⟨⟨_, _, rfl⟩, not_isInter_of_witness (by norm_num) (nB a) eA (qB a) ?_ ?_ ?_⟩
  · intro j
    fin_cases j <;> simp [sq3, nB] <;> nlinarith [sq_nonneg (a + 1 / 2)]
  · intro j
    fin_cases j <;> simp [dot3, nB, eA, qB] <;> ring
  · intro j l hl
    fin_cases j <;> fin_cases l <;>
      first
      | exact absurd rfl hl
      | (simp [dot3, nB, eA, qB] <;> nlinarith [sq_nonneg (a + 1 / 2), sq_nonneg a, h1, h0])

/-! ### `a = -1/2` (the half-planes through the edges at the 3-fold vertex): six faces -/

/-- the six planes at `a = -1/2`: `z = 0`, `x = 1`, `y = 1`, `x + y + z = 3/2`, the two half-planes -/
noncomputable def nM : Fin 6 → Fin 3 → ℝ :=
  ![![0, 0, -1], ![1, 0, 0], ![0, 1, 0], ![1, 1, 1], ![0, -(3 / 2), 3 / 2], ![-(3 / 2), 0, 3 / 2]]

noncomputable def eM : Fin 6 → ℝ := ![0, 1, 1, 3 / 2, 0, 0]

noncomputable def qM : Fin 6 → Space :=
  ![!₂[1 / 2, 1 / 2, 0], !₂[1, 1 / 4, 1 / 8], !₂[1 / 4, 1, 1 / 8], !₂[2 / 3, 2 / 3, 1 / 6], !₂[5 / 8, 1 / 4, 1 / 4],
    !₂[1 / 4, 5 / 8, 1 / 4]]

theorem cutPiece_eq_M : cutPiece (-1 / 2) = {p | ∀ j, dot3 (nM j) p ≤ eM j} := by
  ext p
  simp only [cutPiece, mem_ofPred_eq]
  constructor
  · rintro ⟨hx0, hy0, hz0, hx1, hy1, hz1, hs, hd, hc⟩ j
    fin_cases j <;> simp [dot3, nM, eM] <;> linarith
  · intro h
    have g0 := h 0; have g1 := h 1; have g2 := h 2; have g3 := h 3; have g4 := h 4; have g5 := h 5
    simp [dot3, nM, eM] at g0 g1 g2 g3 g4 g5
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith⟩

/-- **at `a = -1/2` the part has exactly six faces** -/
theorem cutPiece_mid : IsInter 6 (cutPiece (-1 / 2)) ∧ ¬ IsInter 5 (cutPiece (-1 / 2)) := by
  rw [cutPiece_eq_M]
  refine ⟨⟨_, _, rfl⟩, not_isInter_of_witness (by norm_num) nM eM qM ?_ ?_ ?_⟩
  · intro j
    fin_cases j <;> norm_num [sq3, nM]
  · intro j
    fin_cases j <;> norm_num [dot3, nM, eM, qM]
  · intro j l hl
    fin_cases j <;> fin_cases l <;>
      first
      | exact absurd rfl hl
      | norm_num [dot3, nM, eM, qM]

/-! ### `a > 0` (the half-planes do not cut the small triangles): six faces -/

/-- the six planes for `a > 0`: `x = 0`, `z = 0`, `y = 1`, `x + y + z = 3/2`, the two half-planes -/
noncomputable def nC (a : ℝ) : Fin 6 → Fin 3 → ℝ :=
  ![![-1, 0, 0], ![0, 0, -1], ![0, 1, 0], ![1, 1, 1], ![1 + 2 * a, -(2 + a), 1 - a], ![a - 1, -1 - 2 * a, 2 + a]]

noncomputable def eC : Fin 6 → ℝ := ![0, 0, 1, 3 / 2, 0, 0]

noncomputable def qC (a : ℝ) : Fin 6 → Space :=
  ![!₂[0, 1 / 2, 1 / 8], !₂[1 / 4, 1 / 2, 0], !₂[1 / 8, 1, 1 / 8], !₂[3 / 8, 3 / 4, 3 / 8],
    !₂[(3 + 2 * a) / (8 * (1 + a)), (2 + 3 * a) / (8 * (1 + a)), 1 / 8],
    !₂[1 / 8, (3 + 2 * a) / (8 * (1 + a)), (2 + 3 * a) / (8 * (1 + a))]]

theorem cutPiece_eq_C {a : ℝ} (h0 : 0 < a) : cutPiece a = {p | ∀ j, dot3 (nC a j) p ≤ eC j} := by
  ext p
  simp only [cutPiece, mem_ofPred_eq]
  constructor
  · rintro ⟨hx0, hy0, hz0, hx1, hy1, hz1, hs, hd, hc⟩ j
    fin_cases j <;> simp [dot3, nC, eC] <;> linarith
  · intro h
    have g0 := h 0; have g1 := h 1; have g2 := h 2; have g3 := h 3; have g4 := h 4; have g5 := h 5
    simp [dot3, nC, eC] at g0 g1 g2 g3 g4 g5
    have hd : 0 ≤ (-1 - 2 * a) * p 0 + (2 + a) * p 1 + (a - 1) * p 2 := by linarith
    have hc : (a - 1) * p 0 + (-1 - 2 * a) * p 1 + (2 + a) * p 2 ≤ 0 := by linarith
    have ha1 : (0 : ℝ) < 1 + a := by linarith
    have hy : 0 ≤ p 1 := by nlinarith [mul_nonneg h0.le g0, ha1]
    have hx : p 0 ≤ 1 := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 + a by linarith) (show 0 ≤ 3 / 2 - (p 0 + p 1 + p 2) by linarith), ha1]
    have hz : p 2 ≤ 1 := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 + 2 * a by linarith) (show 0 ≤ 3 / 2 - (p 0 + p 1 + p 2) by linarith),
        mul_nonneg h0.le g0, ha1]
    exact ⟨by linarith, hy, by linarith, hx, by linarith, hz, by linarith, hd, hc⟩

/-- **for `a > 0` (the half-planes do not cut the small triangles) the part has exactly six faces** -/
theorem cutPiece_noncut {a : ℝ} (h0 : 0 < a) : IsInter 6 (cutPiece a) ∧ ¬ IsInter 5 (cutPiece a) := by
  rw [cutPiece_eq_C h0]
  have ha1 : (0 : ℝ) < 1 + a := by linarith
  have ha1' : (1 + a : ℝ) ≠ 0 := ha1.ne'
  refine ⟨⟨_, _, rfl⟩, not_isInter_of_witness (by norm_num) (nC a) eC (qC a) ?_ ?_ ?_⟩
  · intro j
    fin_cases j <;> simp [sq3, nC] <;> nlinarith [sq_nonneg (a + 1 / 2)]
  · intro j
    fin_cases j <;> simp [dot3, nC, eC, qC] <;> (field_simp; ring)
  · intro j l hl
    fin_cases j <;> fin_cases l <;>
      first
      | exact absurd rfl hl
      | (simp [dot3, nC, eC, qC] <;>
          first
          | nlinarith [sq_nonneg (a + 1 / 2), sq_nonneg a, h0]
          | (field_simp; nlinarith [sq_nonneg (a + 1 / 2), sq_nonneg a, h0, mul_pos h0 h0]))

/-! ## The scope statement -/

/-- a trivial half-space may be added -/
theorem isInter_succ {k : ℕ} {P : Set Space} (h : IsInter k P) : IsInter (k + 1) P := by
  obtain ⟨n, c, hP⟩ := h
  refine ⟨fun i => if h : i.val < k then n ⟨i.val, h⟩ else 0, fun i => if h : i.val < k then c ⟨i.val, h⟩ else 0, ?_⟩
  rw [hP]
  ext p
  simp only [mem_ofPred_eq]
  constructor
  · intro hp i
    by_cases h : i.val < k
    · simp only [h, ↓reduceDIte]; exact hp ⟨i.val, h⟩
    · simp [h, dot3]
  · intro hp i
    have h2 := hp ⟨i.val, by omega⟩
    simpa [i.isLt] using h2

/-- for a half-plane cutting a small triangle (`-1 < a < 0`) the part is the intersection of seven half-spaces -/
theorem cutPiece_cut_seven {a : ℝ} (h1 : -1 < a) (h0 : a < 0) : IsInter 7 (cutPiece a) := by
  rcases lt_trichotomy a (-1 / 2) with h | h | h
  · exact (cutPiece_B h1 h).1
  · subst h
    exact isInter_succ cutPiece_mid.1
  · exact (cutPiece_A h h0).1

/-- **the scope of the triangle-cutting division**: among the half-plane positions that cut the small triangles
(`-1 < a < 0`), the part has at most six faces only when the half-planes pass through the edges at the 3-fold
vertex (`a = -1/2`); every other such position gives seven faces -/
theorem cutPiece_isInter_six_iff {a : ℝ} (h1 : -1 < a) (h0 : a < 0) : IsInter 6 (cutPiece a) ↔ a = -1 / 2 := by
  constructor
  · intro h6
    rcases lt_trichotomy a (-1 / 2) with h | h | h
    · exact absurd h6 (cutPiece_B h1 h).2
    · exact h
    · exact absurd h6 (cutPiece_A h h0).2
  · rintro rfl
    exact cutPiece_mid.1

/-! ## Every trigonal rhombohedron -/

theorem dot3_circL (n : Fin 3 → ℝ) (r s : ℝ) (p : Space) :
    dot3 n (circL r s p) = dot3 (fun j => (r - s) * n j + s * (n 0 + n 1 + n 2)) p := by
  simp only [dot3, circL_apply]; ring

/-- the circulant map keeps the number of half-spaces -/
theorem isInter_image_iff (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (k : ℕ) (P : Set Space) :
    IsInter k (circE r s h1 h2 '' P) ↔ IsInter k P := by
  constructor
  · rintro ⟨n, c, h⟩
    refine ⟨fun i j => (r - s) * n i j + s * (n i 0 + n i 1 + n i 2), c, ?_⟩
    ext p
    rw [← (circE r s h1 h2).injective.mem_set_image, h]
    simp only [mem_ofPred_eq, circE_apply, dot3_circL]
  · rintro ⟨n, c, h⟩
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w * (r + 2 * s) = s := ⟨s / (r + 2 * s), div_mul_cancel₀ s h2⟩
    refine ⟨fun i j => (n i j - w * (n i 0 + n i 1 + n i 2)) / (r - s), c, ?_⟩
    ext q
    obtain ⟨p, rfl⟩ := (circE r s h1 h2).surjective q
    rw [(circE r s h1 h2).injective.mem_set_image, h]
    simp only [mem_ofPred_eq, circE_apply, dot3, circL_apply]
    have hrs : r - s ≠ 0 := sub_ne_zero.mpr h1
    refine forall_congr' fun i => Eq.to_iff ?_
    congr 1
    field_simp
    linear_combination ((n i 0 + n i 1 + n i 2) * (p 0 + p 1 + p 2)) * hw

/-- the part in the rhombohedron with edge vectors `(r, s, s)`, `(s, r, s)`, `(s, s, r)` -/
noncomputable def rhombPiece (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (a : ℝ) : Set Space :=
  circE r s h1 h2 '' cutPiece a

/-- **in every trigonal rhombohedron, among the positions cutting the small triangles the part has at most six
faces only for `a = -1/2`** (6-VII; with `r, s = -1, 1`, 6-XIII) -/
theorem rhombPiece_isInter_six_iff (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) {a : ℝ} (ha1 : -1 < a) (ha0 : a < 0) :
    IsInter 6 (rhombPiece r s h1 h2 a) ↔ a = -1 / 2 := by
  rw [rhombPiece, isInter_image_iff, cutPiece_isInter_six_iff ha1 ha0]

/-- every position cutting the small triangles gives at most seven faces -/
theorem rhombPiece_cut_seven (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) {a : ℝ} (ha1 : -1 < a) (ha0 : a < 0) :
    IsInter 7 (rhombPiece r s h1 h2 a) := by
  rw [rhombPiece, isInter_image_iff]; exact cutPiece_cut_seven ha1 ha0

/-- at `a = -1/2` exactly six faces -/
theorem rhombPiece_mid (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    IsInter 6 (rhombPiece r s h1 h2 (-1 / 2)) ∧ ¬ IsInter 5 (rhombPiece r s h1 h2 (-1 / 2)) := by
  rw [rhombPiece, isInter_image_iff, isInter_image_iff]; exact cutPiece_mid

/-- for `a > 0` (no small triangle cut; 6-VIII, and with `r, s = -1, 1`, 6-XIV) exactly six faces -/
theorem rhombPiece_noncut (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) {a : ℝ} (ha : 0 < a) :
    IsInter 6 (rhombPiece r s h1 h2 a) ∧ ¬ IsInter 5 (rhombPiece r s h1 h2 a) := by
  rw [rhombPiece, isInter_image_iff, isInter_image_iff]; exact cutPiece_noncut ha

end GoldbergRevisited

#print axioms GoldbergRevisited.not_isInter_of_witness
#print axioms GoldbergRevisited.cutPiece_isInter_six_iff
#print axioms GoldbergRevisited.cutPiece_cut_seven
#print axioms GoldbergRevisited.cutPiece_mid
#print axioms GoldbergRevisited.cutPiece_noncut
#print axioms GoldbergRevisited.rhombPiece_isInter_six_iff
#print axioms GoldbergRevisited.rhombPiece_cut_seven
#print axioms GoldbergRevisited.rhombPiece_mid
#print axioms GoldbergRevisited.rhombPiece_noncut
