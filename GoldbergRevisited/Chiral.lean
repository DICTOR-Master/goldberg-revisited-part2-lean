module

public import GoldbergRevisited.DirectPenta

@[expose] public section

/-!
# Chirality (paper #129, Proposition 4)

A piece is **chiral** when no isometry of determinant `-1` maps it onto itself. The method:

* an affine isometry `σ` with `σ '' P = P` maps extreme points of `P` to extreme points (`extreme_map`); every corner
  of the pieces is an extreme point of their convex hull, shown by a linear functional largest there alone
  (`extreme_of_lin`); so `σ` permutes the corners by some `π`;
* `π` keeps the squared distances between corners, and `σ` multiplies the determinant of three edge vectors by its
  determinant (`rdet_map`), so for determinant `-1` the orientation `det(c π1 - c π0, c π2 - c π0, c π3 - c π0)` is
  the negative of `det(c 1 - c 0, c 2 - c 0, c 3 - c 0)` (`chiral_core`);
* a search over the maps `π`, pruned by the distances, shows that no such `π` exists (`chk5`, `chk6`, decided in the
  kernel).

The corners may depend on one real parameter `t`: every coordinate is a polynomial in `t` with rational coefficients
(a coefficient list, constant first). A polynomial is positive on an interval `lo < t < hi` when the coefficients of
`(1 + s)^m p((lo + hi s)/(1 + s))` are all nonnegative and one is positive (`s = (t - lo)/(hi - t) > 0`; `posI`), and
on `t > 0` when those of `p` are; `nzI` asks this of `p` or `-p`. So the distance comparisons and the orientation test
hold on a whole interval at once, and the representatives of Table 4 are the case of constant polynomials. Pieces of
the equilateral column are handled in the rational frame of `hexL`, with its Gram form.
-/

namespace GoldbergRevisited

open Set

/-! ## Polynomials as coefficient lists -/

/-- polynomials with rational coefficients, constant term first -/
abbrev Pl := List ℚ

/-- sum of polynomials -/
def padd : Pl → Pl → Pl
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: padd p q

/-- a polynomial times a constant -/
def psmul (c : ℚ) (p : Pl) : Pl := p.map (c * ·)

/-- product of polynomials -/
def pmul : Pl → Pl → Pl
  | [], _ => []
  | a :: p, q => padd (psmul a q) (0 :: pmul p q)

/-- difference of polynomials -/
def psub (p q : Pl) : Pl := padd p (psmul (-1) q)

/-- powers -/
def ppow (p : Pl) : ℕ → Pl
  | 0 => [1]
  | n + 1 => pmul p (ppow p n)

/-- evaluation at a real number -/
noncomputable def ev : Pl → ℝ → ℝ
  | [], _ => 0
  | a :: p, t => a + t * ev p t

@[simp] theorem ev_nil (t : ℝ) : ev [] t = 0 := rfl

@[simp] theorem ev_cons (a : ℚ) (p : Pl) (t : ℝ) : ev (a :: p) t = a + t * ev p t := rfl

theorem ev_padd (p q : Pl) (t : ℝ) : ev (padd p q) t = ev p t + ev q t := by
  induction p generalizing q with
  | nil => simp [padd]
  | cons a p ih =>
    cases q with
    | nil => simp [padd]
    | cons b q => simp only [padd, ev_cons, ih, Rat.cast_add]; ring

theorem ev_psmul (c : ℚ) (p : Pl) (t : ℝ) : ev (psmul c p) t = c * ev p t := by
  induction p with
  | nil => simp [psmul]
  | cons a p ih =>
    simp only [psmul, List.map_cons, ev_cons, Rat.cast_mul] at ih ⊢
    rw [ih]; ring

theorem ev_pmul (p q : Pl) (t : ℝ) : ev (pmul p q) t = ev p t * ev q t := by
  induction p with
  | nil => simp [pmul]
  | cons a p ih => simp only [pmul, ev_padd, ev_psmul, ev_cons, ih, Rat.cast_zero]; ring

theorem ev_psub (p q : Pl) (t : ℝ) : ev (psub p q) t = ev p t - ev q t := by
  simp only [psub, ev_padd, ev_psmul]; push_cast; ring

theorem ev_ppow (p : Pl) (n : ℕ) (t : ℝ) : ev (ppow p n) t = ev p t ^ n := by
  induction n with
  | zero => simp [ppow]
  | succ n ih => rw [ppow, ev_pmul, ih, pow_succ]; ring

theorem ev_nonneg {q : Pl} (hq : ∀ x ∈ q, 0 ≤ x) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ ev q s := by
  induction q with
  | nil => simp
  | cons a q ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hq
    simp only [ev_cons]
    have := ih hq.2
    have : (0 : ℝ) ≤ a := by exact_mod_cast hq.1
    positivity

theorem ev_pos {q : Pl} (h0 : ∀ x ∈ q, 0 ≤ x) (h1 : ∃ x ∈ q, 0 < x) {s : ℝ} (hs : 0 < s) : 0 < ev q s := by
  induction q with
  | nil => obtain ⟨x, hx, _⟩ := h1; simp at hx
  | cons a q ih =>
    simp only [List.mem_cons, forall_eq_or_imp, exists_eq_or_imp] at h0 h1
    simp only [ev_cons]
    have ha : (0 : ℝ) ≤ a := by exact_mod_cast h0.1
    rcases h1 with h | h
    · have : (0 : ℝ) < a := by exact_mod_cast h
      have := ev_nonneg h0.2 hs.le
      positivity
    · have := ih h0.2 h
      positivity

/-! ## Signs on an interval -/

/-- an interval of the parameter: `lo < t < hi`, or `t > 0` -/
inductive Iv
  | bnd (lo hi : ℚ)
  | pos

/-- membership of a parameter value -/
def Iv.mem : Iv → ℝ → Prop
  | .bnd lo hi, t => (lo : ℝ) < t ∧ t < hi
  | .pos, t => 0 < t

/-- `(1 + s)^m p((lo + hi s)/(1 + s))`, `m + 1` the length of `p` -/
def trBnd (lo hi : ℚ) : Pl → Pl
  | [] => []
  | c :: p => padd (psmul c (ppow [1, 1] p.length)) (pmul [lo, hi] (trBnd lo hi p))

theorem ev_trB (lo hi : ℚ) (p : Pl) {s t : ℝ} (h : (lo : ℝ) + hi * s = t * (1 + s)) :
    ev (trBnd lo hi p) s * (1 + s) = (1 + s) ^ p.length * ev p t := by
  induction p with
  | nil => simp [trBnd]
  | cons c p ih =>
    simp only [trBnd, ev_padd, ev_psmul, ev_ppow, ev_pmul, ev_cons, ev_nil, List.length_cons]
    have e : ((lo : ℝ) + s * (hi + s * 0)) = t * (1 + s) := by rw [← h]; ring
    rw [e]
    push_cast
    linear_combination (t * (1 + s)) * ih

/-- the polynomial whose coefficients are tested -/
def trI : Iv → Pl → Pl
  | .bnd lo hi, p => trBnd lo hi p
  | .pos, p => p

/-- all coefficients nonnegative and one positive -/
def allPos (q : Pl) : Bool := q.all (0 ≤ ·) && q.any (0 < ·)

/-- `p > 0` on the interval -/
def posI (I : Iv) (p : Pl) : Bool := allPos (trI I p)

/-- `p ≠ 0` on the interval -/
def nzI (I : Iv) (p : Pl) : Bool := posI I p || posI I (psmul (-1) p)

theorem allPos_ev {q : Pl} (h : allPos q = true) {s : ℝ} (hs : 0 < s) : 0 < ev q s := by
  simp only [allPos, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  exact ev_pos h.1 h.2 hs

theorem posI_sound {I : Iv} {p : Pl} (h : posI I p = true) {t : ℝ} (ht : I.mem t) : 0 < ev p t := by
  cases I with
  | pos => exact allPos_ev h ht
  | bnd lo hi =>
    obtain ⟨h1, h2⟩ := ht
    set s := (t - lo) / (hi - t) with hs
    have hd : (0 : ℝ) < hi - t := by linarith
    have spos : 0 < s := div_pos (by linarith) hd
    have key : (lo : ℝ) + hi * s = t * (1 + s) := by rw [hs]; field_simp; ring
    have e := ev_trB lo hi p key
    have := allPos_ev h spos
    have h1s : (0 : ℝ) < 1 + s := by linarith
    have : 0 < (1 + s) ^ p.length * ev p t := by rw [← e]; exact mul_pos this h1s
    exact pos_of_mul_pos_right this (pow_pos h1s _).le

theorem nzI_sound {I : Iv} {p : Pl} (h : nzI I p = true) {t : ℝ} (ht : I.mem t) : ev p t ≠ 0 := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact (posI_sound h ht).ne'
  · have := posI_sound h ht
    rw [ev_psmul] at this
    push_cast at this
    linarith

/-! ## Corners depending on a parameter -/

/-- a vector whose coordinates are polynomials -/
abbrev PV := Fin 3 → Pl

/-- its value at `t` -/
noncomputable def pv (v : PV) (t : ℝ) : Space := WithLp.toLp 2 fun k => ev (v k) t

@[simp] theorem pv_apply (v : PV) (t : ℝ) (k : Fin 3) : pv v t k = ev (v k) t := rfl

/-- difference of vectors -/
def vsub (u v : PV) : PV := fun k => psub (u k) (v k)

theorem pv_vsub (u v : PV) (t : ℝ) : pv (vsub u v) t = pv u t - pv v t := by
  ext k; simp [vsub, ev_psub]

/-- the quadratic form with Gram matrix `G` -/
def qG (G : Fin 3 → Fin 3 → ℚ) (v : PV) : Pl :=
  padd (padd (padd (psmul (G 0 0) (pmul (v 0) (v 0))) (psmul (G 0 1) (pmul (v 0) (v 1))))
      (padd (psmul (G 0 2) (pmul (v 0) (v 2))) (psmul (G 1 0) (pmul (v 1) (v 0)))))
    (padd (padd (psmul (G 1 1) (pmul (v 1) (v 1))) (psmul (G 1 2) (pmul (v 1) (v 2))))
      (padd (psmul (G 2 0) (pmul (v 2) (v 0))) (padd (psmul (G 2 1) (pmul (v 2) (v 1)))
        (psmul (G 2 2) (pmul (v 2) (v 2))))))

/-- the value of the Gram form at a point of space -/
noncomputable def gform (G : Fin 3 → Fin 3 → ℚ) (x : Space) : ℝ := ∑ i, ∑ j, (G i j : ℝ) * x i * x j

theorem ev_qG (G : Fin 3 → Fin 3 → ℚ) (v : PV) (t : ℝ) : ev (qG G v) t = gform G (pv v t) := by
  simp only [qG, ev_padd, ev_psmul, ev_pmul, gform, Fin.sum_univ_three, pv_apply]; ring

/-- the determinant of three vectors -/
def dP (u v w : PV) : Pl :=
  psub (padd (pmul (u 0) (psub (pmul (v 1) (w 2)) (pmul (v 2) (w 1))))
    (pmul (u 2) (psub (pmul (v 0) (w 1)) (pmul (v 1) (w 0)))))
    (pmul (u 1) (psub (pmul (v 0) (w 2)) (pmul (v 2) (w 0))))

theorem ev_dP (u v w : PV) (t : ℝ) : ev (dP u v w) t = rdet (pv u t) (pv v t) (pv w t) := by
  simp only [dP, ev_psub, ev_padd, ev_pmul, rdet, pv_apply]; ring

/-- the linear functional `z ↦ w(t) · z`, its coefficients polynomials in `t` -/
noncomputable def linP (w : PV) (t : ℝ) (z : Space) : ℝ := ev (w 0) t * z 0 + ev (w 1) t * z 1 + ev (w 2) t * z 2

theorem linP_isLinear (w : PV) (t : ℝ) : IsLinearMap ℝ (linP w t) where
  map_add x y := by simp only [linP, PiLp.add_apply]; ring
  map_smul a x := by simp only [linP, PiLp.smul_apply, smul_eq_mul]; ring

/-- the functional on a polynomial vector -/
def lw (w v : PV) : Pl := padd (pmul (w 0) (v 0)) (padd (pmul (w 1) (v 1)) (pmul (w 2) (v 2)))

theorem ev_lw (w v : PV) (t : ℝ) : ev (lw w v) t = linP w t (pv v t) := by
  simp only [lw, ev_padd, ev_pmul, linP, pv_apply]; ring

/-- squared distances between corners -/
def dT {n : ℕ} (G : Fin 3 → Fin 3 → ℚ) (cp : Fin n → PV) (i j : Fin n) : Pl := qG G (vsub (cp i) (cp j))

/-- orientation of four corners -/
def oT {n : ℕ} (cp : Fin n → PV) (a b c d : Fin n) : Pl :=
  dP (vsub (cp b) (cp a)) (vsub (cp c) (cp a)) (vsub (cp d) (cp a))

/-- every corner is the only maximum of a linear functional `w i` on the corners -/
def extI {n : ℕ} (I : Iv) (cp : Fin n → PV) (w : Fin n → PV) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    j == i || posI I (psub (lw (w i) (cp i)) (lw (w i) (cp j)))

/-! ## Isometries, extreme points, determinants -/

theorem rdet_map (L : Space →ₗ[ℝ] Space) (u v w : Space) :
    rdet (L u) (L v) (L w) = LinearMap.det L * rdet u v w := by
  rw [← det_colMap, ← det_colMap, ← LinearMap.det_comp]
  congr 1
  apply LinearMap.ext; intro x
  simp [colMap_apply, map_add, map_smul]

/-- an affine isometry mapping `P` onto itself maps extreme points of `P` to extreme points -/
theorem extreme_map {P : Set Space} (σ : Space ≃ᵃⁱ[ℝ] Space) (hσ : σ '' P = P) {x : Space}
    (hx : x ∈ P.extremePoints ℝ) : σ x ∈ P.extremePoints ℝ := by
  rw [mem_extremePoints] at hx ⊢
  have hback : ∀ y ∈ P, σ.symm y ∈ P := by
    intro y hy; rw [← hσ] at hy; obtain ⟨z, hz, rfl⟩ := hy; simpa using hz
  refine ⟨hσ ▸ mem_image_of_mem σ hx.1, fun y1 hy1 y2 hy2 hseg => ?_⟩
  have himg := image_openSegment ℝ σ.toAffineEquiv.toAffineMap (σ.symm y1) (σ.symm y2)
  simp only [AffineEquiv.coe_toAffineMap, AffineIsometryEquiv.coe_toAffineEquiv,
    AffineIsometryEquiv.apply_symm_apply] at himg
  rw [← himg] at hseg
  obtain ⟨z, hz, hzx⟩ := hseg
  have := σ.injective hzx
  subst this
  obtain ⟨h1, h2⟩ := hx.2 _ (hback y1 hy1) _ (hback y2 hy2) hz
  exact ⟨by rw [← h1]; simp, by rw [← h2]; simp⟩

/-- a point of a finite set where a linear functional is largest, and only there, is an extreme point of the
convex hull (by Krein–Milman, the hull is the closed convex hull of its extreme points) -/
theorem extreme_of_lin {S : Set Space} (hS : S.Finite) {x : Space} (hx : x ∈ S) (f : Space → ℝ)
    (hf : IsLinearMap ℝ f) (h : ∀ y ∈ S, y ≠ x → f y < f x) : x ∈ (convexHull ℝ S).extremePoints ℝ := by
  by_contra hne
  have hext : (convexHull ℝ S).extremePoints ℝ ⊆ S \ {x} := fun y hy =>
    ⟨extremePoints_convexHull_subset hy, fun e => hne (by rw [mem_singleton_iff] at e; exact e ▸ hy)⟩
  have hK := closure_convexHull_extremePoints (hS.isCompact_convexHull ℝ)
    (convex_convexHull ℝ S)
  have h1 : closure (convexHull ℝ ((convexHull ℝ S).extremePoints ℝ)) ⊆ convexHull ℝ (S \ {x}) :=
    closure_minimal (convexHull_mono hext)
      ((hS.subset sdiff_subset).isClosed_convexHull ℝ)
  have h2 : convexHull ℝ (S \ {x}) ⊆ {z | f z < f x} :=
    convexHull_min (fun y hy => h y hy.1 hy.2) (convex_halfSpace_lt hf _)
  have := h2 (h1 (hK.symm ▸ subset_convexHull ℝ S hx))
  exact lt_irrefl (f x) this

/-- **the core**: an isometry of determinant `-1` mapping the piece onto itself permutes the corners, keeping the
squared distances and reversing the orientation -/
theorem chiral_core {n : ℕ} [NeZero n] (I : Iv) {t : ℝ} (ht : I.mem t) (A : Space ≃L[ℝ] Space)
    (hA : 0 < LinearMap.det (A.toLinearEquiv : Space →ₗ[ℝ] Space)) (G : Fin 3 → Fin 3 → ℚ) {κ : ℝ} (hκ : 0 < κ)
    (hG : ∀ x : Space, ‖A x‖ ^ 2 = κ * gform G x) (cp : Fin n → PV) (w : Fin n → PV) (hext : extI I cp w = true)
    (σ : Space ≃ᵃⁱ[ℝ] Space) (hσ : σ '' (A '' convexHull ℝ (range fun i => pv (cp i) t)) =
      A '' convexHull ℝ (range fun i => pv (cp i) t)) (hdet : idet σ = -1) :
    ∃ π : Fin n → Fin n, (∀ i j, ev (dT G cp (π i) (π j)) t = ev (dT G cp i j) t) ∧
      ev (oT cp (π 0) (π 1) (π 2) (π 3)) t = -ev (oT cp 0 1 2 3) t := by
  set S := range fun i => pv (cp i) t with hS
  set P := A '' convexHull ℝ S with hP
  have hEP : P.extremePoints ℝ = A '' (convexHull ℝ S).extremePoints ℝ := (image_extremePoints A _).symm
  have hcorner : ∀ i, A (pv (cp i) t) ∈ P.extremePoints ℝ := by
    intro i
    rw [hEP]
    refine mem_image_of_mem _ (extreme_of_lin (finite_range _) ⟨i, rfl⟩ (linP (w i) t) (linP_isLinear _ _) ?_)
    rintro y ⟨j, rfl⟩ hji
    have hji' : j ≠ i := fun e => hji (by rw [e])
    have h := hext
    simp only [extI, List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true, beq_iff_eq] at h
    rcases h i j with e | e
    · exact absurd e hji'
    · have := posI_sound e ht
      rw [ev_psub, ev_lw, ev_lw] at this
      linarith
  have hmap : ∀ i, ∃ j, σ (A (pv (cp i) t)) = A (pv (cp j) t) := by
    intro i
    have h1 := extreme_map σ hσ (hcorner i)
    rw [hEP] at h1
    obtain ⟨y, hy, hyx⟩ := h1
    obtain ⟨j, rfl⟩ := extremePoints_convexHull_subset hy
    exact ⟨j, hyx.symm⟩
  choose π hπ using hmap
  refine ⟨π, fun i j => ?_, ?_⟩
  · have e1 : ‖A (pv (cp (π i)) t) - A (pv (cp (π j)) t)‖ = ‖A (pv (cp i) t) - A (pv (cp j) t)‖ := by
      rw [← hπ i, ← hπ j, ← dist_eq_norm, ← dist_eq_norm, σ.dist_map]
    rw [← map_sub, ← map_sub, ← pv_vsub, ← pv_vsub] at e1
    have e2 := congrArg (· ^ 2) e1
    simp only [hG] at e2
    simp only [dT, ev_qG]
    exact mul_left_cancel₀ hκ.ne' e2
  · set L := (σ.linearIsometryEquiv.toLinearEquiv : Space →ₗ[ℝ] Space)
    have hL : ∀ x y : Space, σ x - σ y = L (x - y) := by
      intro x y
      have := σ.map_vsub x y
      simpa [L, vsub_eq_sub] using this.symm
    have hdA : ∀ u v w : PV, rdet (A (pv u t)) (A (pv v t)) (A (pv w t)) =
        LinearMap.det (A.toLinearEquiv : Space →ₗ[ℝ] Space) * ev (dP u v w) t := by
      intro u v w
      rw [ev_dP, ← rdet_map]; rfl
    have key : ev (oT cp (π 0) (π 1) (π 2) (π 3)) t * LinearMap.det (A.toLinearEquiv : Space →ₗ[ℝ] Space) =
        -ev (oT cp 0 1 2 3) t * LinearMap.det (A.toLinearEquiv : Space →ₗ[ℝ] Space) := by
      have hv : ∀ k, A (pv (vsub (cp (π k)) (cp (π 0))) t) = L (A (pv (vsub (cp k) (cp 0)) t)) := by
        intro k; rw [pv_vsub, pv_vsub, map_sub, map_sub, ← hπ, ← hπ, hL]
      have e1 := hdA (vsub (cp (π 1)) (cp (π 0))) (vsub (cp (π 2)) (cp (π 0))) (vsub (cp (π 3)) (cp (π 0)))
      rw [hv 1, hv 2, hv 3, rdet_map, hdA] at e1
      have hdL : LinearMap.det L = -1 := hdet
      rw [hdL] at e1
      simp only [oT]
      linarith
    exact mul_right_cancel₀ hA.ne' key

/-! ## The search over corner maps -/

/-- the distance of corners `x, y` differs from that of `i, j` on the whole interval -/
def neD {n : ℕ} (I : Iv) (d : Fin n → Fin n → Pl) (i j x y : Fin n) : Bool := nzI I (psub (d x y) (d i j))

theorem neD_sound {n : ℕ} {I : Iv} {d : Fin n → Fin n → Pl} {i j x y : Fin n} (h : neD I d i j x y = true)
    {t : ℝ} (ht : I.mem t) : ev (d x y) t ≠ ev (d i j) t := by
  have := nzI_sound h ht
  rw [ev_psub] at this
  exact sub_ne_zero.1 this

/-- no map of six corners keeping the distances reverses the orientation -/
def chk6 (I : Iv) (d : Fin 6 → Fin 6 → Pl) (o : Fin 6 → Fin 6 → Fin 6 → Fin 6 → Pl) : Bool :=
  nzI I (o 0 1 2 3) && (List.finRange 6).all fun a => (List.finRange 6).all fun b =>
    neD I d 0 1 a b || (List.finRange 6).all fun c =>
      (neD I d 0 2 a c || neD I d 1 2 b c) || (List.finRange 6).all fun e =>
        (neD I d 0 3 a e || neD I d 1 3 b e || neD I d 2 3 c e) || nzI I (padd (o a b c e) (o 0 1 2 3)) ||
          (List.finRange 6).all fun g =>
            (neD I d 0 4 a g || neD I d 1 4 b g || neD I d 2 4 c g || neD I d 3 4 e g) ||
              (List.finRange 6).all fun k =>
                neD I d 0 5 a k || neD I d 1 5 b k || neD I d 2 5 c k || neD I d 3 5 e k || neD I d 4 5 g k

/-- no map of five corners keeping the distances reverses the orientation -/
def chk5 (I : Iv) (d : Fin 5 → Fin 5 → Pl) (o : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Pl) : Bool :=
  nzI I (o 0 1 2 3) && (List.finRange 5).all fun a => (List.finRange 5).all fun b =>
    neD I d 0 1 a b || (List.finRange 5).all fun c =>
      (neD I d 0 2 a c || neD I d 1 2 b c) || (List.finRange 5).all fun e =>
        (neD I d 0 3 a e || neD I d 1 3 b e || neD I d 2 3 c e) || nzI I (padd (o a b c e) (o 0 1 2 3)) ||
          (List.finRange 5).all fun g =>
            neD I d 0 4 a g || neD I d 1 4 b g || neD I d 2 4 c g || neD I d 3 4 e g

theorem chk6_sound {I : Iv} {d : Fin 6 → Fin 6 → Pl} {o : Fin 6 → Fin 6 → Fin 6 → Fin 6 → Pl}
    (h : chk6 I d o = true) {t : ℝ} (ht : I.mem t) (π : Fin 6 → Fin 6)
    (hd : ∀ i j, ev (d (π i) (π j)) t = ev (d i j) t)
    (ho : ev (o (π 0) (π 1) (π 2) (π 3)) t = -ev (o 0 1 2 3) t) : False := by
  simp only [chk6, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_finRange, forall_const] at h
  obtain ⟨h0, h⟩ := h
  have N : ∀ {i j x y : Fin 6}, neD I d i j x y = true → π i = x → π j = y → False := by
    intro i j x y hn hx hy; subst hx hy; exact neD_sound hn ht (hd i j)
  rcases h (π 0) (π 1) with h1 | h1
  · exact N h1 rfl rfl
  rcases h1 (π 2) with (h2 | h2) | h2
  · exact N h2 rfl rfl
  · exact N h2 rfl rfl
  rcases h2 (π 3) with (((h3 | h3) | h3) | h3) | h3
  · exact N h3 rfl rfl
  · exact N h3 rfl rfl
  · exact N h3 rfl rfl
  · have := nzI_sound h3 ht; rw [ev_padd, ho] at this; exact this (by ring)
  rcases h3 (π 4) with (((h4 | h4) | h4) | h4) | h4
  · exact N h4 rfl rfl
  · exact N h4 rfl rfl
  · exact N h4 rfl rfl
  · exact N h4 rfl rfl
  rcases h4 (π 5) with (((h5 | h5) | h5) | h5) | h5
  · exact N h5 rfl rfl
  · exact N h5 rfl rfl
  · exact N h5 rfl rfl
  · exact N h5 rfl rfl
  · exact N h5 rfl rfl

theorem chk5_sound {I : Iv} {d : Fin 5 → Fin 5 → Pl} {o : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Pl}
    (h : chk5 I d o = true) {t : ℝ} (ht : I.mem t) (π : Fin 5 → Fin 5)
    (hd : ∀ i j, ev (d (π i) (π j)) t = ev (d i j) t)
    (ho : ev (o (π 0) (π 1) (π 2) (π 3)) t = -ev (o 0 1 2 3) t) : False := by
  simp only [chk5, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_finRange, forall_const] at h
  obtain ⟨h0, h⟩ := h
  have N : ∀ {i j x y : Fin 5}, neD I d i j x y = true → π i = x → π j = y → False := by
    intro i j x y hn hx hy; subst hx hy; exact neD_sound hn ht (hd i j)
  rcases h (π 0) (π 1) with h1 | h1
  · exact N h1 rfl rfl
  rcases h1 (π 2) with (h2 | h2) | h2
  · exact N h2 rfl rfl
  · exact N h2 rfl rfl
  rcases h2 (π 3) with (((h3 | h3) | h3) | h3) | h3
  · exact N h3 rfl rfl
  · exact N h3 rfl rfl
  · exact N h3 rfl rfl
  · have := nzI_sound h3 ht; rw [ev_padd, ho] at this; exact this (by ring)
  rcases h3 (π 4) with ((h4 | h4) | h4) | h4
  · exact N h4 rfl rfl
  · exact N h4 rfl rfl
  · exact N h4 rfl rfl
  · exact N h4 rfl rfl

/-- the corners `c i = A (pv (cp i) t)`: their convex hull is the image under `A` of the hull in the frame -/
theorem hull_frame {n : ℕ} (A : Space ≃L[ℝ] Space) (c : Fin n → Space) (cp : Fin n → PV) (t : ℝ)
    (hc : ∀ i, c i = A (pv (cp i) t)) :
    convexHull ℝ (range c) = A '' convexHull ℝ (range fun i => pv (cp i) t) := by
  rw [← ContinuousLinearEquiv.coe_toLinearEquiv, ← LinearEquiv.coe_toLinearMap, LinearMap.image_convexHull,
    ← range_comp]
  congr 2
  funext i
  exact hc i

/-- **chirality from a passed search, six corners** -/
theorem chiral6 (I : Iv) {t : ℝ} (ht : I.mem t) (A : Space ≃L[ℝ] Space)
    (hA : 0 < LinearMap.det (A.toLinearEquiv : Space →ₗ[ℝ] Space)) (G : Fin 3 → Fin 3 → ℚ) {κ : ℝ} (hκ : 0 < κ)
    (hG : ∀ x : Space, ‖A x‖ ^ 2 = κ * gform G x) (cp : Fin 6 → PV) (w : Fin 6 → PV) (hext : extI I cp w = true)
    (hchk : chk6 I (dT G cp) (oT cp) = true) (c : Fin 6 → Space) (hc : ∀ i, c i = A (pv (cp i) t))
    {P : Set Space} (hP : P = convexHull ℝ (range c)) :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, idet σ = -1 ∧ σ '' P = P := by
  rintro ⟨σ, hdet, hσ⟩
  rw [hull_frame A c cp t hc] at hP
  subst hP
  obtain ⟨π, hd, ho⟩ := chiral_core I ht A hA G hκ hG cp w hext σ hσ hdet
  exact chk6_sound hchk ht π hd ho

/-- **chirality from a passed search, five corners** -/
theorem chiral5 (I : Iv) {t : ℝ} (ht : I.mem t) (A : Space ≃L[ℝ] Space)
    (hA : 0 < LinearMap.det (A.toLinearEquiv : Space →ₗ[ℝ] Space)) (G : Fin 3 → Fin 3 → ℚ) {κ : ℝ} (hκ : 0 < κ)
    (hG : ∀ x : Space, ‖A x‖ ^ 2 = κ * gform G x) (cp : Fin 5 → PV) (w : Fin 5 → PV) (hext : extI I cp w = true)
    (hchk : chk5 I (dT G cp) (oT cp) = true) (c : Fin 5 → Space) (hc : ∀ i, c i = A (pv (cp i) t))
    {P : Set Space} (hP : P = convexHull ℝ (range c)) :
    ¬ ∃ σ : Space ≃ᵃⁱ[ℝ] Space, idet σ = -1 ∧ σ '' P = P := by
  rintro ⟨σ, hdet, hσ⟩
  rw [hull_frame A c cp t hc] at hP
  subst hP
  obtain ⟨π, hd, ho⟩ := chiral_core I ht A hA G hκ hG cp w hext σ hσ hdet
  exact chk5_sound hchk ht π hd ho

/-! ## The two frames -/

/-- the Euclidean Gram form -/
def gE : Fin 3 → Fin 3 → ℚ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

/-- the Gram form of the frame `hexL` -/
def gH : Fin 3 → Fin 3 → ℚ := ![![1, 1 / 2, 0], ![1 / 2, 1, 0], ![0, 0, 1]]

theorem norm_sq_space (x : Space) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

theorem gE_form (x : Space) : ‖(ContinuousLinearEquiv.refl ℝ Space) x‖ ^ 2 = 1 * gform gE x := by
  rw [ContinuousLinearEquiv.coe_refl', id, norm_sq_space]
  simp [gform, gE, Fin.sum_univ_three]; ring

theorem gH_form (x : Space) : ‖hexL x‖ ^ 2 = 1 * gform gH x := by
  rw [norm_sq_space]
  simp only [hexL_apply, hexLin, colMap_apply, gform, gH, Fin.sum_univ_three]
  simp
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [h3]; ring

theorem det_refl_pos :
    0 < LinearMap.det ((ContinuousLinearEquiv.refl ℝ Space).toLinearEquiv : Space →ₗ[ℝ] Space) := by
  have : ((ContinuousLinearEquiv.refl ℝ Space).toLinearEquiv : Space →ₗ[ℝ] Space) = LinearMap.id := rfl
  rw [this, LinearMap.det_id]; norm_num

theorem det_hexL_pos : 0 < LinearMap.det (hexL.toLinearEquiv : Space →ₗ[ℝ] Space) := by
  have : (hexL.toLinearEquiv : Space →ₗ[ℝ] Space) = hexLin := by
    apply LinearMap.ext; intro z; rfl
  rw [this, det_hexLin]; positivity

/-- the homothety by `r ≠ 0` -/
noncomputable def homL (r : ℝ) (hr : r ≠ 0) : Space ≃L[ℝ] Space :=
  (LinearEquiv.smulOfNeZero ℝ Space r hr).toContinuousLinearEquiv

theorem homL_apply (r : ℝ) (hr : r ≠ 0) (x : Space) : homL r hr x = r • x := rfl

theorem homL_form (r : ℝ) (hr : r ≠ 0) (x : Space) : ‖homL r hr x‖ ^ 2 = r ^ 2 * gform gE x := by
  have e : gform gE x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by simp [gform, gE, Fin.sum_univ_three]; ring
  rw [homL_apply, norm_smul, mul_pow, norm_sq_space, Real.norm_eq_abs, sq_abs, e]

theorem det_homL_pos (r : ℝ) (hr : 0 < r) :
    0 < LinearMap.det ((homL r hr.ne').toLinearEquiv : Space →ₗ[ℝ] Space) := by
  have : ((homL r hr.ne').toLinearEquiv : Space →ₗ[ℝ] Space) = r • LinearMap.id := by
    apply LinearMap.ext; intro z; rfl
  rw [this, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace, Fintype.card_fin]
  positivity

theorem range_six (f : Fin 6 → Space) : range f = {f 0, f 1, f 2, f 3, f 4, f 5} := by
  ext x
  simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩

theorem range_five (f : Fin 5 → Space) : range f = {f 0, f 1, f 2, f 3, f 4} := by
  ext x
  simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩

end GoldbergRevisited
