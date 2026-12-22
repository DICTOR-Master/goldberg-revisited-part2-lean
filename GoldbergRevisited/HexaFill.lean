module

public import GoldbergRevisited.VolFan
public import GoldbergRevisited.HexaLattice
public import GoldbergRevisited.HexaBasic

@[expose] public section

/-!
# Goldberg's fractions: `n` copies fill the parent

`FracCert.filledBy`: a checked certificate (decided in the kernel) gives `FilledBy P n R`: `n` isometric copies of the
piece `P` with pairwise disjoint interiors whose union is exactly the parent `R`, a convex polyhedron given by its
corners. This is Goldberg's "`P` is 1/n of `R`".

The parent (`PCert`) is given by its corners, an interior point `o` (their mean), and its faces: a rational normal
`a`, a level `b > 0` (the face is `a · (x - o) = b`), the corners of the face in cyclic order, and for each edge of the
face the face across it with a positive factor. The checks are those of the face-fan certificate `FanCert` of
`GoldbergRevisited.VolFan` (copied from DICTO's library, where it gives exact volumes of solids), so the solid of the
face planes has volume the sum of the fan determinants over six; it is the hull of the corners (the corners satisfy the
face planes, and every fan tetrahedron has its corners among `o` and the corners of the parent).

The copies (`FracCert`) are rational orthogonal motions of the corners of the piece, as in `Cert`. The checks: every
corner of every copy satisfies the face planes of the parent; any two copies are separated by a plane; the
tetrahedra of each copy are separated; the volumes of all the tetrahedra add up to the volume of the parent. Then
the copies lie in the parent and meet in null sets, so the volume of their union is at least that of the parent; the
union is closed, so the rest of the parent is relatively open and null, hence empty (a convex body is the closure of
its interior).

With Claude (Anthropic).
-/

namespace GoldbergRevisited

open Set MeasureTheory DictoNesting
open scoped Pointwise

/-- exact equality of rational vectors, componentwise -/
def eqQ (u v : Q3) : Bool := u 0 == v 0 && u 1 == v 1 && u 2 == v 2

theorem eq_of_eqQ {u v : Q3} (h : eqQ u v = true) : u = v := by
  simp only [eqQ, Bool.and_eq_true, beq_iff_eq] at h
  funext i; fin_cases i
  exacts [h.1.1, h.1.2, h.2]

/-- a rational vector as a real vector of `Fin 3 → ℝ` -/
noncomputable def rv (x : Q3) : Fin 3 → ℝ := fun i => (x i : ℝ)

theorem dot3_rv (x y : Q3) : dot3 (rv x) (rv y) = (dotQ x y : ℝ) := by
  simp [dot3, rv, dotQ]

theorem cross3_rv (x y : Q3) : cross3 (rv x) (rv y) = rv (crossQ x y) := by
  funext i; fin_cases i <;> simp [cross3, rv, crossQ]

theorem trip_rv (x y z : Q3) : trip (rv x) (rv y) (rv z) = (det3Q x y z : ℝ) := by
  rw [trip_eq_dot', cross3_rv, dot3_rv, det3Q]

theorem rv_sub (x y : Q3) : rv (x - y) = rv x - rv y := by funext i; simp [rv]

theorem rv_smul (q : ℚ) (x : Q3) : rv (q • x) = (q : ℝ) • rv x := by funext i; simp [rv]

theorem rv_ne_zero {x : Q3} (h : nz x = true) : rv x ≠ 0 := by
  intro h0
  have e0 := congrFun h0 0; have e1 := congrFun h0 1; have e2 := congrFun h0 2
  simp only [rv, Pi.zero_apply, Rat.cast_eq_zero] at e0 e1 e2
  simp [nz, e0, e1, e2] at h

/-! ## The parent -/

/-- a convex parent: corners, an interior point, and the faces with their cyclic corners and edge partners -/
structure PCert where
  rc : List Q3
  o : Q3
  fa : List Q3
  fb : List ℚ
  fl : List (List ℕ)
  fe : List (List (ℕ × ℚ))

namespace PCert

variable (c : PCert)

def nF : ℕ := c.fa.length
def A (j : ℕ) : Q3 := c.fa.getD j 0
def B (j : ℕ) : ℚ := c.fb.getD j 0
def L (j : ℕ) : List ℕ := c.fl.getD j []
def m (j : ℕ) : ℕ := (c.L j).length
/-- corner `k` of face `j` (cyclic), relative to `o` -/
def V (j k : ℕ) : Q3 := c.rc.getD ((c.L j).getD (k % c.m j) 0) 0 - c.o
def E (j k : ℕ) : ℕ × ℚ := (c.fe.getD j []).getD k (0, 0)

/-- `z` satisfies the face planes -/
def inP (z : Q3) : Bool := (List.range c.nF).all fun i => decide (dotQ (c.A i) (z - c.o) ≤ c.B i)

/-- the checks of one face -/
def faceOK (j : ℕ) : Bool :=
  decide (0 < c.B j) && decide (3 ≤ c.m j) && (c.L j).all (fun x => decide (x < c.rc.length)) &&
  (List.range (c.m j)).all (fun k =>
    dotQ (c.A j) (c.V j k) == c.B j &&
    (List.range c.nF).all (fun i => decide (dotQ (c.A i) (c.V j k) ≤ c.B i)) &&
    decide ((c.E j k).1 < c.nF) && decide (0 < (c.E j k).2) &&
    eqQ (crossQ (c.V j k) (c.V j (k + 1)))
      ((c.E j k).2 • (c.B (c.E j k).1 • c.A j - c.B j • c.A (c.E j k).1)) &&
    (!(decide (1 ≤ k ∧ k + 1 < c.m j)) || decide (0 < det3Q (c.V j 0) (c.V j k) (c.V j (k + 1)))) &&
    (List.range (c.m j)).all (fun l =>
      !(decide (1 ≤ k ∧ k < l)) || decide (0 ≤ det3Q (c.V j 0) (c.V j k) (c.V j l)))) &&
  (List.range c.nF).all (fun j' => j == j' || nz (c.B j' • c.A j - c.B j • c.A j'))

/-- the exact volume: the fan determinants over six -/
def fanVol : ℚ := ((List.finRange c.nF).map fun j : Fin c.nF =>
  ∑ k ∈ Finset.Ico 1 (c.m (j : ℕ) - 1), det3Q (c.V (j : ℕ) 0) (c.V (j : ℕ) k) (c.V (j : ℕ) (k + 1)) / 6).sum

/-- all checks of the parent -/
def check : Bool :=
  decide (0 < c.nF) && (List.range c.nF).all c.faceOK && c.rc.all c.inP && decide (c.rc ≠ []) &&
  eqQ ((c.rc.length : ℚ) • c.o) c.rc.sum && decide (0 < c.fanVol)

/-! ### The face-fan certificate -/

noncomputable def a (j : Fin c.nF) : Fin 3 → ℝ := rv (c.A j)
noncomputable def b (j : Fin c.nF) : ℝ := (c.B j : ℝ)
noncomputable def v (j : Fin c.nF) (k : ℕ) : Fin 3 → ℝ := rv (c.V j k)

variable {c}

theorem nF_pos (h : c.check = true) : 0 < c.nF := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1.1

theorem face_ok (h : c.check = true) (j : Fin c.nF) : c.faceOK j = true := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h; exact h.1.1.1.1.2 j j.isLt

theorem inP_ok (h : c.check = true) : ∀ z ∈ c.rc, c.inP z = true := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at h; exact h.1.1.1.2

theorem rc_ne (h : c.check = true) : c.rc ≠ [] := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.2

theorem mean_ok (h : c.check = true) : (c.rc.length : ℚ) • c.o = c.rc.sum := by
  simp only [check, Bool.and_eq_true] at h; exact eq_of_eqQ h.1.2

theorem fanVol_pos (h : c.check = true) : 0 < c.fanVol := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2

theorem faceOK_iff {j : ℕ} : c.faceOK j = true ↔
    0 < c.B j ∧ 3 ≤ c.m j ∧ (∀ x ∈ c.L j, x < c.rc.length) ∧
    (∀ k < c.m j, dotQ (c.A j) (c.V j k) = c.B j ∧
      (∀ i < c.nF, dotQ (c.A i) (c.V j k) ≤ c.B i) ∧
      (c.E j k).1 < c.nF ∧ 0 < (c.E j k).2 ∧
      eqQ (crossQ (c.V j k) (c.V j (k + 1)))
        ((c.E j k).2 • (c.B (c.E j k).1 • c.A j - c.B j • c.A (c.E j k).1)) = true ∧
      (1 ≤ k ∧ k + 1 < c.m j → 0 < det3Q (c.V j 0) (c.V j k) (c.V j (k + 1))) ∧
      (∀ l < c.m j, 1 ≤ k ∧ k < l → 0 ≤ det3Q (c.V j 0) (c.V j k) (c.V j l))) ∧
    (∀ j' < c.nF, j = j' ∨ nz (c.B j' • c.A j - c.B j • c.A j') = true) := by
  simp only [faceOK, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not, imp_iff_not_or, and_assoc]

theorem fanCert (h : c.check = true) : FanCert c.a c.b (fun j => c.m j) c.v where
  nF_pos := nF_pos h
  b_pos j := by have := (faceOK_iff.1 (face_ok h j)).1; simp only [b]; exact_mod_cast this
  m_ge j := (faceOK_iff.1 (face_ok h j)).2.1
  cyc j := by simp [v, V, Nat.mod_self]
  on_face j k hk := by
    have := ((faceOK_iff.1 (face_ok h j)).2.2.2.1 k hk).1
    simp only [a, v, b, dot3_rv]; exact_mod_cast this
  in_poly j k hk i := by
    have := ((faceOK_iff.1 (face_ok h j)).2.2.2.1 k hk).2.1 i i.isLt
    simp only [a, v, b, dot3_rv]; exact_mod_cast this
  edge j k hk := by
    obtain ⟨-, -, hg, hμ, he, -, -⟩ := (faceOK_iff.1 (face_ok h j)).2.2.2.1 k hk
    refine ⟨⟨(c.E j k).1, hg⟩, ((c.E j k).2 : ℝ), by exact_mod_cast hμ, ?_⟩
    have e := congrArg rv (eq_of_eqQ he)
    simp only [a, v, b, cross3_rv, e, rv_smul, rv_sub]
  tri_pos j k hk1 hk2 := by
    have := ((faceOK_iff.1 (face_ok h j)).2.2.2.1 k (by omega)).2.2.2.2.2.1 ⟨hk1, hk2⟩
    simp only [v, trip_rv]; exact_mod_cast this
  order j i l hi hil hl := by
    have := ((faceOK_iff.1 (face_ok h j)).2.2.2.1 i (by omega)).2.2.2.2.2.2 l hl ⟨hi, hil⟩
    simp only [v, trip_rv]; exact_mod_cast this
  distinct j j' hne := by
    rcases (faceOK_iff.1 (face_ok h j)).2.2.2.2 j' j'.isLt with e | e
    · exact absurd (Fin.ext e) hne
    · have := rv_ne_zero e
      simpa only [a, b, rv_sub, rv_smul] using this

/-! ### The solid of the face planes in space -/

/-- the shift `z ↦ z - o` to `Fin 3 → ℝ` -/
noncomputable def sh (c : PCert) (z : Space) : Fin 3 → ℝ := WithLp.ofLp z - rv c.o

/-- the solid of the face planes, in space -/
def S (c : PCert) : Set Space := {z | c.sh z ∈ polyP c.a c.b}

theorem volume_S (h : c.check = true) : volume c.S = ENNReal.ofReal (c.fanVol : ℝ) := by
  have hmp : MeasurePreserving c.sh volume volume := by
    have e : c.sh = (fun x => x + -rv c.o) ∘ (fun z : Space => WithLp.ofLp z) := by
      funext z; simp [sh, sub_eq_add_neg]
    rw [e]
    exact (measurePreserving_add_right volume (-rv c.o)).comp (PiLp.volume_preserving_ofLp (ι := Fin 3))
  have hcl : IsClosed (polyP c.a c.b) := by
    have : polyP c.a c.b = ⋂ j, {x | dot3 (c.a j) x ≤ c.b j} := by ext x; simp [polyP]
    rw [this]
    exact isClosed_iInter fun j => isClosed_le (by unfold dot3; fun_prop) continuous_const
  have e : c.S = c.sh ⁻¹' polyP c.a c.b := rfl
  rw [e, hmp.measure_preimage hcl.measurableSet.nullMeasurableSet, volume_polyP (fanCert h)]
  have hc := fanCert h
  have hpos : ∀ j : Fin c.nF, ∀ k ∈ Finset.Ico 1 (c.m j - 1), 0 ≤ trip (c.v j 0) (c.v j k) (c.v j (k + 1)) / 6 := by
    intro j k hk; rw [Finset.mem_Ico] at hk
    exact div_nonneg (hc.tri_pos j k hk.1 (by omega)).le (by norm_num)
  rw [Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_sum_of_nonneg (hpos j)).symm,
    ← ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg (hpos j)]
  congr 1
  rw [fanVol, ← Fin.sum_univ_def, Rat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Rat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [v, trip_rv]; push_cast; rfl

theorem sh_toSp (z : Q3) : c.sh (toSp z) = rv (z - c.o) := by
  funext i; simp [sh, rv, toSp]

theorem mem_S_iff (z : Space) : z ∈ c.S ↔ ∀ j : Fin c.nF, dot3 (c.a j) (c.sh z) ≤ c.b j := Iff.rfl

theorem convex_S : Convex ℝ c.S := by
  intro x hx y hy s t hs ht hst j
  have e : c.sh (s • x + t • y) = s • c.sh x + t • c.sh y := by
    funext i
    simp [sh]
    linear_combination (rv c.o i) * hst
  rw [e]
  have e2 : dot3 (c.a j) (s • c.sh x + t • c.sh y) = s * dot3 (c.a j) (c.sh x) + t * dot3 (c.a j) (c.sh y) := by
    simp [dot3]; ring
  rw [e2]
  have h1 := mul_le_mul_of_nonneg_left (hx j) hs
  have h2 := mul_le_mul_of_nonneg_left (hy j) ht
  have : s * c.b j + t * c.b j = c.b j := by rw [← add_mul, hst, one_mul]
  linarith

theorem toSp_sum (L : List Q3) : toSp L.sum = ∑ i : Fin L.length, toSp L[i] := by
  rw [← Fin.sum_univ_getElem L]
  exact map_sum (AddMonoidHom.mk' toSp toSp_add) _ _

/-- the mean of the corners lies in their hull -/
theorem o_mem (h : c.check = true) : toSp c.o ∈ hullL c.rc := by
  set n := c.rc.length
  have hn : (0 : ℝ) < n := by
    have := List.length_pos_iff.2 (rc_ne h); exact_mod_cast this
  have hmean := congrArg toSp (mean_ok h)
  have e1 : toSp ((n : ℚ) • c.o) = (n : ℝ) • toSp c.o := by ext r; simp
  rw [e1, toSp_sum] at hmean
  have key : toSp c.o = ∑ i : Fin n, ((1 : ℝ) / n) • toSp c.rc[i] := by
    rw [← Finset.smul_sum, ← hmean, smul_smul, one_div, inv_mul_cancel₀ hn.ne', one_smul]
  rw [key]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => by positivity) ?_ fun i _ =>
    subset_convexHull ℝ _ ⟨c.rc[i], List.getElem_mem _, rfl⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

theorem mem_S_of_inP {z : Q3} (hz : c.inP z = true) : toSp z ∈ c.S := by
  intro j
  simp only [inP, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hz
  rw [sh_toSp, a, b, dot3_rv]; exact_mod_cast hz j j.isLt

theorem hull_sub_S (h : c.check = true) : hullL c.rc ⊆ c.S := by
  refine convexHull_min ?_ convex_S
  rintro _ ⟨z, hz, rfl⟩
  exact mem_S_of_inP (inP_ok h z hz)

theorem S_sub_hull (h : c.check = true) : c.S ⊆ hullL c.rc := by
  intro z hz
  obtain ⟨t, ht, hzt⟩ := Set.mem_iUnion₂.1 (polyP_sub (fanCert h) hz)
  obtain ⟨h1, h2⟩ := mem_fanIdx.1 ht
  obtain ⟨α, β, γ, hα, hβ, hγ, hs, hx⟩ := hzt
  have F := faceOK_iff.1 (face_ok h t.1)
  have hcor : ∀ k, toSp c.o + WithLp.toLp 2 (c.v t.1 k) ∈ hullL c.rc := by
    intro k
    have hm : 0 < c.m t.1 := by have := F.2.1; omega
    have hk : k % c.m t.1 < (c.L t.1).length := Nat.mod_lt _ hm
    have hidx := F.2.2.1 _ (List.getElem_mem hk)
    have : toSp c.o + WithLp.toLp 2 (c.v t.1 k) = toSp c.rc[(c.L t.1)[k % c.m t.1]] := by
      ext i; simp [v, V, rv, toSp, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hidx]
    rw [this]
    exact subset_convexHull ℝ _ ⟨_, List.getElem_mem hidx, rfl⟩
  have hz' : z = ∑ i : Fin 4, (![1 - α - β - γ, α, β, γ] i) • (![toSp c.o, toSp c.o + WithLp.toLp 2 (c.v t.1 0),
      toSp c.o + WithLp.toLp 2 (c.v t.1 t.2), toSp c.o + WithLp.toLp 2 (c.v t.1 (t.2 + 1))] i) := by
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ext i
    have := congrFun hx i
    simp only [sh, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toSp_apply]
    have e : (c.o i : ℝ) = rv c.o i := rfl
    rw [e]
    simp only [v] at this ⊢
    linear_combination this
  rw [hz']
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_) ?_ fun i _ => ?_
  · fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_four]; ring
  · fin_cases i
    · exact o_mem h
    · exact hcor 0
    · exact hcor t.2
    · exact hcor (t.2 + 1)

theorem S_eq (h : c.check = true) : c.S = hullL c.rc := (S_sub_hull h).antisymm (hull_sub_S h)

/-- **the exact volume of the parent** -/
theorem volume_hull (h : c.check = true) : volume (hullL c.rc) = ENNReal.ofReal (c.fanVol : ℝ) := by
  rw [← S_eq h, volume_S h]

end PCert

/-! ## The copies -/

/-- a fraction certificate: the parent, the corners of the piece, the motions, separating normals, tetrahedra -/
structure FracCert where
  reg : PCert
  corners : List Q3
  mots : List Mot
  normals : List Q3
  tets : List (ℕ × ℕ × ℕ × ℕ)

namespace FracCert

variable (c : FracCert)

/-- copy `k`: the corners moved by motion `k` -/
def copyL (k : Fin c.mots.length) : List Q3 := c.corners.map c.mots[k].apQ

def tetPts (L : List Q3) (t : ℕ × ℕ × ℕ × ℕ) : List Q3 :=
  [L.getD t.1 0, L.getD t.2.1 0, L.getD t.2.2.1 0, L.getD t.2.2.2 0]

def tetVolL (L : List Q3) (t : ℕ × ℕ × ℕ × ℕ) : ℚ :=
  tetVolQ (L.getD t.1 0) (L.getD t.2.1 0) (L.getD t.2.2.1 0) (L.getD t.2.2.2 0)

/-- the volumes of all the tetrahedra of all the copies -/
def volQ : ℚ := ((List.finRange c.mots.length).map fun k =>
  ((List.finRange c.tets.length).map fun p => tetVolL (c.copyL k) c.tets[p]).sum).sum

/-- all checks but the volume -/
def check0 : Bool :=
  c.reg.check && c.normals.all nz &&
  (List.finRange c.mots.length).all (fun k => c.mots[k].ortho && (c.copyL k).all c.reg.inP) &&
  (List.finRange c.mots.length).all (fun i => (List.finRange c.mots.length).all fun j =>
    i == j || sepAny c.normals (c.copyL i) (c.copyL j)) &&
  c.tets.all (fun t => decide (t.1 < c.corners.length ∧ t.2.1 < c.corners.length ∧ t.2.2.1 < c.corners.length ∧
    t.2.2.2 < c.corners.length)) &&
  (List.finRange c.mots.length).all (fun k => (List.finRange c.tets.length).all fun p =>
    (List.finRange c.tets.length).all fun q =>
      p == q || sepAny c.normals (tetPts (c.copyL k) c.tets[p]) (tetPts (c.copyL k) c.tets[q]))

/-- all checks -/
def check : Bool := c.check0 && c.volQ == c.reg.fanVol

variable {c}

theorem check0_of_check (h : c.check = true) : c.check0 = true := by
  simp only [check, Bool.and_eq_true] at h; exact h.1

theorem vol_ok (h : c.check = true) : c.volQ = c.reg.fanVol := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h; exact h.2

theorem reg_ok (h : c.check0 = true) : c.reg.check = true := by
  simp only [check0, Bool.and_eq_true] at h; exact h.1.1.1.1.1

theorem normals_ok (h : c.check0 = true) : c.normals.all nz = true := by
  simp only [check0, Bool.and_eq_true] at h; exact h.1.1.1.1.2

theorem ortho_ok (h : c.check0 = true) (k : Fin c.mots.length) : c.mots[k].ortho = true := by
  simp only [check0, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const] at h
  exact (h.1.1.1.2 k).1

theorem inside_ok (h : c.check0 = true) (k : Fin c.mots.length) : ∀ z ∈ c.copyL k, c.reg.inP z = true := by
  simp only [check0, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const] at h
  exact (h.1.1.1.2 k).2

theorem sep_ok (h : c.check0 = true) {i j : Fin c.mots.length} (hij : i ≠ j) :
    sepAny c.normals (c.copyL i) (c.copyL j) = true := by
  simp only [check0, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true,
    beq_iff_eq] at h
  exact (h.1.1.2 i j).resolve_left hij

theorem idx_ok (h : c.check0 = true) : ∀ t ∈ c.tets, t.1 < c.corners.length ∧ t.2.1 < c.corners.length ∧
    t.2.2.1 < c.corners.length ∧ t.2.2.2 < c.corners.length := by
  simp only [check0, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem tetsep_ok (h : c.check0 = true) (k : Fin c.mots.length) {p q : Fin c.tets.length} (hpq : p ≠ q) :
    sepAny c.normals (tetPts (c.copyL k) c.tets[p]) (tetPts (c.copyL k) c.tets[q]) = true := by
  simp only [check0, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true,
    beq_iff_eq] at h
  exact (h.2 k p q).resolve_left hpq

/-- copy `k` in space -/
def C (k : Fin c.mots.length) : Set Space := hullL (c.copyL k)

theorem C_sub (h : c.check0 = true) (k : Fin c.mots.length) : c.C k ⊆ hullL c.reg.rc := by
  rw [← PCert.S_eq (reg_ok h)]
  refine convexHull_min ?_ PCert.convex_S
  rintro _ ⟨z, hz, rfl⟩
  exact PCert.mem_S_of_inP (inside_ok h k z hz)

theorem tetPts_sub (h : c.check0 = true) (k : Fin c.mots.length) (t : ℕ × ℕ × ℕ × ℕ) (ht : t ∈ c.tets) :
    hullL (tetPts (c.copyL k) t) ⊆ c.C k := by
  apply convexHull_mono
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨i0, i1, i2, i3⟩ := idx_ok h t ht
  have hl : (c.copyL k).length = c.corners.length := List.length_map _
  refine ⟨v, ?_, rfl⟩
  simp only [tetPts, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl <;>
  · rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _

theorem tetVolL_nonneg (L : List Q3) (t : ℕ × ℕ × ℕ × ℕ) : 0 ≤ tetVolL L t := by
  unfold tetVolL tetVolQ; positivity

theorem volume_C_ge (h : c.check0 = true) (k : Fin c.mots.length) :
    ENNReal.ofReal ((((List.finRange c.tets.length).map fun p => tetVolL (c.copyL k) c.tets[p]).sum : ℚ) : ℝ) ≤
      volume (c.C k) := by
  rw [← Fin.sum_univ_def, Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg (fun p _ => by
    exact_mod_cast tetVolL_nonneg _ _)]
  have hU : volume (⋃ p : Fin c.tets.length, hullL (tetPts (c.copyL k) c.tets[p])) =
      ∑ p : Fin c.tets.length, volume (hullL (tetPts (c.copyL k) c.tets[p])) := by
    rw [measure_iUnion₀, tsum_fintype]
    · intro p q hpq
      exact sepAny_sound (normals_ok h) (tetsep_ok h k hpq)
    · intro p; exact (measurableSet_hullL _).nullMeasurableSet
  refine le_trans ?_ (measure_mono (iUnion_subset fun p : Fin c.tets.length =>
    c.tetPts_sub h k c.tets[p] (List.getElem_mem p.isLt)))
  rw [hU]
  gcongr with p
  exact volume_tetL_ge _ _ _ _

theorem isClosed_union (c : FracCert) : IsClosed (⋃ k, c.C k) :=
  isClosed_iUnion_of_finite fun k => (isCompact_hullL _).isClosed

/-- the copies have together at least the volume of the tetrahedra -/
theorem volume_union_ge (h0 : c.check0 = true) : ENNReal.ofReal (c.volQ : ℝ) ≤ volume (⋃ k, c.C k) := by
  have hvol : volume (⋃ k, c.C k) = ∑ k, volume (c.C k) := by
    rw [measure_iUnion₀, tsum_fintype]
    · intro i j hij; exact sepAny_sound (normals_ok h0) (sep_ok h0 hij)
    · intro k; exact (measurableSet_hullL _).nullMeasurableSet
  rw [hvol, volQ, ← Fin.sum_univ_def, Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg (fun k _ => by
    exact_mod_cast List.sum_nonneg (fun x hx => by
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx; exact tetVolL_nonneg _ _))]
  gcongr with k
  exact c.volume_C_ge h0 k

/-- a convex body whose part outside a closed set is null lies in that set -/
theorem sub_of_null {B U : Set Space} (hB : Convex ℝ B) (hint : (interior B).Nonempty) (hU : IsClosed U)
    (hnull : volume (B \ U) = 0) : B ⊆ U := by
  intro x hx
  by_contra hxU
  have hcl : x ∈ closure (interior B) := by
    rw [hB.closure_interior_eq_closure_of_nonempty_interior hint]; exact subset_closure hx
  obtain ⟨y, hyO, hyI⟩ := mem_closure_iff.1 hcl Uᶜ hU.isOpen_compl hxU
  have hO : IsOpen (interior B ∩ Uᶜ) := isOpen_interior.inter hU.isOpen_compl
  have := hO.measure_pos volume (⟨y, hyI, hyO⟩ : (interior B ∩ Uᶜ).Nonempty)
  have hsub : interior B ∩ Uᶜ ⊆ B \ U := fun z hz => ⟨interior_subset hz.1, hz.2⟩
  exact (this.trans_le (measure_mono hsub)).ne' hnull

theorem union_eq (h : c.check = true) : (⋃ k, c.C k) = hullL c.reg.rc := by
  have h0 := check0_of_check h
  set H := hullL c.reg.rc
  set U := ⋃ k, c.C k
  have hUH : U ⊆ H := iUnion_subset (c.C_sub h0)
  have hH : volume H = ENNReal.ofReal (c.volQ : ℝ) := by rw [PCert.volume_hull (reg_ok h0), vol_ok h]
  have hge : volume H ≤ volume U := hH.le.trans (c.volume_union_ge h0)
  have hHt : volume H ≠ ⊤ := by rw [hH]; exact ENNReal.ofReal_ne_top
  have hfin : volume U ≠ ⊤ := ne_top_of_le_ne_top hHt (measure_mono hUH)
  have hdiff : volume (H \ U) = 0 := by
    rw [measure_sdiff hUH c.isClosed_union.measurableSet.nullMeasurableSet hfin]
    exact tsub_eq_zero_of_le hge
  have hpos : 0 < volume H := by
    rw [PCert.volume_hull (reg_ok h0)]
    exact ENNReal.ofReal_pos.2 (by exact_mod_cast PCert.fanVol_pos (reg_ok h0))
  have hHc : Convex ℝ H := convex_convexHull ℝ _
  exact Subset.antisymm hUH (sub_of_null hHc (Cert.interior_nonempty_of_volume_pos hHc hpos) c.isClosed_union hdiff)

/-- copies whose union is `R` fill `R` -/
theorem filledBy_of_union (h0 : c.check0 = true) {P R : Set Space} (hP : hullL c.corners = P)
    (hR : (⋃ k, c.C k) = R) : FilledBy P c.mots.length R := by
  subst hP hR
  have hC : ∀ k, (c.mots[k]).motion (ortho_ok h0 k) (toSp 0) '' hullL c.corners = c.C k := by
    intro k
    rw [hullL, image_hull, image_cornerSet (f := c.mots[k].apQ) (fun v => by
      rw [Mot.motion_toSp]; simp)]
    rfl
  refine ⟨fun k => (c.mots[k]).motion (ortho_ok h0 k) (toSp 0), ?_, ?_⟩
  · simp only [hC]
  · intro i j hij
    simp only [hC]
    rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter]
    exact interior_eq_empty_of_null (sepAny_sound (normals_ok h0) (sep_ok h0 hij))

/-- **a checked fraction certificate gives Goldberg's count** -/
theorem filledBy (h : c.check = true) {P R : Set Space} (hP : hullL c.corners = P) (hR : hullL c.reg.rc = R) :
    FilledBy P c.mots.length R :=
  c.filledBy_of_union (check0_of_check h) hP ((c.union_eq h).trans hR)

end FracCert

end GoldbergRevisited
