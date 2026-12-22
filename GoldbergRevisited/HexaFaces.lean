module

public import GoldbergRevisited.HexaCorners

@[expose] public section

/-!
# Faces of the convex hull of finitely many points, by rational certificates (paper #134, Theorem 2)

`faceNum P k` (in `Statement`) counts the exposed subsets of `P`, other than `P`, with exactly `k` extreme points of
`P`. For the convex hull `P` of corners `V 0, …, V (n-1)` that are all extreme points:

* `toExposed_hull`: the points of `P` where a continuous linear functional is largest form the convex hull of the
  corners where it is largest (Krein–Milman for the exposed face, whose extreme points are corners);
* `IsFaceSet V S` (the corners `V i`, `i ∈ S`, are exactly the corners where some functional `⟪ν, ·⟫` is largest)
  gives the exposed face `convexHull (V '' S)`, which contains exactly the corners of `S`; every nonempty exposed face
  arises so (`exposed_faceSet`); so `faceNum P k` is the number of sets `S` of `k` indices, `S ≠ univ`, with
  `IsFaceSet V S` (`faceNum_hull`);
* certificates, for corners with rational coordinates in a linear frame `L` (the identity, or the frame `hexLin` of
  the equilateral prism): for every set `S` of indices, `yes ν c` (the functional `ν` has the value `c` on the corners
  of `S` and smaller values on the others) or `no λ` (weights `λ`, nonnegative off `S` and positive somewhere off `S`,
  with `∑ λ = 0` and `∑ λ_i q_i = 0`; then no functional is largest exactly on `S`, since `∑ λ_i (⟪ν, V i⟫ - c)` would
  be both zero and negative). `faceNum_cert` turns a checked list of certificates (one per indicator list of
  `allBools n`) into the count, which the kernel then evaluates.
-/

namespace GoldbergRevisited

open Set

/-! ## Exposed faces of a convex hull of finitely many points -/

section Exposed

variable {n : ℕ} (V : Fin n → Space)

/-- the corners `V i`, `i ∈ S`, are exactly the corners where some functional `⟪ν, ·⟫` takes its largest value `c` -/
def IsFaceSet (S : Finset (Fin n)) : Prop :=
  ∃ (ν : Space) (c : ℝ), (∀ i ∈ S, inner ℝ ν (V i) = c) ∧ ∀ i ∉ S, inner ℝ ν (V i) < c

/-- **the points of the hull where `l` is largest are the hull of the corners where `l` is largest** -/
theorem toExposed_hull (l : StrongDual ℝ Space) (M : ℝ) (S : Set (Fin n)) (hM : ∀ i, l (V i) ≤ M)
    (hS : ∀ i, i ∈ S ↔ l (V i) = M) (hne : S.Nonempty) :
    l.toExposed (convexHull ℝ (range V)) = convexHull ℝ (V '' S) := by
  set P := convexHull ℝ (range V) with hP
  have hlin : IsLinearMap ℝ (fun x => l x) := (l : Space →ₗ[ℝ] ℝ).isLinear
  have hle : ∀ x ∈ P, l x ≤ M := fun x hx =>
    convexHull_min (by rintro _ ⟨i, rfl⟩; exact hM i) (convex_halfSpace_le hlin M) hx
  obtain ⟨i₀, hi₀⟩ := hne
  have hK : l.toExposed P = P ∩ {x | l x = M} := by
    ext x
    simp only [ContinuousLinearMap.toExposed, mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨hx, h⟩
      refine ⟨hx, le_antisymm (hle x hx) ?_⟩
      have := h _ (subset_convexHull ℝ _ ⟨i₀, rfl⟩)
      rwa [(hS i₀).1 hi₀] at this
    · rintro ⟨hx, h⟩
      exact ⟨hx, fun y hy => h ▸ hle y hy⟩
  have hexp : IsExposed ℝ P (l.toExposed P) := ContinuousLinearMap.toExposed.isExposed
  have hPc : IsCompact P := (finite_range V).isCompact_convexHull (𝕜 := ℝ)
  have hPv : Convex ℝ P := convex_convexHull ℝ _
  apply Subset.antisymm
  · have hKc : IsCompact (l.toExposed P) := hexp.isCompact hPc
    have hKv : Convex ℝ (l.toExposed P) := hexp.convex hPv
    rw [← closure_convexHull_extremePoints hKc hKv]
    refine closure_minimal (convexHull_mono ?_) (((finite_range V).subset (image_subset_range V S)).isClosed_convexHull (𝕜 := ℝ))
    intro x hx
    have hxP := hexp.isExtreme.extremePoints_subset_extremePoints hx
    obtain ⟨i, rfl⟩ := extremePoints_convexHull_subset hxP
    have hxK := hx.1
    rw [hK] at hxK
    exact ⟨i, (hS i).2 hxK.2, rfl⟩
  · rw [hK]
    refine convexHull_min ?_ (hPv.inter (convex_hyperplane hlin M))
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨subset_convexHull ℝ _ ⟨i, rfl⟩, (hS i).1 hi⟩

/-- **a face set gives an exposed face, which contains exactly its corners** -/
theorem isFaceSet_exposed {S : Finset (Fin n)} (h : IsFaceSet V S) (hne : S.Nonempty) :
    IsExposed ℝ (convexHull ℝ (range V)) (convexHull ℝ (V '' S)) ∧
      convexHull ℝ (V '' S) ∩ range V = V '' S := by
  obtain ⟨ν, c, h1, h2⟩ := h
  set l : StrongDual ℝ Space := innerSL ℝ ν
  have hl : ∀ x, l x = inner ℝ ν x := fun x => rfl
  have hS : ∀ i, i ∈ (S : Set (Fin n)) ↔ l (V i) = c := by
    intro i
    rw [hl, Finset.mem_coe]
    constructor
    · intro hi; exact h1 i hi
    · intro hi; by_contra hn; exact (h2 i hn).ne hi
  have hM : ∀ i, l (V i) ≤ c := by
    intro i
    rw [hl]
    by_cases hi : i ∈ S
    · exact (h1 i hi).le
    · exact (h2 i hi).le
  have e := toExposed_hull V l c S hM hS (by exact_mod_cast hne)
  refine ⟨e ▸ ContinuousLinearMap.toExposed.isExposed, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, ⟨i, rfl⟩⟩
    rw [← e] at hx
    obtain ⟨j, hj⟩ := hne
    have := hx.2 _ (subset_convexHull ℝ _ ⟨j, rfl⟩)
    rw [(hS j).1 (by exact_mod_cast hj)] at this
    exact ⟨i, (hS i).2 (le_antisymm (hM i) this), rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨subset_convexHull ℝ _ ⟨i, hi, rfl⟩, ⟨i, rfl⟩⟩

/-- **every nonempty exposed face is the hull of a face set** -/
theorem exposed_faceSet {F : Set Space} (hF : IsExposed ℝ (convexHull ℝ (range V)) F) (hne : F.Nonempty) :
    ∃ S : Finset (Fin n), IsFaceSet V S ∧ S.Nonempty ∧ F = convexHull ℝ (V '' S) := by
  classical
  obtain ⟨l, rfl⟩ := hF hne
  obtain ⟨x, hxP, hx⟩ := hne
  set M := l x
  have hM : ∀ i, l (V i) ≤ M := fun i => hx _ (subset_convexHull ℝ _ ⟨i, rfl⟩)
  have hlin : IsLinearMap ℝ (fun x => l x) := (l : Space →ₗ[ℝ] ℝ).isLinear
  set S : Finset (Fin n) := Finset.univ.filter fun i => l (V i) = M
  have hS : ∀ i, i ∈ (S : Set (Fin n)) ↔ l (V i) = M := by
    intro i; simp [S]
  have hSne : S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have hlt : ∀ i, l (V i) < M := by
      intro i
      rcases (hM i).lt_or_eq with h | h
      · exact h
      · exact absurd ((hS i).2 h) (by rw [h0]; simp)
    have : l x < M := convexHull_min (by rintro _ ⟨i, rfl⟩; exact hlt i) (convex_halfSpace_lt hlin M) hxP
    exact lt_irrefl _ this
  refine ⟨S, ⟨(InnerProductSpace.toDual ℝ Space).symm l, M, ?_, ?_⟩, hSne,
    toExposed_hull V l M S hM hS (by exact_mod_cast hSne)⟩
  · intro i hi
    rw [InnerProductSpace.toDual_symm_apply]
    exact (hS i).1 (by exact_mod_cast hi)
  · intro i hi
    rw [InnerProductSpace.toDual_symm_apply]
    exact (hM i).lt_of_ne fun h => hi (by exact_mod_cast (hS i).2 h)

open Classical in
/-- **the faces of the hull with `k` corners are counted by the face sets of `k` indices** (every corner an extreme
point, the corners distinct) -/
theorem faceNum_hull (hinj : Function.Injective V)
    (hext : (convexHull ℝ (range V)).extremePoints ℝ = range V) (k : ℕ) (hk : 1 ≤ k) :
    faceNum (convexHull ℝ (range V)) k =
      (Finset.univ.filter fun S : Finset (Fin n) => S.card = k ∧ S ≠ Finset.univ ∧ IsFaceSet V S).card := by
  classical
  set P := convexHull ℝ (range V) with hP
  set T := Finset.univ.filter fun S : Finset (Fin n) => S.card = k ∧ S ≠ Finset.univ ∧ IsFaceSet V S
  have hcard : ∀ S : Finset (Fin n), (V '' (S : Set (Fin n))).ncard = S.card := by
    intro S
    rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  have himg : ∀ S S' : Finset (Fin n), V '' (S : Set (Fin n)) = V '' (S' : Set (Fin n)) → S = S' := by
    intro S S' h
    exact Finset.coe_injective ((Set.image_injective.2 hinj) h)
  have hset : {F : Set Space | IsExposed ℝ P F ∧ F ≠ P ∧ (F ∩ P.extremePoints ℝ).ncard = k} =
      (fun S : Finset (Fin n) => convexHull ℝ (V '' (S : Set (Fin n)))) '' (T : Set (Finset (Fin n))) := by
    ext F
    simp only [mem_ofPred_eq, mem_image, Finset.coe_filter, Finset.mem_univ, true_and, T]
    constructor
    · rintro ⟨hFe, hFP, hFk⟩
      have hne : F.Nonempty := by
        by_contra h0
        rw [not_nonempty_iff_eq_empty] at h0
        rw [h0, empty_inter, ncard_empty] at hFk
        omega
      obtain ⟨S, hS, hSne, rfl⟩ := exposed_faceSet V hFe hne
      have hI := (isFaceSet_exposed V hS hSne).2
      rw [hext, hI, hcard] at hFk
      refine ⟨S, ⟨hFk, ?_, hS⟩, rfl⟩
      rintro rfl
      apply hFP
      rw [Finset.coe_univ, image_univ]
    · rintro ⟨S, ⟨hSk, hSu, hS⟩, rfl⟩
      have hSne : S.Nonempty := by
        rw [← Finset.card_pos]; omega
      obtain ⟨hE, hI⟩ := isFaceSet_exposed V hS hSne
      refine ⟨hE, ?_, by rw [hext, hI, hcard, hSk]⟩
      intro hEq
      obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
        by_contra h
        push Not at h
        exact hSu (Finset.eq_univ_of_forall h)
      have hVj : V j ∈ convexHull ℝ (V '' (S : Set (Fin n))) ∩ range V := by
        rw [hEq]; exact ⟨subset_convexHull ℝ _ ⟨j, rfl⟩, ⟨j, rfl⟩⟩
      rw [hI] at hVj
      obtain ⟨i, hi, hij⟩ := hVj
      exact hj (hinj hij ▸ hi)
  have hinjOn : InjOn (fun S : Finset (Fin n) => convexHull ℝ (V '' (S : Set (Fin n)))) (T : Set (Finset (Fin n))) := by
    intro S hS S' hS' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq, T] at hS hS'
    have hSne : S.Nonempty := by rw [← Finset.card_pos]; omega
    have hSne' : S'.Nonempty := by rw [← Finset.card_pos]; omega
    have e1 := (isFaceSet_exposed V hS.2.2 hSne).2
    have e2 := (isFaceSet_exposed V hS'.2.2 hSne').2
    simp only at h
    rw [h, e2] at e1
    exact himg _ _ e1.symm
  unfold faceNum
  rw [hset, hinjOn.ncard_image, ncard_coe_finset]

/-- the corners are the extreme points when each is the only maximum of some functional -/
theorem extremePoints_hull (h : ∀ i, ∃ ν : Space, ∀ j, j ≠ i → inner ℝ ν (V j) < inner ℝ ν (V i)) :
    (convexHull ℝ (range V)).extremePoints ℝ = range V := by
  apply Subset.antisymm extremePoints_convexHull_subset
  rintro _ ⟨i, rfl⟩
  obtain ⟨ν, hν⟩ := h i
  refine extreme_of_lin (finite_range V) ⟨i, rfl⟩ (fun x => inner ℝ ν x) (isLinearMap_inner ν) ?_
  rintro _ ⟨j, rfl⟩ hji
  exact hν j fun e => hji (by rw [e])

theorem injective_of_max (h : ∀ i, ∃ ν : Space, ∀ j, j ≠ i → inner ℝ ν (V j) < inner ℝ ν (V i)) :
    Function.Injective V := by
  intro i j hij
  by_contra hne
  obtain ⟨ν, hν⟩ := h i
  have := hν j (Ne.symm hne)
  rw [hij] at this
  exact lt_irrefl _ this

end Exposed

/-! ## Certificates -/

/-- a face certificate for one set of corner indices -/
inductive FCert (n : ℕ) where
  | skip
  | yes (ν : Q3) (c : ℚ)
  | no (lam : Fin n → ℚ)

/-- the indicator lists of length `n` -/
def allBools : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBools n).flatMap fun l => [false :: l, true :: l]

theorem ofFn_mem_allBools : ∀ (n : ℕ) (f : Fin n → Bool), List.ofFn f ∈ allBools n
  | 0, f => by simp [allBools]
  | n + 1, f => by
    rw [List.ofFn_succ, allBools, List.mem_flatMap]
    refine ⟨List.ofFn fun i => f i.succ, ofFn_mem_allBools n _, ?_⟩
    cases f 0 <;> simp

/-- the indicator list of a set of indices -/
def keyOf {n : ℕ} (S : Finset (Fin n)) : List Bool := List.ofFn fun i => decide (i ∈ S)

/-- entry `i` of an indicator list -/
def bget {n : ℕ} (b : List Bool) (i : Fin n) : Bool := b.getD i false

theorem bget_keyOf {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : bget (keyOf S) i = decide (i ∈ S) := by
  simp [bget, keyOf, List.getD_eq_getElem?_getD]

namespace FCert

variable {n : ℕ}

/-- **the check of a certificate** for the rational corners `q` and the indicator list `b` -/
def ok (q : Fin n → Q3) (b : List Bool) : FCert n → Bool
  | .skip => b.all (fun x => !x) || b.all id
  | .yes ν c => (List.finRange n).all fun i => if bget b i then dotQ ν (q i) == c else decide (dotQ ν (q i) < c)
  | .no lam => (List.finRange n).all (fun i => bget b i || decide (0 ≤ lam i)) &&
      (List.finRange n).any (fun i => !bget b i && decide (0 < lam i)) &&
      (List.ofFn lam).sum == 0 && (List.ofFn fun i => lam i * q i 0).sum == 0 &&
      (List.ofFn fun i => lam i * q i 1).sum == 0 && (List.ofFn fun i => lam i * q i 2).sum == 0

/-- a certificate `yes` -/
def isYes : FCert n → Bool
  | .yes _ _ => true
  | _ => false

end FCert

/-- the certificate of an indicator list `key` -/
def findC {n : ℕ} : List (List Bool) → List (FCert n) → List Bool → FCert n
  | b :: bs, c :: cs, key => if b = key then c else findC bs cs key
  | _, _, _ => .skip

/-- every certificate checks -/
def allOK {n : ℕ} (q : Fin n → Q3) : List (List Bool) → List (FCert n) → Bool
  | b :: bs, c :: cs => c.ok q b && allOK q bs cs
  | [], [] => true
  | _, _ => false

theorem findC_ok {n : ℕ} (q : Fin n → Q3) :
    ∀ (bs : List (List Bool)) (cs : List (FCert n)) (key : List Bool), allOK q bs cs = true → key ∈ bs →
      (findC bs cs key).ok q key = true
  | [], _, _, _, h => by simp at h
  | b :: bs, [], _, h, _ => by simp [allOK] at h
  | b :: bs, c :: cs, key, h, hk => by
    simp only [allOK, Bool.and_eq_true] at h
    simp only [findC]
    by_cases e : b = key
    · rw [if_pos e, ← e]; exact h.1
    · rw [if_neg e]
      exact findC_ok q bs cs key h.2 (by rcases List.mem_cons.1 hk with h' | h'; exact absurd h'.symm e; exact h')

section Sound

variable {n : ℕ} (L : Space →ₗ[ℝ] Space) (D : Q3 → Space)
  (hD : ∀ ν u, inner ℝ (D ν) (L (toSp u)) = (dotQ ν u : ℝ)) (q : Fin n → Q3)

include hD

theorem FCert.yes_sound {ν : Q3} {c : ℚ} {S : Finset (Fin n)} (h : (FCert.yes ν c).ok q (keyOf S) = true) :
    IsFaceSet (fun i => L (toSp (q i))) S := by
  simp only [FCert.ok, List.all_eq_true, List.mem_finRange, true_implies, bget_keyOf] at h
  refine ⟨D ν, c, fun i hi => ?_, fun i hi => ?_⟩
  · have := h i
    rw [if_pos (by simpa using hi)] at this
    rw [hD, show dotQ ν (q i) = c from by simpa using this]
  · have := h i
    rw [if_neg (by simpa using hi)] at this
    rw [hD]
    exact_mod_cast (by simpa using this : dotQ ν (q i) < c)

theorem FCert.no_sound {lam : Fin n → ℚ} {S : Finset (Fin n)} (h : (FCert.no lam).ok q (keyOf S) = true) :
    ¬ IsFaceSet (fun i => L (toSp (q i))) S := by
  simp only [FCert.ok, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_finRange, forall_const,
    true_and, Bool.or_eq_true, bget_keyOf, beq_iff_eq, List.sum_ofFn, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨h0, ⟨j, hjS, hjl⟩⟩, hs⟩, hx⟩, hy⟩, hz⟩ := h
  rintro ⟨ν, c, h1, h2⟩
  have hc : ∀ r : Fin 3, (∑ i, (lam i : ℝ) • toSp (q i)) r = ∑ i, (lam i : ℝ) * (q i r : ℝ) := by
    intro r
    have := map_sum (EuclideanSpace.proj r : Space →L[ℝ] ℝ) (fun i => (lam i : ℝ) • toSp (q i)) Finset.univ
    simpa using this
  have hsum : ∑ i, (lam i : ℝ) • toSp (q i) = 0 := by
    ext r
    rw [hc]
    fin_cases r
    · simp only [Fin.zero_eta, PiLp.zero_apply]; exact_mod_cast hx
    · simp only [Fin.mk_one, PiLp.zero_apply]; exact_mod_cast hy
    · simp only [Fin.reduceFinMk, PiLp.zero_apply]; exact_mod_cast hz
  have e1 : ∑ i, (lam i : ℝ) * inner ℝ ν (L (toSp (q i))) =
      inner ℝ ν (L (∑ i, (lam i : ℝ) • toSp (q i))) := by
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, real_inner_smul_right]
  have e2 : ∑ i, (lam i : ℝ) = 0 := by exact_mod_cast hs
  have key : ∑ i, (lam i : ℝ) * (inner ℝ ν (L (toSp (q i))) - c) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, e1, hsum, map_zero, inner_zero_right, ← Finset.sum_mul, e2,
      zero_mul, sub_zero]
  have ht : ∀ i, (lam i : ℝ) * (inner ℝ ν (L (toSp (q i))) - c) ≤ 0 := by
    intro i
    by_cases hi : i ∈ S
    · rw [h1 i hi, sub_self, mul_zero]
    · have hl : (0 : ℝ) ≤ lam i := by
        rcases h0 i with h | h
        · exact absurd h hi
        · exact_mod_cast h
      exact mul_nonpos_of_nonneg_of_nonpos hl (by linarith [h2 i hi])
  have hj' : (lam j : ℝ) * (inner ℝ ν (L (toSp (q j))) - c) < 0 :=
    mul_neg_of_pos_of_neg (by exact_mod_cast hjl) (by linarith [h2 j hjS])
  have hneg : ∑ i, (lam i : ℝ) * (inner ℝ ν (L (toSp (q i))) - c) < 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have := Finset.sum_nonpos (fun i _ => ht i) (s := Finset.univ.erase j)
    linarith
  linarith

theorem FCert.skip_sound {S : Finset (Fin n)} (h : (FCert.skip : FCert n).ok q (keyOf S) = true) :
    S = ∅ ∨ S = Finset.univ := by
  simp only [FCert.ok, Bool.or_eq_true, List.all_eq_true, keyOf, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, Bool.not_eq_true', decide_eq_false_iff_not, id_eq, decide_eq_true_eq] at h
  rcases h with h | h
  · left; ext i; simpa using h i
  · right; ext i; simpa using h i

end Sound

/-- **the face count from a checked list of certificates** -/
theorem faceNum_cert {n : ℕ} (L : Space →ₗ[ℝ] Space) (D : Q3 → Space)
    (hD : ∀ ν u, inner ℝ (D ν) (L (toSp u)) = (dotQ ν u : ℝ)) (q : Fin n → Q3) (cs : List (FCert n))
    (hok : allOK q (allBools n) cs = true) (hv : ∀ i : Fin n, (findC (allBools n) cs (keyOf {i})).isYes = true)
    (k : ℕ) (hk : 1 ≤ k) :
    faceNum (convexHull ℝ (range fun i => L (toSp (q i)))) k =
      (Finset.univ.filter fun S : Finset (Fin n) =>
        S.card = k ∧ S ≠ Finset.univ ∧ (findC (allBools n) cs (keyOf S)).isYes = true).card := by
  classical
  set V : Fin n → Space := fun i => L (toSp (q i))
  have hcert : ∀ S : Finset (Fin n), (findC (allBools n) cs (keyOf S)).ok q (keyOf S) = true := fun S =>
    findC_ok q _ cs _ hok (ofFn_mem_allBools n _)
  have hyes : ∀ S : Finset (Fin n), (findC (allBools n) cs (keyOf S)).isYes = true → IsFaceSet V S := by
    intro S hS
    have h := hcert S
    generalize findC (allBools n) cs (keyOf S) = c at h hS
    cases c with
    | skip => simp [FCert.isYes] at hS
    | yes ν c => exact FCert.yes_sound L D hD q h
    | no lam => simp [FCert.isYes] at hS
  have hmax : ∀ i, ∃ ν : Space, ∀ j, j ≠ i → inner ℝ ν (V j) < inner ℝ ν (V i) := by
    intro i
    obtain ⟨ν, c, h1, h2⟩ := hyes {i} (hv i)
    exact ⟨ν, fun j hj => by rw [h1 i (Finset.mem_singleton_self i)]; exact h2 j (by simpa using hj)⟩
  rw [faceNum_hull V (injective_of_max V hmax) (extremePoints_hull V hmax) k hk]
  refine congrArg Finset.card (Finset.filter_congr fun S _ => ?_)
  refine and_congr_right fun hSk => and_congr_right fun hSu => ?_
  have h := hcert S
  constructor
  · intro hS
    generalize hc : findC (allBools n) cs (keyOf S) = c at h
    cases c with
    | skip =>
      rcases FCert.skip_sound L D hD q h with rfl | rfl
      · simp at hSk; omega
      · exact absurd rfl hSu
    | yes ν c => rfl
    | no lam => exact absurd hS (FCert.no_sound L D hD q h)
  · exact hyes S

/-- the number of vertices from the same certificates -/
theorem vertices_cert {n : ℕ} (L : Space →ₗ[ℝ] Space) (D : Q3 → Space)
    (hD : ∀ ν u, inner ℝ (D ν) (L (toSp u)) = (dotQ ν u : ℝ)) (q : Fin n → Q3) (cs : List (FCert n))
    (hok : allOK q (allBools n) cs = true) (hv : ∀ i : Fin n, (findC (allBools n) cs (keyOf {i})).isYes = true) :
    ((convexHull ℝ (range fun i => L (toSp (q i)))).extremePoints ℝ).ncard = n := by
  set V : Fin n → Space := fun i => L (toSp (q i))
  have hmax : ∀ i, ∃ ν : Space, ∀ j, j ≠ i → inner ℝ ν (V j) < inner ℝ ν (V i) := by
    intro i
    have h : (findC (allBools n) cs (keyOf {i})).ok q (keyOf {i}) = true :=
      findC_ok q _ cs _ hok (ofFn_mem_allBools n _)
    have hy := hv i
    generalize findC (allBools n) cs (keyOf {i}) = c at h hy
    cases c with
    | skip => simp [FCert.isYes] at hy
    | no lam => simp [FCert.isYes] at hy
    | yes ν c =>
      obtain ⟨ν', c', h1, h2⟩ := FCert.yes_sound L D hD q h
      exact ⟨ν', fun j hj => by rw [h1 i (Finset.mem_singleton_self i)]; exact h2 j (by simpa using hj)⟩
  rw [extremePoints_hull V hmax, Set.ncard_range_of_injective (injective_of_max V hmax), Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-! ## The two frames -/

theorem inner_toSp_toSp (ν u : Q3) : inner ℝ (toSp ν) ((LinearMap.id : Space →ₗ[ℝ] Space) (toSp u)) = (dotQ ν u : ℝ) := by
  rw [LinearMap.id_apply, ← lin_eq_inner, lin_toSp]

/-- the dual point of a rational covector in the frame `hexLin` -/
noncomputable def dualHex (ν : Q3) : Space := !₂[(ν 0 : ℝ), (2 * (ν 1 : ℝ) - ν 0) / √3, ν 2]

theorem inner_dualHex (ν u : Q3) : inner ℝ (dualHex ν) (hexLin (toSp u)) = (dotQ ν u : ℝ) := by
  have h3 : √3 ≠ 0 := by positivity
  simp only [dualHex, hexLin, colMap_apply, dotQ, inner3]
  simp
  field_simp
  ring

/-! ## The cells of an entry from certificates -/

/-- the number of sets of `k` corner indices, not all, whose certificate is `yes` -/
def certCount {n : ℕ} (cs : List (FCert n)) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun S : Finset (Fin n) =>
    S.card = k ∧ S ≠ Finset.univ ∧ (findC (allBools n) cs (keyOf S)).isYes = true).card

/-- **an entry's cells hold when the certificate counts give them** -/
theorem holds_of_cert {n : ℕ} (sym : String) (P : Set Space) (e ft : ℕ) (L : Space →ₗ[ℝ] Space) (D : Q3 → Space)
    (hD : ∀ ν u, inner ℝ (D ν) (L (toSp u)) = (dotQ ν u : ℝ)) (q : Fin n → Q3) (cs : List (FCert n))
    (hP : P = convexHull ℝ (range fun i => L (toSp (q i)))) (hok : allOK q (allBools n) cs = true)
    (hv : ∀ i : Fin n, (findC (allBools n) cs (keyOf {i})).isYes = true) (h2 : certCount cs 2 = e) (hn : n + 4 = e)
    (hf : ∑ k ∈ Finset.Icc 3 8, certCount cs k = 6) (ht : ft = 0 ∨ (1 ≤ ft ∧ certCount cs ft = 6)) :
    HexaCell.holds ⟨sym, P, e, ft⟩ := by
  subst hP
  have hc := fun k hk => faceNum_cert L D hD q cs hok hv k hk
  unfold HexaCell.holds
  dsimp only
  refine ⟨by rw [hc 2 (by norm_num)]; exact h2, by rw [vertices_cert L D hD q cs hok hv]; exact hn, ?_, ?_⟩
  · rw [Finset.sum_congr rfl fun k hk => hc k (by simp only [Finset.mem_Icc] at hk; omega)]
    exact hf
  · rcases ht with h | ⟨h1, h⟩
    · exact Or.inl h
    · exact Or.inr (by rw [hc _ h1]; exact h)

end GoldbergRevisited
