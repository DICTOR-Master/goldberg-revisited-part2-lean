module

public import GoldbergRevisited.HexaProp6

@[expose] public section

/-!
# Negative controls for Proposition 6 and Theorem 2 (paper #134)

1. **The printed edge count of 6-XIV fails**: the certificates count 11 edges, not 12 (`xiv_count_not_12`), and the
   row of `hexaTable` fails `HexaCell.holds` (in `Challenge`, `goldberg6XIV_edges`).
2. **A wrong face certificate is rejected**: changing the level of the first `yes` certificate of 6-I from `0` to
   `1` makes the check fail (`f6I_bad_fails`).
3. **The chirality search fails for achiral pieces**: run on the corners of 6-VI (five) and 6-XII (eight), which a
   reflection maps onto themselves, the search finds a corner map keeping the distances and reversing the
   orientation (`chk5_6VI_fails`, `chk8_6XII_fails`).
4. **The direct check fails for a certificate with a mirror copy**: the direct certificate of 6-I with its first
   motion replaced by the reflection `x ↦ -x` is rejected by `properOK` (`d6I_mirror_not_proper`).
-/

namespace GoldbergRevisited

/-- the constant polynomial corners of rational corners -/
def cpOf {n : ℕ} (q : Fin n → Q3) : Fin n → PV := fun i k => [q i k]

theorem xiv_count_not_12 : certCount f6XIV 2 ≠ 12 := by decide +kernel

theorem f6I_bad_fails : allOK q6I (allBools 8) (f6I.set 1 (.yes ![-6, -9, -7] 1)) = false := by decide +kernel

theorem chk5_6VI_fails : chk5 (.bnd 0 1) (dT gE (cpOf q6VI)) (oT (cpOf q6VI)) = false := by decide +kernel

theorem chk8_6XII_fails : chk8 (.bnd 0 1) (dT gE (cpOf q6XII)) (oT (cpOf q6XII)) = false := by decide +kernel

/-- the direct certificate of 6-I with its first motion replaced by the reflection `x ↦ -x` -/
def d6IMirrorCert : Cert where
  corners := d6ICorners
  m := 2
  mot := ![⟨![![-1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩, d6IMots 1]
  basis := d6IBasis
  reach := 1
  normals := d6INormals
  tets := d6ICert.tets

theorem d6I_mirror_not_proper : d6IMirrorCert.properOK = false := by decide +kernel

end GoldbergRevisited
