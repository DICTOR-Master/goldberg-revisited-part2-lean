module

public import GoldbergRevisited.HexaBasic

@[expose] public section

/-!
# The certificate for Goldberg's 6-IX, checked in parts

See `HexaIX.lean` for the piece and the construction. This module does not import the statement
module, so changes there do not re-run these kernel checks.
-/

namespace GoldbergRevisited

open Set

/-- the corners -/
def hixCorners : List Q3 := [![1, 1, 1], ![1, 1, -1], ![1, 0, 0], ![0, 1, 0], ![0, 0, 0]]

/-- the 12 placed copies -/
def hixMots : Fin 12 → Mot := ![
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]], ![0, 0, 0]⟩,
  ⟨![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]], ![0, 0, 0]⟩,
  ⟨![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]], ![0, 0, 0]⟩,
  ⟨![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]], ![0, 0, 0]⟩,
  ⟨![![-1, 0, 0], ![0, 0, 1], ![0, 1, 0]], ![0, 0, 0]⟩,
  ⟨![![-1, 0, 0], ![0, 0, -1], ![0, -1, 0]], ![0, 0, 0]⟩,
  ⟨![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]], ![0, 0, 0]⟩,
  ⟨![![0, 0, 1], ![-1, 0, 0], ![0, -1, 0]], ![0, 0, 0]⟩,
  ⟨![![0, 0, -1], ![1, 0, 0], ![0, -1, 0]], ![0, 0, 0]⟩,
  ⟨![![0, 0, -1], ![-1, 0, 0], ![0, 1, 0]], ![0, 0, 0]⟩]

/-- the candidate normals -/
def hixNormals : List Q3 :=
  [![1, 0, 0], ![0, 1, 0], ![0, 1, -1], ![0, 1, 1], ![0, 0, 1], ![1, 0, -1], ![1, 0, 1], ![1, 1, 0], ![1, -1, 0]]

/-- the period basis -/
def hixBasis : Fin 3 → Q3 := ![![-2, 0, 0], ![0, -2, 0], ![0, 0, 2]]

def hixCert : Cert where
  corners := hixCorners
  m := 12
  mot := hixMots
  basis := hixBasis
  reach := 1
  normals := hixNormals
  tets := [(0, 1, 2, 4), (0, 1, 4, 3)]

/-! ## The certificate check, in parts (each kernel evaluation small) -/

theorem hixCert_rest : (hixCert.orthoOK && hixCert.normalsOK && hixCert.detOK && hixCert.tetsIdxOK &&
    hixCert.tetSepOK && hixCert.volOK) = true := by decide +kernel

theorem hixCert_reach0 : (hixCert.allCorners.all fun u => hixCert.allCorners.all fun w =>
    decide (dotQ (hixCert.dual 0) u - dotQ (hixCert.dual 0) w < ((hixCert.reach : ℚ) + 1) * hixCert.delta)) = true := by
  decide +kernel

theorem hixCert_reach1 : (hixCert.allCorners.all fun u => hixCert.allCorners.all fun w =>
    decide (dotQ (hixCert.dual 1) u - dotQ (hixCert.dual 1) w < ((hixCert.reach : ℚ) + 1) * hixCert.delta)) = true := by
  decide +kernel

theorem hixCert_reach2 : (hixCert.allCorners.all fun u => hixCert.allCorners.all fun w =>
    decide (dotQ (hixCert.dual 2) u - dotQ (hixCert.dual 2) w < ((hixCert.reach : ℚ) + 1) * hixCert.delta)) = true := by
  decide +kernel

theorem hixCert_row0 : hixCert.sepRow ⟨0, by decide⟩ = true := by decide +kernel

theorem hixCert_row1 : hixCert.sepRow ⟨1, by decide⟩ = true := by decide +kernel

theorem hixCert_row2 : hixCert.sepRow ⟨2, by decide⟩ = true := by decide +kernel

theorem hixCert_row3 : hixCert.sepRow ⟨3, by decide⟩ = true := by decide +kernel

theorem hixCert_row4 : hixCert.sepRow ⟨4, by decide⟩ = true := by decide +kernel

theorem hixCert_row5 : hixCert.sepRow ⟨5, by decide⟩ = true := by decide +kernel

theorem hixCert_row6 : hixCert.sepRow ⟨6, by decide⟩ = true := by decide +kernel

theorem hixCert_row7 : hixCert.sepRow ⟨7, by decide⟩ = true := by decide +kernel

theorem hixCert_row8 : hixCert.sepRow ⟨8, by decide⟩ = true := by decide +kernel

theorem hixCert_row9 : hixCert.sepRow ⟨9, by decide⟩ = true := by decide +kernel

theorem hixCert_row10 : hixCert.sepRow ⟨10, by decide⟩ = true := by decide +kernel

theorem hixCert_row11 : hixCert.sepRow ⟨11, by decide⟩ = true := by decide +kernel


/-- **the certificate checks** (assembled from the parts) -/
theorem hixCert_check : hixCert.check = true :=
  Cert.check_of_parts hixCert_rest
    (Cert.reachOK_of fun r => by fin_cases r; exacts [hixCert_reach0, hixCert_reach1, hixCert_reach2])
    (fun ⟨i, hi⟩ => by
      have hi' : i < 12 := hi
      interval_cases i
      exacts [hixCert_row0, hixCert_row1, hixCert_row2, hixCert_row3, hixCert_row4, hixCert_row5, hixCert_row6, hixCert_row7, hixCert_row8, hixCert_row9, hixCert_row10, hixCert_row11])

end GoldbergRevisited
