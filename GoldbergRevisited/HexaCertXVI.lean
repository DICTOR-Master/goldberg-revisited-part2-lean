module

public import GoldbergRevisited.HexaBasic

@[expose] public section

/-!
# The certificate for Goldberg's 6-XVI, checked in parts

See `HexaXVI.lean` for the piece and the construction. This module does not import the statement
module, so changes there do not re-run these kernel checks.
-/

namespace GoldbergRevisited

open Set

/-- the corners -/
def hxviCorners : List Q3 := [![-1, 0, 0], ![1, 0, 0], ![0, 1, 1], ![0, 0, 1 / 2], ![0, 1 / 2, 0]]

/-- the 12 placed copies -/
def hxviMots : Fin 12 → Mot := ![
  ⟨![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]], ![0, 0, 0]⟩,
  ⟨![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]], ![-1, -1, 1]⟩,
  ⟨![![0, -1, 0], ![0, 0, -1], ![-1, 0, 0]], ![-1, 0, 1]⟩,
  ⟨![![0, 1, 0], ![0, 0, -1], ![-1, 0, 0]], ![-1, 0, 1]⟩,
  ⟨![![1, 0, 0], ![0, 0, -1], ![0, -1, 0]], ![1, 1, 1]⟩,
  ⟨![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]], ![0, 0, 0]⟩,
  ⟨![![0, -1, 0], ![0, 0, 1], ![1, 0, 0]], ![1, 0, 1]⟩,
  ⟨![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]], ![-1, 0, 1]⟩,
  ⟨![![0, -1, 0], ![1, 0, 0], ![0, 0, -1]], ![0, 0, 1]⟩,
  ⟨![![0, 1, 0], ![1, 0, 0], ![0, 0, -1]], ![0, 0, 1]⟩,
  ⟨![![0, -1, 0], ![-1, 0, 0], ![0, 0, 1]], ![0, 0, 1]⟩,
  ⟨![![0, 1, 0], ![-1, 0, 0], ![0, 0, 1]], ![0, 0, 1]⟩]

/-- the candidate normals -/
def hxviNormals : List Q3 :=
  [![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![1, 1, -2], ![1, -2, -1], ![1, 2, -1], ![1, 2, 1], ![1, -2, 1], ![1, 1, 2], ![1, -1, 2], ![1, -1, -2], ![2, -1, 1], ![2, -1, -1], ![2, 1, -1], ![2, 1, 1], ![0, 1, -1], ![0, 1, 1], ![1, -1, 0], ![1, 1, 0], ![1, 0, -1], ![1, 0, 1]]

/-- the period basis -/
def hxviBasis : Fin 3 → Q3 := ![![-1, -1, 1], ![-2, 0, 0], ![-1, -1, -1]]

def hxviCert : Cert where
  corners := hxviCorners
  m := 12
  mot := hxviMots
  basis := hxviBasis
  reach := 1
  normals := hxviNormals
  tets := [(0, 1, 2, 3), (0, 1, 4, 2)]

/-! ## The certificate check, in parts (each kernel evaluation small) -/

theorem hxviCert_rest : (hxviCert.orthoOK && hxviCert.normalsOK && hxviCert.detOK && hxviCert.tetsIdxOK &&
    hxviCert.tetSepOK && hxviCert.volOK) = true := by decide +kernel

theorem hxviCert_reach0 : (hxviCert.allCorners.all fun u => hxviCert.allCorners.all fun w =>
    decide (dotQ (hxviCert.dual 0) u - dotQ (hxviCert.dual 0) w < ((hxviCert.reach : ℚ) + 1) * hxviCert.delta)) = true := by
  decide +kernel

theorem hxviCert_reach1 : (hxviCert.allCorners.all fun u => hxviCert.allCorners.all fun w =>
    decide (dotQ (hxviCert.dual 1) u - dotQ (hxviCert.dual 1) w < ((hxviCert.reach : ℚ) + 1) * hxviCert.delta)) = true := by
  decide +kernel

theorem hxviCert_reach2 : (hxviCert.allCorners.all fun u => hxviCert.allCorners.all fun w =>
    decide (dotQ (hxviCert.dual 2) u - dotQ (hxviCert.dual 2) w < ((hxviCert.reach : ℚ) + 1) * hxviCert.delta)) = true := by
  decide +kernel

theorem hxviCert_row0 : hxviCert.sepRow ⟨0, by decide⟩ = true := by decide +kernel

theorem hxviCert_row1 : hxviCert.sepRow ⟨1, by decide⟩ = true := by decide +kernel

theorem hxviCert_row2 : hxviCert.sepRow ⟨2, by decide⟩ = true := by decide +kernel

theorem hxviCert_row3 : hxviCert.sepRow ⟨3, by decide⟩ = true := by decide +kernel

theorem hxviCert_row4 : hxviCert.sepRow ⟨4, by decide⟩ = true := by decide +kernel

theorem hxviCert_row5 : hxviCert.sepRow ⟨5, by decide⟩ = true := by decide +kernel

theorem hxviCert_row6 : hxviCert.sepRow ⟨6, by decide⟩ = true := by decide +kernel

theorem hxviCert_row7 : hxviCert.sepRow ⟨7, by decide⟩ = true := by decide +kernel

theorem hxviCert_row8 : hxviCert.sepRow ⟨8, by decide⟩ = true := by decide +kernel

theorem hxviCert_row9 : hxviCert.sepRow ⟨9, by decide⟩ = true := by decide +kernel

theorem hxviCert_row10 : hxviCert.sepRow ⟨10, by decide⟩ = true := by decide +kernel

theorem hxviCert_row11 : hxviCert.sepRow ⟨11, by decide⟩ = true := by decide +kernel


/-- **the certificate checks** (assembled from the parts) -/
theorem hxviCert_check : hxviCert.check = true :=
  Cert.check_of_parts hxviCert_rest
    (Cert.reachOK_of fun r => by fin_cases r; exacts [hxviCert_reach0, hxviCert_reach1, hxviCert_reach2])
    (fun ⟨i, hi⟩ => by
      have hi' : i < 12 := hi
      interval_cases i
      exacts [hxviCert_row0, hxviCert_row1, hxviCert_row2, hxviCert_row3, hxviCert_row4, hxviCert_row5, hxviCert_row6, hxviCert_row7, hxviCert_row8, hxviCert_row9, hxviCert_row10, hxviCert_row11])

end GoldbergRevisited
