module

public import GoldbergRevisited.DehnControls
public import GoldbergRevisited.DehnSecondControls
/-! Failing controls for the Dehn invariants (Proposition 6) and the second rational point: wrong claims, each "proved"
the way the true statements are proved. Every `example` below must be REJECTED (nine examples, each with an error).
Run: `lake env lean checks/DehnControl.lean`. -/
open GoldbergRevisited DehnCanon.Library

-- 5-IX outside its range
example : dehnSet (goldberg5IX 3) = 0 := goldberg5IX_dehnSet 3 (by norm_num) (by norm_num)
-- 5-VIII-1 with the width changed below 3 h c
example : dehnSet (goldberg5VIII1 1 (1 / 2) 1) = 0 := goldberg5VIII1_dehnSet 1 (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
-- the half-space certificate of 6-VI with a changed offset
example : ({ pp_hvi with fb := (pp_hvi.fb.getD 0 0 + 1) :: pp_hvi.fb.tail } : PCert).check = true := by decide +kernel
-- 6-I with a changed parameter does not match the certificate piece
example : dehnSet (goldberg6I 4 5 3 1 2 1 1 4) = 0 :=
  d6ICert_piece ▸ d6ICert.dehnSet_piece' d6ICert_check pp_d6I pp_d6I_check (by decide +kernel)
-- 6-II-1 with a changed parameter does not match the fraction certificate
example : dehnSet (goldberg6II1 2 1 (1 / 4) 4) = 0 := by
  have e : hullL fc6II1.corners = goldberg6II1 2 1 (1 / 4) 4 := by fill_piece g6II1_hull, c6II1, q6II1
  rw [← e]
  exact fc6II1.dehn_down fc6II1_check pq_6II1 pq_6II1_check (by decide +kernel) (by decide)
    (fc6II1.parent_dehn_of_cert fc6II1_check tr6II1Cert tr6II1Cert_check (by decide +kernel))
-- 6-I at the second point with one parameter changed does not match the certificate piece
example : dehnSet (goldberg6I 3 4 4 (-1) 2 2 (-1) 5) = 0 :=
  s6ICert_piece ▸ s6ICert.dehnSet_piece' s6ICert_check pp_s6I pp_s6I_check (by decide +kernel)
-- the first point is not the piece of the second-point certificate
example : FillsSpaceDirect (goldberg6X 2 0 (1 / 3)) := s6XCert_piece ▸ Cert.fillsSpaceDirect s6XCert_check s6XCert_proper
-- the certificate of 6-X at the second point with a changed period vector, claimed true
example : ({ s6XCert with basis := ![![-3, -1, -1], ![-1, -3, -1], ![1, 1, 4]] } : Cert).check = true := by decide +kernel
-- the second-point piece of 6-IV-1 against the half-space certificate of the first point
example : dehnSet (goldberg6IV1 (1 / 3) (1 / 5) (3 / 2)) = 0 :=
  s6IV1Cert_piece ▸ s6IV1Cert.dehnSet_piece' s6IV1Cert_check pp_d6IV1 pp_d6IV1_check (by decide +kernel)
