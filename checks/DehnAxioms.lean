module

public import Solution
public import GoldbergRevisited.DehnControls
public import GoldbergRevisited.DehnSecondControls
/-! The axioms of the theorems on the Dehn invariants (Proposition 6) and of their controls: each must depend only on
`propext`, `Classical.choice` and `Quot.sound`. Run: `lake env lean checks/DehnAxioms.lean`. -/

#print axioms GoldbergRevisited.Hexahedra.periodicTiling_dehnSet
#print axioms GoldbergRevisited.Hexahedra.goldbergHexahedra_dehnSet
#print axioms GoldbergRevisited.Hexahedra.goldbergHexahedra_second
#print axioms GoldbergRevisited.dehnSet_eq_zero_of_periodic
#print axioms GoldbergRevisited.dehnSet_eq_zero_of_parts
#print axioms GoldbergRevisited.isPoly_of_split2
#print axioms GoldbergRevisited.tetra_no_periodic_tiling
#print axioms GoldbergRevisited.control_pcert_offset
#print axioms GoldbergRevisited.control_pcert_corner
#print axioms GoldbergRevisited.control_sameQ
#print axioms GoldbergRevisited.control_cert_period
#print axioms GoldbergRevisited.control_parent
#print axioms GoldbergRevisited.control_second_sameQ
#print axioms GoldbergRevisited.control_second_sameQ_X
#print axioms GoldbergRevisited.control_second_period
#print axioms GoldbergRevisited.control_second_corner
#print axioms GoldbergRevisited.control_second_mirror
#print axioms GoldbergRevisited.control_second_pcert
