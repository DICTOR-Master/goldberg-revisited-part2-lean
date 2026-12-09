module

public import GoldbergRevisited.HexaBasic
public import GoldbergRevisited.HexaCertXVI
public import GoldbergRevisited.Statement

@[expose] public section

/-!
# Goldberg's 6-XVI (double triangular pyramid, the clam): fills space

The clam (M. Goldberg, Several new space-filling polyhedra, Geom. Dedicata 5 (1976) §2; On the space-filling
hexahedra, Geom. Dedicata 6 (1977) §9): two Sommerville No. 4 tetrahedra joined at a face, corners `(-1, 0, 0)`,
`(1, 0, 0)`, `(0, 1, 1)`, `(0, 0, 1/2)`, `(0, 1/2, 0)`. The tiling: the Sommerville No. 1 honeycomb, every No. 1
tetrahedron divided into four No. 4 from its centre, and the two No. 4 on each face fused into a clam: twelve
copies per period of the body-centred cubic lattice spanned by `(2, 0, 0)`, `(0, 2, 0)`, `(1, 1, 1)`. Certificate
`hxviCert` (`scripts/hexa_certs.py`), checked by `decide +kernel` in parts.
-/

namespace GoldbergRevisited

open Set


/-! ## The piece -/

theorem hxviCert_piece : hxviCert.piece = goldberg6XVI := by
  rw [Cert.piece, hullL, goldberg6XVI]
  congr 1
  simp only [hxviCert, hxviCorners, cornerSet_cons, cornerSet_nil, insert_empty_eq, toSp_lit]
  norm_num

/-- **6-XVI fills space** -/
theorem goldberg6XVI_fillsSpace : FillsSpace goldberg6XVI :=
  hxviCert_piece ▸ Cert.fillsSpace hxviCert_check

end GoldbergRevisited
