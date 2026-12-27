import SqPack.T13.Opus.X1016.Data

/-! `R(10,16)`: the 737 vertices joined to a vertex of block 14, their order and rows. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1016

open PartialChain NeighbourMasks Fast

def verts0 : Array R4.Point := (hood 82 rule 14).toArray
def place0 : Array ℕ := ColourLift.places 82 (verts0.toList.map fun p => 21 * p.1 + p.2.val)
def row0 : Array ℕ := lowerOf 82 rule verts0

theorem fine0 : fine 82 rule 14 place0 row0 737 = true := by native_decide

end SqPack.T13.Opus.X1016
