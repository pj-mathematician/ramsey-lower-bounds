import SqPack.T13.Opus.X1016.Data

/-! `R(10,16)`: the 769 vertices joined to a vertex of block 81, their order and rows. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1016

open PartialChain NeighbourMasks Fast

def verts2 : Array R4.Point := (hood 82 rule 81).reverse.toArray
def place2 : Array ℕ := ColourLift.places 82 (verts2.toList.map fun p => 21 * p.1 + p.2.val)
def row2 : Array ℕ := lowerOf 82 rule verts2

theorem fine2 : fine 82 rule 81 place2 row2 769 = true := by native_decide

end SqPack.T13.Opus.X1016
