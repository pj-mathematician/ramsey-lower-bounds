import SqPack.T13.Opus.X1016.Data

/-! `R(10,16)`: the 785 vertices joined to a vertex of block 73, their order and rows. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1016

open PartialChain NeighbourMasks Fast

def verts1 : Array R4.Point := (hood 82 rule 73).reverse.toArray
def place1 : Array ℕ := ColourLift.places 82 (verts1.toList.map fun p => 21 * p.1 + p.2.val)
def row1 : Array ℕ := lowerOf 82 rule verts1

theorem fine1 : fine 82 rule 73 place1 row1 785 = true := by native_decide

end SqPack.T13.Opus.X1016
