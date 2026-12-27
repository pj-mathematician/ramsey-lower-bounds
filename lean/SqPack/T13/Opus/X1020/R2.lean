import SqPack.T13.Opus.PassRun
import SqPack.T13.Opus.X1020.Data

/-! `R(10,20)`: the 1189 vertices joined to a vertex of block 133, their order and rows. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1020

open PartialChain NeighbourMasks Fast

def verts2 : Array R4.Point := (hood 134 rule 133).reverse.toArray
def place2 : Array ℕ := ColourLift.places 134 (verts2.toList.map fun p => 21 * p.1 + p.2.val)
def row2 : Array ℕ := lowerOf 134 rule verts2

theorem fine2 : fine 134 rule 133 place2 row2 1189 = true := by native_decide

end SqPack.T13.Opus.X1020
