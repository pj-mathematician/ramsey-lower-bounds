import SqPack.T13.Opus.PassRun
import SqPack.T13.Opus.X1022.Data

/-! `R(10,22)`: the 1415 vertices joined to a vertex of block 159, their order and rows. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1022

open PartialChain NeighbourMasks Fast

def verts2 : Array R4.Point := (hood 160 rule 159).reverse.toArray
def place2 : Array ℕ := ColourLift.places 160 (verts2.toList.map fun p => 21 * p.1 + p.2.val)
def row2 : Array ℕ := lowerOf 160 rule verts2

theorem fine2 : fine 160 rule 159 place2 row2 1415 = true := by native_decide

end SqPack.T13.Opus.X1022
