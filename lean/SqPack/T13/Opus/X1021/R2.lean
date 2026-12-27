import SqPack.T13.Opus.PassRun
import SqPack.T13.Opus.X1021.Data

/-! `R(10,21)`: the 1302 vertices joined to a vertex of block 146, their order and rows. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1021

open PartialChain NeighbourMasks Fast

def verts2 : Array R4.Point := (hood 147 rule 146).reverse.toArray
def place2 : Array ℕ := ColourLift.places 147 (verts2.toList.map fun p => 21 * p.1 + p.2.val)
def row2 : Array ℕ := lowerOf 147 rule verts2

theorem fine2 : fine 147 rule 146 place2 row2 1302 = true := by native_decide

end SqPack.T13.Opus.X1021
