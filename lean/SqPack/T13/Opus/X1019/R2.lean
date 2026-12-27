import SqPack.T13.Opus.PassRun
import SqPack.T13.Opus.X1019.Data

/-! `R(10,19)`: the 1076 vertices joined to a vertex of block 120, their order and rows. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1019

open PartialChain NeighbourMasks Fast

def verts2 : Array R4.Point := (hood 121 rule 120).reverse.toArray
def place2 : Array ℕ := ColourLift.places 121 (verts2.toList.map fun p => 21 * p.1 + p.2.val)
def row2 : Array ℕ := lowerOf 121 rule verts2

theorem fine2 : fine 121 rule 120 place2 row2 1076 = true := by native_decide

end SqPack.T13.Opus.X1019
