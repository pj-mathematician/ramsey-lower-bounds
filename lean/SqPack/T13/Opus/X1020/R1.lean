import SqPack.T13.Opus.PassRun
import SqPack.T13.Opus.X1020.Data

/-! `R(10,20)`: the 1093 vertices joined to a vertex of block 12, their order and rows. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1020

open PartialChain NeighbourMasks Fast

def verts1 : Array R4.Point := (hood 134 rule 12).toArray
def place1 : Array ℕ := ColourLift.places 134 (verts1.toList.map fun p => 21 * p.1 + p.2.val)
def row1 : Array ℕ := lowerOf 134 rule verts1

theorem fine1 : fine 134 rule 12 place1 row1 1093 = true := by native_decide

end SqPack.T13.Opus.X1020
