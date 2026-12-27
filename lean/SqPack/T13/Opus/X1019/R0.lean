import SqPack.T13.Opus.PassRun
import SqPack.T13.Opus.X1019.Data

/-! `R(10,19)`: the 1108 vertices joined to a vertex of block 1, their order and rows. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1019

open PartialChain NeighbourMasks Fast

def verts0 : Array R4.Point := (hood 121 rule 1).toArray
def place0 : Array ℕ := ColourLift.places 121 (verts0.toList.map fun p => 21 * p.1 + p.2.val)
def row0 : Array ℕ := lowerOf 121 rule verts0

theorem fine0 : fine 121 rule 1 place0 row0 1108 = true := by native_decide

end SqPack.T13.Opus.X1019
