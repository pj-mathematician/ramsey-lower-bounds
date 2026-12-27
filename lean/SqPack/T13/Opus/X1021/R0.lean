import SqPack.T13.Opus.PassRun
import SqPack.T13.Opus.X1021.Data

/-! `R(10,21)`: the 1334 vertices joined to a vertex of block 1, their order and rows. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1021

open PartialChain NeighbourMasks Fast

def verts0 : Array R4.Point := (hood 147 rule 1).toArray
def place0 : Array ℕ := ColourLift.places 147 (verts0.toList.map fun p => 21 * p.1 + p.2.val)
def row0 : Array ℕ := lowerOf 147 rule verts0

theorem fine0 : fine 147 rule 1 place0 row0 1334 = true := by native_decide

end SqPack.T13.Opus.X1021
