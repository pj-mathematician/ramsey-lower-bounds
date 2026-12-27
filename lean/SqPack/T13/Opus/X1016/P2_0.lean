import SqPack.T13.Opus.X1016.R2

/-! `R(10,16)`, block 81: no nine pairwise joined vertices with the highest one from 0 to 599. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1016

open PartialChain NeighbourMasks Fast

theorem part2_0 : part row2 769 0 600 = true := by native_decide

end SqPack.T13.Opus.X1016
