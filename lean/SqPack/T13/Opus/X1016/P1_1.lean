import SqPack.T13.Opus.X1016.R1

/-! `R(10,16)`, block 73: no nine pairwise joined vertices with the highest one from 612 to 784. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1016

open PartialChain NeighbourMasks Fast

theorem part1_1 : part row1 785 612 785 = true := by native_decide

end SqPack.T13.Opus.X1016
