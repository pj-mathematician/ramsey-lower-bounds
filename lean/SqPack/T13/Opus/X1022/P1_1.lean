import SqPack.T13.Opus.X1022.R1

/-! `R(10,22)`, block 12: no nine pairwise joined vertices with the highest one from 875 to 1106. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1022

open PartialChain NeighbourMasks Fast

theorem part1_1 : part row1 1287 875 1107 = true := by native_decide

end SqPack.T13.Opus.X1022
