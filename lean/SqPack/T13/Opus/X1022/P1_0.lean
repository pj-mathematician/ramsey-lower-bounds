import SqPack.T13.Opus.X1022.R1

/-! `R(10,22)`, block 12: no nine pairwise joined vertices with the highest one from 0 to 874. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1022

open PartialChain NeighbourMasks Fast

theorem part1_0 : part row1 1287 0 875 = true := by native_decide

end SqPack.T13.Opus.X1022
