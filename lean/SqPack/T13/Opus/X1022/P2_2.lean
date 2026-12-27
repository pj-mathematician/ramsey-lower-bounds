import SqPack.T13.Opus.X1022.R2

/-! `R(10,22)`, block 159: no nine pairwise joined vertices with the highest one from 1217 to 1414. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1022

open PartialChain NeighbourMasks Fast

theorem part2_2 : part row2 1415 1217 1415 = true := by native_decide

end SqPack.T13.Opus.X1022
