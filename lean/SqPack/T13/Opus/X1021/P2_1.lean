import SqPack.T13.Opus.X1021.R2

/-! `R(10,21)`, block 146: no nine pairwise joined vertices with the highest one from 885 to 1119. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1021

open PartialChain NeighbourMasks Fast

theorem part2_1 : part row2 1302 885 1120 = true := by native_decide

end SqPack.T13.Opus.X1021
