import SqPack.T13.Opus.X1019.R2

/-! `R(10,19)`, block 120: no nine pairwise joined vertices with the highest one from 839 to 1075. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1019

open PartialChain NeighbourMasks Fast

theorem part2_1 : part row2 1076 839 1076 = true := by native_decide

end SqPack.T13.Opus.X1019
