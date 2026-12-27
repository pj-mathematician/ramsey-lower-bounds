import SqPack.T13.Opus.X1020.R1

/-! `R(10,20)`, block 12: no nine pairwise joined vertices with the highest one from 853 to 1092. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1020

open PartialChain NeighbourMasks Fast

theorem part1_1 : part row1 1093 853 1093 = true := by native_decide

end SqPack.T13.Opus.X1020
