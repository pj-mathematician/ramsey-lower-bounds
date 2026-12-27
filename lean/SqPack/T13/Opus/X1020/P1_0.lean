import SqPack.T13.Opus.X1020.R1

/-! `R(10,20)`, block 12: no nine pairwise joined vertices with the highest one from 0 to 852. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1020

open PartialChain NeighbourMasks Fast

theorem part1_0 : part row1 1093 0 853 = true := by native_decide

end SqPack.T13.Opus.X1020
