import SqPack.T13.Opus.X1019.R1

/-! `R(10,19)`, block 12: no nine pairwise joined vertices with the highest one from 0 to 995. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1019

open PartialChain NeighbourMasks Fast

theorem part1_0 : part row1 996 0 996 = true := by native_decide

end SqPack.T13.Opus.X1019
