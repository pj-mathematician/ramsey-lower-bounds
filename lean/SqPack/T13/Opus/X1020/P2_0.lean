import SqPack.T13.Opus.X1020.R2

/-! `R(10,20)`, block 133: no nine pairwise joined vertices with the highest one from 0 to 926. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1020

open PartialChain NeighbourMasks Fast

theorem part2_0 : part row2 1189 0 927 = true := by native_decide

end SqPack.T13.Opus.X1020
