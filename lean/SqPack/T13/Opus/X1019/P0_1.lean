import SqPack.T13.Opus.X1019.R0

/-! `R(10,19)`, block 1: no nine pairwise joined vertices with the highest one from 864 to 1107. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1019

open PartialChain NeighbourMasks Fast

theorem part0_1 : part row0 1108 864 1108 = true := by native_decide

end SqPack.T13.Opus.X1019
