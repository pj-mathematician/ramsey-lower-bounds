import SqPack.T13.Opus.X1019.R0

/-! `R(10,19)`, block 1: no nine pairwise joined vertices with the highest one from 0 to 863. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1019

open PartialChain NeighbourMasks Fast

theorem part0_0 : part row0 1108 0 864 = true := by native_decide

end SqPack.T13.Opus.X1019
