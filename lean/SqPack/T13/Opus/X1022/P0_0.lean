import SqPack.T13.Opus.X1022.R0

/-! `R(10,22)`, block 1: no nine pairwise joined vertices with the highest one from 0 to 983. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1022

open PartialChain NeighbourMasks Fast

theorem part0_0 : part row0 1447 0 984 = true := by native_decide

end SqPack.T13.Opus.X1022
