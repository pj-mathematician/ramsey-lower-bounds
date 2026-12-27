import SqPack.T13.Opus.X1022.R0

/-! `R(10,22)`, block 1: no nine pairwise joined vertices with the highest one from 1244 to 1446. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1022

open PartialChain NeighbourMasks Fast

theorem part0_2 : part row0 1447 1244 1447 = true := by native_decide

end SqPack.T13.Opus.X1022
