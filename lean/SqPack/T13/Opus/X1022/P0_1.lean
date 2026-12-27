import SqPack.T13.Opus.X1022.R0

/-! `R(10,22)`, block 1: no nine pairwise joined vertices with the highest one from 984 to 1243. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1022

open PartialChain NeighbourMasks Fast

theorem part0_1 : part row0 1447 984 1244 = true := by native_decide

end SqPack.T13.Opus.X1022
