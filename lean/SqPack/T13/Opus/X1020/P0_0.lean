import SqPack.T13.Opus.X1020.R0

/-! `R(10,20)`, block 1: no nine pairwise joined vertices with the highest one from 0 to 951. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1020

open PartialChain NeighbourMasks Fast

theorem part0_0 : part row0 1221 0 952 = true := by native_decide

end SqPack.T13.Opus.X1020
