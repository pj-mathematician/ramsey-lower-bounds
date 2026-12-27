import SqPack.T13.Opus.X1016.R0

/-! `R(10,16)`, block 14: no nine pairwise joined vertices with the highest one from 0 to 574. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1016

open PartialChain NeighbourMasks Fast

theorem part0_0 : part row0 737 0 575 = true := by native_decide

end SqPack.T13.Opus.X1016
