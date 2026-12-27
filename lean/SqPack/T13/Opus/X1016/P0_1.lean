import SqPack.T13.Opus.X1016.R0

/-! `R(10,16)`, block 14: no nine pairwise joined vertices with the highest one from 575 to 736. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1016

open PartialChain NeighbourMasks Fast

theorem part0_1 : part row0 737 575 737 = true := by native_decide

end SqPack.T13.Opus.X1016
