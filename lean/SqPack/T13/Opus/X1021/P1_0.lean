import SqPack.T13.Opus.X1021.R1

/-! `R(10,21)`, block 12: no nine pairwise joined vertices with the highest one from 0 to 927. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1021

open PartialChain NeighbourMasks Fast

theorem part1_0 : part row1 1190 0 928 = true := by native_decide

end SqPack.T13.Opus.X1021
