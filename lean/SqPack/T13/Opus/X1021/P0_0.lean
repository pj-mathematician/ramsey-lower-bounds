import SqPack.T13.Opus.X1021.R0

/-! `R(10,21)`, block 1: no nine pairwise joined vertices with the highest one from 0 to 906. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1021

open PartialChain NeighbourMasks Fast

theorem part0_0 : part row0 1334 0 907 = true := by native_decide

end SqPack.T13.Opus.X1021
