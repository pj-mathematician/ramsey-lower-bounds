import SqPack.T13.Opus.X1021.R0

/-! `R(10,21)`, block 1: no nine pairwise joined vertices with the highest one from 1147 to 1333. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1021

open PartialChain NeighbourMasks Fast

theorem part0_2 : part row0 1334 1147 1334 = true := by native_decide

end SqPack.T13.Opus.X1021
