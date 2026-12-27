import SqPack.T13.Opus.R920b.Base

/-! Pattern check for R(9,20) >= 2269, part 1 of 12. -/

namespace SqPack.T13.Opus.R920b

theorem part1 : Double.redPart 12 1 edge nbr = true := by native_decide

end SqPack.T13.Opus.R920b
