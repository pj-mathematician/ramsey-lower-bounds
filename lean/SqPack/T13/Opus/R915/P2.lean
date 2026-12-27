import SqPack.T13.Opus.R915.Base

/-! Pattern check for R(9,15) >= 1225, part 2 of 4. -/

namespace SqPack.T13.Opus.R915

theorem part2 : Double.redPart 4 2 edge nbr = true := by native_decide

end SqPack.T13.Opus.R915
