import SqPack.T13.Opus.R915.Base

/-! Pattern check for R(9,15) >= 1225, part 0 of 4. -/

namespace SqPack.T13.Opus.R915

theorem part0 : Double.redPart 4 0 edge nbr = true := by native_decide

end SqPack.T13.Opus.R915
