import SqPack.T13.Opus.R919.Base

/-! Pattern check for R(9,19) >= 2089, part 2 of 8. -/

namespace SqPack.T13.Opus.R919

theorem part2 : Double.redPart 8 2 edge nbr = true := by native_decide

end SqPack.T13.Opus.R919
