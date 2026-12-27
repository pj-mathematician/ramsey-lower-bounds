import SqPack.T13.Opus.R921.Base

/-! Pattern check for R(9,21) >= 2521, part 2 of 8. -/

namespace SqPack.T13.Opus.R921

theorem part2 : Double.redPart 8 2 edge nbr = true := by native_decide

end SqPack.T13.Opus.R921
