import SqPack.T13.Opus.R921.Base

/-! Pattern check for R(9,21) >= 2521, part 4 of 8. -/

namespace SqPack.T13.Opus.R921

theorem part4 : Double.redPart 8 4 edge nbr = true := by native_decide

end SqPack.T13.Opus.R921
