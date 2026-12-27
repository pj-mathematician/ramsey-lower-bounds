import SqPack.T13.Opus.R921.Base

/-! Pattern check for R(9,21) >= 2521, part 3 of 8. -/

namespace SqPack.T13.Opus.R921

theorem part3 : Double.redPart 8 3 edge nbr = true := by native_decide

end SqPack.T13.Opus.R921
