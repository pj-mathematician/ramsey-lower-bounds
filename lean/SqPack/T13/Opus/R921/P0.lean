import SqPack.T13.Opus.R921.Base

/-! Pattern check for R(9,21) >= 2521, part 0 of 8. -/

namespace SqPack.T13.Opus.R921

theorem part0 : Double.redPart 8 0 edge nbr = true := by native_decide

end SqPack.T13.Opus.R921
