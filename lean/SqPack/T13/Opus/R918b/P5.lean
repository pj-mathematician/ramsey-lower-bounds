import SqPack.T13.Opus.R918b.Base

/-! Pattern check for R(9,18) >= 1801, part 5 of 8. -/

namespace SqPack.T13.Opus.R918b

theorem part5 : Double.redPart 8 5 edge nbr = true := by native_decide

end SqPack.T13.Opus.R918b
