import SqPack.T13.Opus.R918b.Base

/-! Pattern check for R(9,18) >= 1801, part 0 of 8. -/

namespace SqPack.T13.Opus.R918b

theorem part0 : Double.redPart 8 0 edge nbr = true := by native_decide

end SqPack.T13.Opus.R918b
