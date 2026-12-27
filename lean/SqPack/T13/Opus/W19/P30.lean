import SqPack.T13.Opus.W19.Data

/-! Part 30 of 36 of the finite check: 59 sets of further points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.W19

open R4Walk

theorem p30 : choose (part 3 9 85070591730234615865843651857942052864 211 392318858462024360008512607824821849453749424735987433472) items 134217727 every 18 = true := by
  decide +kernel

end SqPack.T13.Opus.W19
