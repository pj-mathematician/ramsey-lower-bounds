import SqPack.T13.Opus.W19.Data

/-! Part 24 of 36 of the finite check: 67 sets of further points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.W19

open R4Walk

theorem p24 : choose (part 3 9 85070591730234615865843651857942052864 211 880615401020108636792168803634692535638072166856802621708441252) items 134217727 every 18 = true := by
  decide +kernel

end SqPack.T13.Opus.W19
