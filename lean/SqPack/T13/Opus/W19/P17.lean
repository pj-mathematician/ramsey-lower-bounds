import SqPack.T13.Opus.W19.Data

/-! Part 17 of 36 of the finite check: 48 sets of further points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.W19

open R4Walk

theorem p17 : choose (part 3 9 85070591730234615865843651857942052864 211 25711009091267729625146330325980728411520329372829469863053312) items 134217727 every 18 = true := by
  decide +kernel

end SqPack.T13.Opus.W19
