import SqPack.T13.Opus.W19.Data

/-! Part 25 of 36 of the finite check: 59 sets of further points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.W19

open R4Walk

theorem p25 : choose (part 3 9 85070591730234615865843651857942052864 211 1606938044258990275541962424648161548751171219735657417080832) items 134217727 every 18 = true := by
  decide +kernel

end SqPack.T13.Opus.W19
