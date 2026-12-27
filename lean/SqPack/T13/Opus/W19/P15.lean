import SqPack.T13.Opus.W19.Data

/-! Part 15 of 36 of the finite check: 42 sets of further points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.W19

open R4Walk

theorem p15 : choose (part 3 9 85070591730234615865843651857942052864 211 1748348641193638727498098223934289938810375761564005736399241216) items 134217727 every 18 = true := by
  decide +kernel

end SqPack.T13.Opus.W19
