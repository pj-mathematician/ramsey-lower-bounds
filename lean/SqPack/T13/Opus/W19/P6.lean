import SqPack.T13.Opus.W19.Data

/-! Part 6 of 36 of the finite check: 23 sets of further points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.W19

open R4Walk

theorem p6 : choose (part 3 9 85070591730234615865843651857942052864 211 45671926166590716194020195758758427755158708224) items 134217727 every 18 = true := by
  decide +kernel

end SqPack.T13.Opus.W19
