import SqPack.T13.Opus.W19.Data

/-! Part 2 of 36 of the finite check: 30 sets of further points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.W19

open R4Walk

theorem p2 : choose (part 3 9 85070591730234615865843651857942052864 211 22997643485984705114708709468668622803042304) items 134217727 every 18 = true := by
  decide +kernel

end SqPack.T13.Opus.W19
