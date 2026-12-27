import SqPack.T13.Opus.W19.Data

/-! Part 10 of 36 of the finite check: 46 sets of further points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.W19

open R4Walk

theorem p10 : choose (part 3 9 85070591730234615865843651857942052864 211 83076750974497281342008953655001088) items 134217727 every 18 = true := by
  decide +kernel

end SqPack.T13.Opus.W19
