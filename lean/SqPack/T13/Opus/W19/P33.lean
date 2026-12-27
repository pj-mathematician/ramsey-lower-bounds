import SqPack.T13.Opus.W19.Data

/-! Part 33 of 36 of the finite check: 52 sets of further points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.W19

open R4Walk

theorem p33 : choose (part 3 9 85070591730234615865843651857942052864 211 43556142965880123323312526212027224424704) items 134217727 every 18 = true := by
  decide +kernel

end SqPack.T13.Opus.W19
