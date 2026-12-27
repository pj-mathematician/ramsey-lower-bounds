import SqPack.T13.Opus.W19.Data

/-! Part 5 of 36 of the finite check: 43 sets of further points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.W19

open R4Walk

theorem p5 : choose (part 3 9 85070591730234615865843651857942052864 211 1427247692705959881058285969453998736010117120) items 134217727 every 18 = true := by
  decide +kernel

end SqPack.T13.Opus.W19
