import SqPack.T13.Opus.W19.Data

/-! Part 14 of 36 of the finite check: 49 sets of further points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.W19

open R4Walk

theorem p14 : choose (part 3 9 85070591730234615865843651857942052864 211 6277101829288160962346303256433450759207574414171123482624) items 134217727 every 18 = true := by
  decide +kernel

end SqPack.T13.Opus.W19
