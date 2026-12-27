import SqPack.T13.Opus.W19.Data

/-! Part 16 of 36 of the finite check: 20 sets of further points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.W19

open R4Walk

theorem p16 : choose (part 3 9 85070591730234615865843651857942052864 211 766247770438693840050669739371433340591747712891748352) items 134217727 every 18 = true := by
  decide +kernel

end SqPack.T13.Opus.W19
