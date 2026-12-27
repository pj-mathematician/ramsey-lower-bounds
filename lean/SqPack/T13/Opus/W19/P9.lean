import SqPack.T13.Opus.W19.Data

/-! Part 9 of 36 of the finite check: 33 sets of further points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.W19

open R4Walk

theorem p9 : choose (part 3 9 85070591730234615865843651857942052864 211 187072254179845970591317941659120771812751096938496) items 134217727 every 18 = true := by
  decide +kernel

end SqPack.T13.Opus.W19
