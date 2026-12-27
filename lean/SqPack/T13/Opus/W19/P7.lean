import SqPack.T13.Opus.W19.Data

/-! Part 7 of 36 of the finite check: 68 sets of further points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.W19

open R4Walk

theorem p7 : choose (part 3 9 85070591730234615865843651857942052864 211 25209551647243871719994808596622586070528258559925624504320) items 134217727 every 18 = true := by
  decide +kernel

end SqPack.T13.Opus.W19
