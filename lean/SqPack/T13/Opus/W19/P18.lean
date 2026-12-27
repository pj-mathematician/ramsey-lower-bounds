import SqPack.T13.Opus.W19.Data

/-! Part 18 of 36 of the finite check: 55 sets of further points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.W19

open R4Walk

theorem p18 : choose (part 3 9 85070591730234615865843651857942052864 211 451951324947841016389973413379135735345989775750168133500928) items 134217727 every 18 = true := by
  decide +kernel

end SqPack.T13.Opus.W19
