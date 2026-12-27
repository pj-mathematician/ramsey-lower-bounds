import SqPack.T13.Opus.W19.Data

/-! Part 26 of 36 of the finite check: 25 sets of further points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.W19

open R4Walk

theorem p26 : choose (part 3 9 85070591730234615865843651857942052864 211 102002903200033562412416648718854813886973852590137793314816) items 134217727 every 18 = true := by
  decide +kernel

end SqPack.T13.Opus.W19
