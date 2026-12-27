import SqPack.T13.Opus.W19.Data

/-! Part 13 of 36 of the finite check: 28 sets of further points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.W19

open R4Walk

theorem p13 : choose (part 3 9 85070591730234615865843651857942052864 211 178405961609014172566425056695308879512207370) items 134217727 every 18 = true := by
  decide +kernel

end SqPack.T13.Opus.W19
