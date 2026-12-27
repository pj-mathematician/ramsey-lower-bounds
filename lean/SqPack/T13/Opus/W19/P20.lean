import SqPack.T13.Opus.W19.Data

/-! Part 20 of 36 of the finite check: 84 sets of further points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.W19

open R4Walk

theorem p20 : choose (part 3 9 85070591730234615865843651857942052864 211 3138551241837759538629044367895579651128610938976775176192) items 134217727 every 18 = true := by
  decide +kernel

end SqPack.T13.Opus.W19
