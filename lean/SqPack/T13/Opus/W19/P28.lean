import SqPack.T13.Opus.W19.Data

/-! Part 28 of 36 of the finite check: 37 sets of further points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.W19

open R4Walk

theorem p28 : choose (part 3 9 85070591730234615865843651857942052864 211 411376139330301510538742295639340161546884425173040985637126144) items 134217727 every 18 = true := by
  decide +kernel

end SqPack.T13.Opus.W19
