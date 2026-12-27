import SqPack.T13.Opus.W19.Data

/-! Part 23 of 36 of the finite check: 66 sets of further points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.W19

open R4Walk

theorem p23 : choose (part 3 9 85070591730234615865843651857942052864 211 205688069665150755269371147819668813124050909023812249532268544) items 134217727 every 18 = true := by
  decide +kernel

end SqPack.T13.Opus.W19
