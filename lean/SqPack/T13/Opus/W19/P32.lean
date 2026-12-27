import SqPack.T13.Opus.W19.Data

/-! Part 32 of 36 of the finite check: 59 sets of further points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.W19

open R4Walk

theorem p32 : choose (part 3 9 85070591730234615865843651857942052864 211 196160925808510400714456660682333577091125717537753399296) items 134217727 every 18 = true := by
  decide +kernel

end SqPack.T13.Opus.W19
