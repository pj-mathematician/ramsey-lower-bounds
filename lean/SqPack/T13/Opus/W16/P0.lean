import SqPack.T13.Opus.W16.Data

/-! Part 0 of 12 of the finite check: 51 sets of further points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.W16

open R4Walk

theorem p0 : choose (part 5 4 40564819207303340847894502572032 61 217298682020630528) items 16777215 every 15 = true := by
  decide +kernel

end SqPack.T13.Opus.W16
