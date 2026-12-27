import SqPack.T13.Opus.W19.Data

/-! Part 19 of 36 of the finite check: 45 sets of further points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.W19

open R4Walk

theorem p19 : choose (part 3 9 85070591730234615865843651857942052864 211 191561942608237489691908995035124290846864217351389248) items 134217727 every 18 = true := by
  decide +kernel

end SqPack.T13.Opus.W19
