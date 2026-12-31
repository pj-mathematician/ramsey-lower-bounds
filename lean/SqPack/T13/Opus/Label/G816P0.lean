import SqPack.T13.Opus.Label.G816D

/-! Parts of the search for more than 10 unjoined points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.Label.G816

open TagKernel SixKernel PatKernel

theorem b0 : goPart (look w W B) (look w W B') 72 9 4 0 P = true := by decide +kernel
theorem b1 : goPart (look w W B) (look w W B') 72 9 4 1 P = true := by decide +kernel
theorem b2 : goPart (look w W B) (look w W B') 72 9 4 2 P = true := by decide +kernel
theorem b3 : goPart (look w W B) (look w W B') 72 9 4 3 P = true := by decide +kernel

end SqPack.T13.Opus.Label.G816
