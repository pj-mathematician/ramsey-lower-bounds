import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b88_18 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 88 42 18 P = true := by decide +kernel
theorem b90_24 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 90 41 24 P = true := by decide +kernel
theorem b95_4_3 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 95 46 4 4 3 P = true := by decide +kernel
theorem b95_36 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 95 46 36 P = true := by decide +kernel

end SqPack.T13.Opus.S521
