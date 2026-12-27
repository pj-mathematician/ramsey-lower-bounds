import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b88_17 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 88 42 17 P = true := by decide +kernel
theorem b89_27 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 89 40 27 P = true := by decide +kernel
theorem b93_26 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 93 43 26 P = true := by decide +kernel
theorem b95_5_1 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 95 46 5 3 1 P = true := by decide +kernel

end SqPack.T13.Opus.S521
