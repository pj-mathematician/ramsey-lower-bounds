import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b41 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 41 P = true := by decide +kernel
theorem b88_13_0 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 88 42 13 2 0 P = true := by decide +kernel
theorem b89_3 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 89 40 3 P = true := by decide +kernel
theorem b92_18 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 92 44 18 P = true := by decide +kernel
theorem b92_28 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 92 44 28 P = true := by decide +kernel
theorem b93_5 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 93 43 5 P = true := by decide +kernel

end SqPack.T13.Opus.S521
