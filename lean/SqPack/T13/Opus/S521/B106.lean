import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b88_41 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 88 42 41 P = true := by decide +kernel
theorem b92_9_2 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 92 44 9 3 2 P = true := by decide +kernel
theorem b93_8_0 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 93 43 8 2 0 P = true := by decide +kernel
theorem b93_12 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 93 43 12 P = true := by decide +kernel
theorem b93_30 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 93 43 30 P = true := by decide +kernel
theorem b97_11 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 97 47 11 P = true := by decide +kernel

end SqPack.T13.Opus.S521
