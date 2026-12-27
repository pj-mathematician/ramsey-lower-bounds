import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b19 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 19 P = true := by decide +kernel
theorem b81_0 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 81 2 0 P = true := by decide +kernel
theorem b92_20 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 92 44 20 P = true := by decide +kernel
theorem b93_15 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 93 43 15 P = true := by decide +kernel
theorem b93_31 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 93 43 31 P = true := by decide +kernel
theorem b96_25 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 96 48 25 P = true := by decide +kernel
theorem b97_3_2 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 97 47 3 3 2 P = true := by decide +kernel

end SqPack.T13.Opus.S521
