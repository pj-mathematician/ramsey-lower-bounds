import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b29 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 29 P = true := by decide +kernel
theorem b92_31 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 92 44 31 P = true := by decide +kernel
theorem b93_17 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 93 43 17 P = true := by decide +kernel
theorem b96_13 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 96 48 13 P = true := by decide +kernel
theorem b96_18 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 96 48 18 P = true := by decide +kernel
theorem b97_3_1 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 97 47 3 3 1 P = true := by decide +kernel

end SqPack.T13.Opus.S521
