import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b54 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 54 P = true := by decide +kernel
theorem b69 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 69 P = true := by decide +kernel
theorem b92_10 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 92 44 10 P = true := by decide +kernel
theorem b93_9_0 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 93 43 9 2 0 P = true := by decide +kernel
theorem b93_39 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 93 43 39 P = true := by decide +kernel
theorem b96_7 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 96 48 7 P = true := by decide +kernel

end SqPack.T13.Opus.S521
