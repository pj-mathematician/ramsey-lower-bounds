import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b91_16 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 91 40 16 P = true := by decide +kernel
theorem b92_11 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 92 44 11 P = true := by decide +kernel
theorem b93_6_0 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 93 43 6 2 0 P = true := by decide +kernel
theorem b94_26 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 94 44 26 P = true := by decide +kernel
theorem b96_14 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 96 48 14 P = true := by decide +kernel
theorem b97_23 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 97 47 23 P = true := by decide +kernel

end SqPack.T13.Opus.S521
