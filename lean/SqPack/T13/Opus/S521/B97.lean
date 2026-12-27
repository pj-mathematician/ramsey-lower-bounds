import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b92_3 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 92 44 3 P = true := by decide +kernel
theorem b94_29 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 94 44 29 P = true := by decide +kernel
theorem b96_1_6 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 96 48 1 8 6 P = true := by decide +kernel
theorem b96_26 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 96 48 26 P = true := by decide +kernel

end SqPack.T13.Opus.S521
