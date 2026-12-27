import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b86_0 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 86 6 0 P = true := by decide +kernel
theorem b89_8 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 89 40 8 P = true := by decide +kernel
theorem b92_1 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 92 44 1 P = true := by decide +kernel
theorem b94_13 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 94 44 13 P = true := by decide +kernel

end SqPack.T13.Opus.S521
