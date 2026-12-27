import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b13 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 13 P = true := by decide +kernel
theorem b82_0 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 82 4 0 P = true := by decide +kernel
theorem b89_29 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 89 40 29 P = true := by decide +kernel
theorem b92_16 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 92 44 16 P = true := by decide +kernel
theorem b96_1_3 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 96 48 1 8 3 P = true := by decide +kernel

end SqPack.T13.Opus.S521
