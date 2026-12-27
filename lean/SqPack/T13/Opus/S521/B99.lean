import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b34 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 34 P = true := by decide +kernel
theorem b87_3 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 87 6 3 P = true := by decide +kernel
theorem b92_7_1 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 92 44 7 2 1 P = true := by decide +kernel
theorem b96_23 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 96 48 23 P = true := by decide +kernel
theorem b97_21 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 97 47 21 P = true := by decide +kernel

end SqPack.T13.Opus.S521
