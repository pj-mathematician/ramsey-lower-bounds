import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b95_37 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 95 46 37 P = true := by decide +kernel
theorem b96_1_4 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 96 48 1 8 4 P = true := by decide +kernel
theorem b96_46_1 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 96 48 46 3 1 P = true := by decide +kernel

end SqPack.T13.Opus.S521
