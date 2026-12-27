import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b71 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 71 P = true := by decide +kernel
theorem b89_0 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 89 40 0 P = true := by decide +kernel
theorem b90_0 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 90 41 0 P = true := by decide +kernel
theorem b96_46_2 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 96 48 46 3 2 P = true := by decide +kernel

end SqPack.T13.Opus.S521
