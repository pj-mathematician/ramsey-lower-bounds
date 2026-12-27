import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b10 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 10 P = true := by decide +kernel
theorem b90_20 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 90 41 20 P = true := by decide +kernel
theorem b90_30 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 90 41 30 P = true := by decide +kernel
theorem b96_1_1 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 96 48 1 8 1 P = true := by decide +kernel

end SqPack.T13.Opus.S521
