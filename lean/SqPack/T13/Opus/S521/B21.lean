import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b84_1 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 84 5 1 P = true := by decide +kernel
theorem b96_35 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 96 48 35 P = true := by decide +kernel

end SqPack.T13.Opus.S521
