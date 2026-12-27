import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b53 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 53 P = true := by decide +kernel
theorem b84_4 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 84 5 4 P = true := by decide +kernel
theorem b91_14_1 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 91 40 14 2 1 P = true := by decide +kernel
theorem b92_39 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 92 44 39 P = true := by decide +kernel

end SqPack.T13.Opus.S521
