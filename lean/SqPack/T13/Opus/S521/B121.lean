import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b46 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 46 P = true := by decide +kernel
theorem b88_23 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 88 42 23 P = true := by decide +kernel
theorem b88_38 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 88 42 38 P = true := by decide +kernel
theorem b89_12 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 89 40 12 P = true := by decide +kernel
theorem b90_13_0 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 90 41 13 2 0 P = true := by decide +kernel
theorem b90_18 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 90 41 18 P = true := by decide +kernel

end SqPack.T13.Opus.S521
