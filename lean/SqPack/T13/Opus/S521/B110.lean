import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b84_3 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 84 5 3 P = true := by decide +kernel
theorem b88_13_1 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 88 42 13 2 1 P = true := by decide +kernel
theorem b91_39 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 91 40 39 P = true := by decide +kernel
theorem b94_22 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 94 44 22 P = true := by decide +kernel
theorem b95_9 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 95 46 9 P = true := by decide +kernel
theorem b95_20 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 95 46 20 P = true := by decide +kernel

end SqPack.T13.Opus.S521
