import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b80_2 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 80 3 2 P = true := by decide +kernel
theorem b88_19 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 88 42 19 P = true := by decide +kernel
theorem b88_25 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 88 42 25 P = true := by decide +kernel
theorem b91_3 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 91 40 3 P = true := by decide +kernel
theorem b95_26 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 95 46 26 P = true := by decide +kernel
theorem b97_1_0 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 97 47 1 5 0 P = true := by decide +kernel

end SqPack.T13.Opus.S521
