import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b88_37 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 88 42 37 P = true := by decide +kernel
theorem b94_30 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 94 44 30 P = true := by decide +kernel
theorem b95_5_2 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 95 46 5 3 2 P = true := by decide +kernel
theorem b96_3 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 96 48 3 P = true := by decide +kernel
theorem b97_13 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 97 47 13 P = true := by decide +kernel
theorem b97_36 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 97 47 36 P = true := by decide +kernel

end SqPack.T13.Opus.S521
