import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b90_35 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 90 41 35 P = true := by decide +kernel
theorem b91_10 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 91 40 10 P = true := by decide +kernel
theorem b92_8_0 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 92 44 8 2 0 P = true := by decide +kernel
theorem b94_37 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 94 44 37 P = true := by decide +kernel
theorem b95_6 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 95 46 6 P = true := by decide +kernel
theorem b97_10 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 97 47 10 P = true := by decide +kernel

end SqPack.T13.Opus.S521
