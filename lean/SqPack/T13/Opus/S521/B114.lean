import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b39 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 39 P = true := by decide +kernel
theorem b83_3 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 83 5 3 P = true := by decide +kernel
theorem b92_35 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 92 44 35 P = true := by decide +kernel
theorem b94_20 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 94 44 20 P = true := by decide +kernel
theorem b94_25 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 94 44 25 P = true := by decide +kernel
theorem b95_5_0 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 95 46 5 3 0 P = true := by decide +kernel

end SqPack.T13.Opus.S521
