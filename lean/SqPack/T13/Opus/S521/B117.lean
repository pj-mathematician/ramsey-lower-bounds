import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b75 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 75 P = true := by decide +kernel
theorem b90_21 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 90 41 21 P = true := by decide +kernel
theorem b90_33 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 90 41 33 P = true := by decide +kernel
theorem b94_16 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 94 44 16 P = true := by decide +kernel
theorem b94_31 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 94 44 31 P = true := by decide +kernel
theorem b97_0_1 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 97 47 0 2 1 P = true := by decide +kernel

end SqPack.T13.Opus.S521
