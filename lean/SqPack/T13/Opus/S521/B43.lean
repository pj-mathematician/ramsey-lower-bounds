import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b15 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 15 P = true := by decide +kernel
theorem b87_1 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 87 6 1 P = true := by decide +kernel
theorem b90_17 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 90 41 17 P = true := by decide +kernel
theorem b92_36 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 92 44 36 P = true := by decide +kernel
theorem b97_25 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 97 47 25 P = true := by decide +kernel
theorem b97_34 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 97 47 34 P = true := by decide +kernel

end SqPack.T13.Opus.S521
