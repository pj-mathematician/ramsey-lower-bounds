import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b70 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 70 P = true := by decide +kernel
theorem b92_33 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 92 44 33 P = true := by decide +kernel
theorem b93_33 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 93 43 33 P = true := by decide +kernel
theorem b94_4 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 94 44 4 P = true := by decide +kernel

end SqPack.T13.Opus.S521
