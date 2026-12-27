import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b43 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 43 P = true := by decide +kernel
theorem b81_1 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 81 2 1 P = true := by decide +kernel
theorem b90_37 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 90 41 37 P = true := by decide +kernel
theorem b93_18 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 93 43 18 P = true := by decide +kernel
theorem b94_19 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 94 44 19 P = true := by decide +kernel

end SqPack.T13.Opus.S521
