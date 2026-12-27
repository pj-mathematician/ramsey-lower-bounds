import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b74 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 74 P = true := by decide +kernel
theorem b89_21 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 89 40 21 P = true := by decide +kernel
theorem b90_3 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 90 41 3 P = true := by decide +kernel
theorem b93_6_1 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 93 43 6 2 1 P = true := by decide +kernel

end SqPack.T13.Opus.S521
