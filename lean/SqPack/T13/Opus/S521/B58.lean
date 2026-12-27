import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b59 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 59 P = true := by decide +kernel
theorem b83_4 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 83 5 4 P = true := by decide +kernel
theorem b93_8_1 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 93 43 8 2 1 P = true := by decide +kernel

end SqPack.T13.Opus.S521
