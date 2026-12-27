import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b38 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 38 P = true := by decide +kernel
theorem b85_6 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 85 7 6 P = true := by decide +kernel
theorem b90_23 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 90 41 23 P = true := by decide +kernel
theorem b93_25 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 93 43 25 P = true := by decide +kernel

end SqPack.T13.Opus.S521
