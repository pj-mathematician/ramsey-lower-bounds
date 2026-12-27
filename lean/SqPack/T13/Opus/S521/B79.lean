import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b5 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 5 P = true := by decide +kernel
theorem b85_2 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 85 7 2 P = true := by decide +kernel
theorem b89_24 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 89 40 24 P = true := by decide +kernel
theorem b90_29 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 90 41 29 P = true := by decide +kernel
theorem b92_5 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 92 44 5 P = true := by decide +kernel
theorem b93_40 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 93 43 40 P = true := by decide +kernel
theorem b94_23 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 94 44 23 P = true := by decide +kernel

end SqPack.T13.Opus.S521
