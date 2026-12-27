import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b28 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 28 P = true := by decide +kernel
theorem b52 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 52 P = true := by decide +kernel
theorem b61 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 61 P = true := by decide +kernel
theorem b90_5 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 90 41 5 P = true := by decide +kernel
theorem b90_25 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 90 41 25 P = true := by decide +kernel
theorem b92_13 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 92 44 13 P = true := by decide +kernel
theorem b93_10_1 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 93 43 10 2 1 P = true := by decide +kernel

end SqPack.T13.Opus.S521
