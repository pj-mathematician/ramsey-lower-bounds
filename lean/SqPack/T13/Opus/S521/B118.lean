import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b1 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 1 P = true := by decide +kernel
theorem b47 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 47 P = true := by decide +kernel
theorem b90_22 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 90 41 22 P = true := by decide +kernel
theorem b90_40 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 90 41 40 P = true := by decide +kernel
theorem b93_10_0 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 93 43 10 2 0 P = true := by decide +kernel
theorem b97_2_0 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 97 47 2 5 0 P = true := by decide +kernel
theorem b97_19 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 97 47 19 P = true := by decide +kernel

end SqPack.T13.Opus.S521
