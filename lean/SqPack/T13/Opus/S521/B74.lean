import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b9 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 9 P = true := by decide +kernel
theorem b90_9 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 90 41 9 P = true := by decide +kernel
theorem b90_19 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 90 41 19 P = true := by decide +kernel
theorem b93_4 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 93 43 4 P = true := by decide +kernel
theorem b93_28 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 93 43 28 P = true := by decide +kernel
theorem b96_28 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 96 48 28 P = true := by decide +kernel
theorem b97_14 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 97 47 14 P = true := by decide +kernel

end SqPack.T13.Opus.S521
