import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b76 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 76 P = true := by decide +kernel
theorem b89_9 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 89 40 9 P = true := by decide +kernel
theorem b93_29 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 93 43 29 P = true := by decide +kernel
theorem b96_37 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 96 48 37 P = true := by decide +kernel
theorem b97_8 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 97 47 8 P = true := by decide +kernel

end SqPack.T13.Opus.S521
