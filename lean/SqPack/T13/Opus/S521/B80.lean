import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b33 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 33 P = true := by decide +kernel
theorem b72 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 72 P = true := by decide +kernel
theorem b90_8 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 90 41 8 P = true := by decide +kernel
theorem b93_20 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 93 43 20 P = true := by decide +kernel
theorem b94_38 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 94 44 38 P = true := by decide +kernel
theorem b96_10 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 96 48 10 P = true := by decide +kernel
theorem b97_22 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 97 47 22 P = true := by decide +kernel

end SqPack.T13.Opus.S521
