import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b32 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 32 P = true := by decide +kernel
theorem b67 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 67 P = true := by decide +kernel
theorem b92_27 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 92 44 27 P = true := by decide +kernel
theorem b93_16 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 93 43 16 P = true := by decide +kernel
theorem b93_34 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 93 43 34 P = true := by decide +kernel
theorem b96_45_1 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 96 48 45 2 1 P = true := by decide +kernel
theorem b97_15 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 97 47 15 P = true := by decide +kernel

end SqPack.T13.Opus.S521
