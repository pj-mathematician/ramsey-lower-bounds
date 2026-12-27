import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b16 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 16 P = true := by decide +kernel
theorem b92_15 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 92 44 15 P = true := by decide +kernel
theorem b95_42 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 95 46 42 P = true := by decide +kernel
theorem b96_17 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 96 48 17 P = true := by decide +kernel
theorem b96_27 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 96 48 27 P = true := by decide +kernel
theorem b97_46_1 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 97 47 46 2 1 P = true := by decide +kernel

end SqPack.T13.Opus.S521
