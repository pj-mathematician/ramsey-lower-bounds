import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b4 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 4 P = true := by decide +kernel
theorem b89_30 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 89 40 30 P = true := by decide +kernel
theorem b91_31 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 91 40 31 P = true := by decide +kernel
theorem b92_19 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 92 44 19 P = true := by decide +kernel
theorem b95_23 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 95 46 23 P = true := by decide +kernel
theorem b97_1_2 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 97 47 1 5 2 P = true := by decide +kernel

end SqPack.T13.Opus.S521
