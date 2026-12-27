import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b0 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 0 P = true := by decide +kernel
theorem b88_28 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 88 42 28 P = true := by decide +kernel
theorem b88_35 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 88 42 35 P = true := by decide +kernel
theorem b92_29 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 92 44 29 P = true := by decide +kernel
theorem b95_0 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 95 46 0 P = true := by decide +kernel
theorem b97_5 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 97 47 5 P = true := by decide +kernel
theorem r6 : TagKernel.goPart (SixKernel.look v V R) (SixKernel.look v V R') 294 3 9 6 P' = true := by decide +kernel

end SqPack.T13.Opus.S521
