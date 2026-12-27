import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b7 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 7 P = true := by decide +kernel
theorem b80_0 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 80 3 0 P = true := by decide +kernel
theorem b91_1 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 91 40 1 P = true := by decide +kernel
theorem b93_22 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 93 43 22 P = true := by decide +kernel
theorem b94_27 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 94 44 27 P = true := by decide +kernel
theorem b96_4 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 96 48 4 P = true := by decide +kernel
theorem r5 : TagKernel.goPart (SixKernel.look v V R) (SixKernel.look v V R') 294 3 9 5 P' = true := by decide +kernel

end SqPack.T13.Opus.S521
