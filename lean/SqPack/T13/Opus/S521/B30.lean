import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b93_27 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 93 43 27 P = true := by decide +kernel
theorem b96_42 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 96 48 42 P = true := by decide +kernel
theorem r8 : TagKernel.goPart (SixKernel.look v V R) (SixKernel.look v V R') 294 3 9 8 P' = true := by decide +kernel

end SqPack.T13.Opus.S521
