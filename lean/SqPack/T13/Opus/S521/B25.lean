import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b85_4 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 85 7 4 P = true := by decide +kernel
theorem r1 : TagKernel.goPart (SixKernel.look v V R) (SixKernel.look v V R') 294 3 9 1 P' = true := by decide +kernel

end SqPack.T13.Opus.S521
