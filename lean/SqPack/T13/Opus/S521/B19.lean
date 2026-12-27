import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b62 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 62 P = true := by decide +kernel
theorem b94_6 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 94 44 6 P = true := by decide +kernel

end SqPack.T13.Opus.S521
