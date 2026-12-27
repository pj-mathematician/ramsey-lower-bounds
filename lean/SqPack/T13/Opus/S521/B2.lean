import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b83_2 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 83 5 2 P = true := by decide +kernel

end SqPack.T13.Opus.S521
