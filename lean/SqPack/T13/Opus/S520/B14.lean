import SqPack.T13.Opus.S520.D

/-! Parts of the two searches for `R(5,20)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S520

theorem b82_0 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 87 14 87 82 3 0 P = true := by decide +kernel
theorem b85_0 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 87 14 87 85 4 0 P = true := by decide +kernel

end SqPack.T13.Opus.S520
