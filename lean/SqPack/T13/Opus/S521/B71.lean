import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b88_3 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 88 42 3 P = true := by decide +kernel
theorem b91_6 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 91 40 6 P = true := by decide +kernel
theorem b97_46_0 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 97 47 46 2 0 P = true := by decide +kernel

end SqPack.T13.Opus.S521
