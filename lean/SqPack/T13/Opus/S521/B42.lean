import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b82_1 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 82 4 1 P = true := by decide +kernel
theorem b88_40 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 88 42 40 P = true := by decide +kernel
theorem b89_28 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 89 40 28 P = true := by decide +kernel
theorem b91_11 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 91 40 11 P = true := by decide +kernel
theorem b97_6 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 97 47 6 P = true := by decide +kernel
theorem b97_24 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 97 47 24 P = true := by decide +kernel

end SqPack.T13.Opus.S521
