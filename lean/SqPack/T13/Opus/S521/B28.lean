import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b37 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 37 P = true := by decide +kernel
theorem b85_0 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 85 7 0 P = true := by decide +kernel
theorem b88_21 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 88 42 21 P = true := by decide +kernel
theorem b89_33 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 89 40 33 P = true := by decide +kernel
theorem b91_33 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 91 40 33 P = true := by decide +kernel
theorem b95_2 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 95 46 2 P = true := by decide +kernel

end SqPack.T13.Opus.S521
