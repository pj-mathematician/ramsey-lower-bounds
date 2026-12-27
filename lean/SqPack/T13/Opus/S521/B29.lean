import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b3 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 3 P = true := by decide +kernel
theorem b88_7 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 88 42 7 P = true := by decide +kernel
theorem b88_9 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 88 42 9 P = true := by decide +kernel
theorem b89_34 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 89 40 34 P = true := by decide +kernel
theorem b91_23 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 91 40 23 P = true := by decide +kernel
theorem b96_19 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 96 48 19 P = true := by decide +kernel

end SqPack.T13.Opus.S521
