import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b20 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 20 P = true := by decide +kernel
theorem b82_3 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 82 4 3 P = true := by decide +kernel
theorem b94_0 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 94 44 0 P = true := by decide +kernel
theorem b94_10 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 94 44 10 P = true := by decide +kernel
theorem b96_30 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 96 48 30 P = true := by decide +kernel

end SqPack.T13.Opus.S521
