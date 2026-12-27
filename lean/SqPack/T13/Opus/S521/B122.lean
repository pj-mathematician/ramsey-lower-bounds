import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b35 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 35 P = true := by decide +kernel
theorem b56 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 56 P = true := by decide +kernel
theorem b83_1 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 83 5 1 P = true := by decide +kernel
theorem b88_30 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 88 42 30 P = true := by decide +kernel
theorem b95_8 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 95 46 8 P = true := by decide +kernel
theorem b96_12 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 96 48 12 P = true := by decide +kernel
theorem b96_40 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 96 48 40 P = true := by decide +kernel

end SqPack.T13.Opus.S521
