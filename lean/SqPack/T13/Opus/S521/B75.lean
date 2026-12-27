import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b23 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 23 P = true := by decide +kernel
theorem b89_6 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 89 40 6 P = true := by decide +kernel
theorem b89_31 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 89 40 31 P = true := by decide +kernel
theorem b94_2 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 94 44 2 P = true := by decide +kernel
theorem b95_14 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 95 46 14 P = true := by decide +kernel
theorem b96_8 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 96 48 8 P = true := by decide +kernel
theorem b97_39 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 97 47 39 P = true := by decide +kernel

end SqPack.T13.Opus.S521
