import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b12 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 12 P = true := by decide +kernel
theorem b55 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 55 P = true := by decide +kernel
theorem b91_22 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 91 40 22 P = true := by decide +kernel
theorem b94_21 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 94 44 21 P = true := by decide +kernel
theorem b95_25 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 95 46 25 P = true := by decide +kernel
theorem b95_44 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 95 46 44 P = true := by decide +kernel
theorem b96_1_7 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 96 48 1 8 7 P = true := by decide +kernel

end SqPack.T13.Opus.S521
