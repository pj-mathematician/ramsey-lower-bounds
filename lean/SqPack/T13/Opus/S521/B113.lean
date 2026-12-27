import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b8 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 8 P = true := by decide +kernel
theorem b89_26 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 89 40 26 P = true := by decide +kernel
theorem b90_38 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 90 41 38 P = true := by decide +kernel
theorem b91_14_0 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 91 40 14 2 0 P = true := by decide +kernel
theorem b92_26 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 92 44 26 P = true := by decide +kernel
theorem b94_24 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 94 44 24 P = true := by decide +kernel
theorem b96_45_0 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 96 48 45 2 0 P = true := by decide +kernel

end SqPack.T13.Opus.S521
