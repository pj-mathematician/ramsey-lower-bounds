import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b11 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 11 P = true := by decide +kernel
theorem b89_7 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 89 40 7 P = true := by decide +kernel
theorem b89_32 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 89 40 32 P = true := by decide +kernel
theorem b91_12 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 91 40 12 P = true := by decide +kernel
theorem b92_24 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 92 44 24 P = true := by decide +kernel
theorem b94_17 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 94 44 17 P = true := by decide +kernel
theorem b95_45 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 95 46 45 P = true := by decide +kernel

end SqPack.T13.Opus.S521
