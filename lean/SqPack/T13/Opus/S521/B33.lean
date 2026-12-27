import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b6 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 6 P = true := by decide +kernel
theorem b44 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 44 P = true := by decide +kernel
theorem b88_0 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 88 42 0 P = true := by decide +kernel
theorem b88_39 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 88 42 39 P = true := by decide +kernel
theorem b91_29 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 91 40 29 P = true := by decide +kernel
theorem b92_22 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 92 44 22 P = true := by decide +kernel
theorem b94_8 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 94 44 8 P = true := by decide +kernel

end SqPack.T13.Opus.S521
