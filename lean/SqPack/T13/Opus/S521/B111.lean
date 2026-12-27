import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b73 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 73 P = true := by decide +kernel
theorem b88_26 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 88 42 26 P = true := by decide +kernel
theorem b91_37 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 91 40 37 P = true := by decide +kernel
theorem b92_6 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 92 44 6 P = true := by decide +kernel
theorem b93_37 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 93 43 37 P = true := by decide +kernel
theorem b94_14 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 94 44 14 P = true := by decide +kernel

end SqPack.T13.Opus.S521
