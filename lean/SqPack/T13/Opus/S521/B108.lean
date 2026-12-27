import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b58 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 58 P = true := by decide +kernel
theorem b83_0 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 83 5 0 P = true := by decide +kernel
theorem b88_20 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 88 42 20 P = true := by decide +kernel
theorem b88_32 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 88 42 32 P = true := by decide +kernel
theorem b93_21 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 93 43 21 P = true := by decide +kernel
theorem b94_3_0 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 94 44 3 2 0 P = true := by decide +kernel

end SqPack.T13.Opus.S521
