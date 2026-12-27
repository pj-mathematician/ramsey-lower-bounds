import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b24 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 24 P = true := by decide +kernel
theorem b91_18 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 91 40 18 P = true := by decide +kernel
theorem b92_21 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 92 44 21 P = true := by decide +kernel
theorem b93_11 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 93 43 11 P = true := by decide +kernel
theorem b94_36 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 94 44 36 P = true := by decide +kernel
theorem b95_19 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 95 46 19 P = true := by decide +kernel

end SqPack.T13.Opus.S521
