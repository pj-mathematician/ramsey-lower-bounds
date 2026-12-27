import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b17 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 17 P = true := by decide +kernel
theorem b90_10 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 90 41 10 P = true := by decide +kernel
theorem b91_0 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 91 40 0 P = true := by decide +kernel
theorem b92_23 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 92 44 23 P = true := by decide +kernel
theorem b93_13 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 93 43 13 P = true := by decide +kernel
theorem b94_43 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 94 44 43 P = true := by decide +kernel
theorem b95_22 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 95 46 22 P = true := by decide +kernel

end SqPack.T13.Opus.S521
