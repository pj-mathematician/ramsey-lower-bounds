import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b60 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 60 P = true := by decide +kernel
theorem b91_13 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 91 40 13 P = true := by decide +kernel
theorem b91_35 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 91 40 35 P = true := by decide +kernel
theorem b92_12 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 92 44 12 P = true := by decide +kernel
theorem b93_7 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 93 43 7 P = true := by decide +kernel

end SqPack.T13.Opus.S521
