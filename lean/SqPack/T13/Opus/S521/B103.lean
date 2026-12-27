import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b40 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 40 P = true := by decide +kernel
theorem b87_4 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 87 6 4 P = true := by decide +kernel
theorem b88_33 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 88 42 33 P = true := by decide +kernel
theorem b91_19 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 91 40 19 P = true := by decide +kernel
theorem b93_36 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 93 43 36 P = true := by decide +kernel
theorem b97_38 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 97 47 38 P = true := by decide +kernel

end SqPack.T13.Opus.S521
