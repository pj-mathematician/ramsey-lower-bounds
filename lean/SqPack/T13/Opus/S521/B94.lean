import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b18 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 18 P = true := by decide +kernel
theorem b42 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 42 P = true := by decide +kernel
theorem b86_3 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 86 6 3 P = true := by decide +kernel
theorem b89_36 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 89 40 36 P = true := by decide +kernel
theorem b94_32 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 94 44 32 P = true := by decide +kernel
theorem b97_43 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 97 47 43 P = true := by decide +kernel

end SqPack.T13.Opus.S521
