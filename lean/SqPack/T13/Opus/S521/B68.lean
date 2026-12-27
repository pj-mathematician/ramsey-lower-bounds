import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b64 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 64 P = true := by decide +kernel
theorem b86_2 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 86 6 2 P = true := by decide +kernel
theorem b88_16 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 88 42 16 P = true := by decide +kernel
theorem b89_22 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 89 40 22 P = true := by decide +kernel
theorem b90_11 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 90 41 11 P = true := by decide +kernel

end SqPack.T13.Opus.S521
