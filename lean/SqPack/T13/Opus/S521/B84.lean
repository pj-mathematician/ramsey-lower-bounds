import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b63 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 63 P = true := by decide +kernel
theorem b88_10 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 88 42 10 P = true := by decide +kernel
theorem b90_34 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 90 41 34 P = true := by decide +kernel
theorem b97_41 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 97 47 41 P = true := by decide +kernel

end SqPack.T13.Opus.S521
