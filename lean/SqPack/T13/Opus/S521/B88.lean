import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b77 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 77 P = true := by decide +kernel
theorem b91_38 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 91 40 38 P = true := by decide +kernel
theorem b97_1_3 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 97 47 1 5 3 P = true := by decide +kernel
theorem b97_26 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 97 47 26 P = true := by decide +kernel

end SqPack.T13.Opus.S521
