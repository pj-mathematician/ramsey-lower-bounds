import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b2 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 2 P = true := by decide +kernel
theorem b89_16_0 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 89 40 16 2 0 P = true := by decide +kernel
theorem b89_38 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 89 40 38 P = true := by decide +kernel
theorem b95_13 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 95 46 13 P = true := by decide +kernel
theorem b97_3_0 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 97 47 3 3 0 P = true := by decide +kernel
theorem b97_17 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 97 47 17 P = true := by decide +kernel
theorem b97_20 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 97 47 20 P = true := by decide +kernel

end SqPack.T13.Opus.S521
