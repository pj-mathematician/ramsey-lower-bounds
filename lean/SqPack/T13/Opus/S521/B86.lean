import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b14 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 14 P = true := by decide +kernel
theorem b89_15 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 89 40 15 P = true := by decide +kernel
theorem b90_1 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 90 41 1 P = true := by decide +kernel
theorem b91_20 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 91 40 20 P = true := by decide +kernel
theorem b94_1 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 94 44 1 P = true := by decide +kernel
theorem b95_16 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 95 46 16 P = true := by decide +kernel
theorem b95_17 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 95 46 17 P = true := by decide +kernel

end SqPack.T13.Opus.S521
