import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b45 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 45 P = true := by decide +kernel
theorem b66 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 66 P = true := by decide +kernel
theorem b88_22 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 88 42 22 P = true := by decide +kernel
theorem b90_31 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 90 41 31 P = true := by decide +kernel
theorem b91_2 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 91 40 2 P = true := by decide +kernel
theorem b94_7_0 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 94 44 7 2 0 P = true := by decide +kernel

end SqPack.T13.Opus.S521
