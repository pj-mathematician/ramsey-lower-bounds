import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b31 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 31 P = true := by decide +kernel
theorem b90_7 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 90 41 7 P = true := by decide +kernel
theorem b91_32 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 91 40 32 P = true := by decide +kernel
theorem b95_31 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 95 46 31 P = true := by decide +kernel
theorem b96_1_5 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 96 48 1 8 5 P = true := by decide +kernel
theorem b96_11 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 96 48 11 P = true := by decide +kernel
theorem b97_9 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 97 47 9 P = true := by decide +kernel

end SqPack.T13.Opus.S521
