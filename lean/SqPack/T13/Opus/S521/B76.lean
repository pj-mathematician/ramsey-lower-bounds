import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b26 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 26 P = true := by decide +kernel
theorem b49 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 49 P = true := by decide +kernel
theorem b87_5 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 87 6 5 P = true := by decide +kernel
theorem b90_2 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 90 41 2 P = true := by decide +kernel
theorem b91_26 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 91 40 26 P = true := by decide +kernel
theorem b96_1_2 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 96 48 1 8 2 P = true := by decide +kernel
theorem b96_6 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 96 48 6 P = true := by decide +kernel

end SqPack.T13.Opus.S521
