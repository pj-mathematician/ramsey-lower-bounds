import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b22 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 22 P = true := by decide +kernel
theorem b88_12 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 88 42 12 P = true := by decide +kernel
theorem b91_27 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 91 40 27 P = true := by decide +kernel
theorem b95_10 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 95 46 10 P = true := by decide +kernel
theorem b96_24 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 96 48 24 P = true := by decide +kernel
theorem b97_18 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 97 47 18 P = true := by decide +kernel
theorem r3 : TagKernel.goPart (SixKernel.look v V R) (SixKernel.look v V R') 294 3 9 3 P' = true := by decide +kernel

end SqPack.T13.Opus.S521
