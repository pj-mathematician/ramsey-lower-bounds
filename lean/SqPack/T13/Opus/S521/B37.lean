import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b25 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 25 P = true := by decide +kernel
theorem b48 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 48 P = true := by decide +kernel
theorem b91_5 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 91 40 5 P = true := by decide +kernel
theorem b95_3 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 95 46 3 P = true := by decide +kernel
theorem b96_16 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 96 48 16 P = true := by decide +kernel
theorem b97_7 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 97 47 7 P = true := by decide +kernel
theorem r4 : TagKernel.goPart (SixKernel.look v V R) (SixKernel.look v V R') 294 3 9 4 P' = true := by decide +kernel

end SqPack.T13.Opus.S521
