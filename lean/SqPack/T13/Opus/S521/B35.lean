import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b36 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 36 P = true := by decide +kernel
theorem b91_15 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 91 40 15 P = true := by decide +kernel
theorem b94_33 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 94 44 33 P = true := by decide +kernel
theorem b95_18 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 95 46 18 P = true := by decide +kernel
theorem b96_15 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 96 48 15 P = true := by decide +kernel
theorem b97_12 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 97 47 12 P = true := by decide +kernel
theorem b97_35 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 97 47 35 P = true := by decide +kernel

end SqPack.T13.Opus.S521
