import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b68 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 68 P = true := by decide +kernel
theorem b91_17 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 91 40 17 P = true := by decide +kernel
theorem b94_39 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 94 44 39 P = true := by decide +kernel

end SqPack.T13.Opus.S521
