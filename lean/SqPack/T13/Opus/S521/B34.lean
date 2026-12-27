import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b27 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 27 P = true := by decide +kernel
theorem b51 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 51 P = true := by decide +kernel
theorem b93_23 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 93 43 23 P = true := by decide +kernel
theorem b93_32 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 93 43 32 P = true := by decide +kernel
theorem b94_41 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 94 44 41 P = true := by decide +kernel
theorem b95_12 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 95 46 12 P = true := by decide +kernel
theorem b97_45 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 97 47 45 P = true := by decide +kernel

end SqPack.T13.Opus.S521
