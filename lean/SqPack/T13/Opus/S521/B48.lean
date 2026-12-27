import SqPack.T13.Opus.S521.D

/-! Parts of the two searches for `R(5,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S521

theorem b30 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 30 P = true := by decide +kernel
theorem b50 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 98 16 98 50 P = true := by decide +kernel
theorem b91_21 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 91 40 21 P = true := by decide +kernel
theorem b91_24 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 91 40 24 P = true := by decide +kernel
theorem b93_41 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 98 15 98 93 43 41 P = true := by decide +kernel
theorem b94_3_1 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 94 44 3 2 1 P = true := by decide +kernel
theorem b97_2_3 : SixKernel.goPart3 (SixKernel.look w W B) (SixKernel.look w W B') 98 14 98 97 47 2 5 3 P = true := by decide +kernel

end SqPack.T13.Opus.S521
