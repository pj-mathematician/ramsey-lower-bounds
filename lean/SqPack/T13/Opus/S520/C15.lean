import SqPack.T13.Opus.S520.D

/-! Parts of the two searches for `R(5,20)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S520

theorem b12 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 87 15 87 12 P = true := by decide +kernel
theorem b13 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 87 15 87 13 P = true := by decide +kernel
theorem b14 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 87 15 87 14 P = true := by decide +kernel
theorem b35 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 87 15 87 35 P = true := by decide +kernel
theorem b42 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 87 15 87 42 P = true := by decide +kernel
theorem b48 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 87 15 87 48 P = true := by decide +kernel
theorem b62 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 87 15 87 62 P = true := by decide +kernel
theorem b8 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 87 15 87 8 P = true := by decide +kernel
theorem b82_1 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 87 14 87 82 3 1 P = true := by decide +kernel

end SqPack.T13.Opus.S520
