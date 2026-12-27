import SqPack.T13.Opus.S520.D

/-! Parts of the two searches for `R(5,20)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S520

theorem b10 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 87 15 87 10 P = true := by decide +kernel
theorem b15 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 87 15 87 15 P = true := by decide +kernel
theorem b16 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 87 15 87 16 P = true := by decide +kernel
theorem b18 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 87 15 87 18 P = true := by decide +kernel
theorem b34 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 87 15 87 34 P = true := by decide +kernel
theorem b58 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 87 15 87 58 P = true := by decide +kernel
theorem b69 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 87 15 87 69 P = true := by decide +kernel
theorem b71 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 87 15 87 71 P = true := by decide +kernel
theorem r1 : TagKernel.goPart (SixKernel.look v V R) (SixKernel.look v V R') 261 3 7 1 P' = true := by decide +kernel
theorem r4 : TagKernel.goPart (SixKernel.look v V R) (SixKernel.look v V R') 261 3 7 4 P' = true := by decide +kernel

end SqPack.T13.Opus.S520
