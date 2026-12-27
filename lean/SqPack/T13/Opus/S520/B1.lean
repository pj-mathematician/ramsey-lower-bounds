import SqPack.T13.Opus.S520.D

/-! Parts of the two searches for `R(5,20)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S520

theorem b2 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 87 15 87 2 P = true := by decide +kernel
theorem b11 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 87 15 87 11 P = true := by decide +kernel
theorem b20 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 87 15 87 20 P = true := by decide +kernel
theorem b29 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 87 15 87 29 P = true := by decide +kernel
theorem b36 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 87 15 87 36 P = true := by decide +kernel
theorem b40 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 87 15 87 40 P = true := by decide +kernel
theorem b47 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 87 15 87 47 P = true := by decide +kernel
theorem b49 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 87 15 87 49 P = true := by decide +kernel
theorem b81 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 87 15 87 81 P = true := by decide +kernel
theorem r2 : TagKernel.goPart (SixKernel.look v V R) (SixKernel.look v V R') 261 3 7 2 P' = true := by decide +kernel

end SqPack.T13.Opus.S520
