import SqPack.T13.Opus.S518.D

/-! Parts of the two searches for `R(5,18)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S518

theorem b2 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 73 13 9 2 P = true := by decide +kernel
theorem b5 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 73 13 9 5 P = true := by decide +kernel
theorem r2 : TagKernel.goPart (SixKernel.look v V R) (SixKernel.look v V R') 219 3 6 2 P' = true := by decide +kernel

end SqPack.T13.Opus.S518
