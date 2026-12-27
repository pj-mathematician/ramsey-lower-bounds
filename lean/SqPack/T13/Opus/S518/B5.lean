import SqPack.T13.Opus.S518.D

/-! Parts of the two searches for `R(5,18)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S518

theorem b3 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 73 13 9 3 P = true := by decide +kernel
theorem b4 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 73 13 9 4 P = true := by decide +kernel
theorem r4 : TagKernel.goPart (SixKernel.look v V R) (SixKernel.look v V R') 219 3 6 4 P' = true := by decide +kernel

end SqPack.T13.Opus.S518
